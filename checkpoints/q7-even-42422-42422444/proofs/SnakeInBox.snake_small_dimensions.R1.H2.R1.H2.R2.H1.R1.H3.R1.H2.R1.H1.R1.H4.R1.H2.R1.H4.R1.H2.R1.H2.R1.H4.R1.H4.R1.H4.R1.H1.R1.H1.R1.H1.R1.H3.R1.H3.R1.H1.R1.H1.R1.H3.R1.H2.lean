import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s34730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422878792) (lf 57349) (lf 57349)) (node (lf 123708011454609) (lf 136350985601144) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979607107) (lf 9150593984532266614870) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 1130512370872401982) (lf 2023669) (lf 2023669))) (node (node (lf 13490004101) (lf 125355869569124) (lf 13490004101) (lf 13490004101)) (node (lf 792728653582860428) (lf 116561655005256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 1130514566271811592) (lf 14698586323) (lf 14698586323)) (node (lf 3482023) (lf 828759097586614280) (lf 3482023) (lf 3482023))) (node (node (lf 11879456905) (lf 1117015863360159840) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 1008916280579457096) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026697) (lf 1130494776001740822) (lf 136903762026697) (lf 136903762026697)) (node (lf 3408183) (lf 10066984982) (lf 3408183) (lf 3408183))) (node (node (lf 972878685320429716) (lf 1008926169741606952) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125907840311491) (lf 981894677043822664) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1103490771363348516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 108863999836230) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1026926280371372086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 9150612004428334268512) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 1103512763743715396) (lf 2040053) (lf 2040053))) (node (node (lf 1207006482650996746) (lf 13423050824) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11879702699) (lf 136353133035596) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 1103472078054785036) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 108860778528776) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 119858310889512) (lf 1220629) (lf 1220629)) (node (lf 69823216672815) (lf 963886881375436884) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224362949183415074970) (lf 1103469879971020826) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293511) (lf 8781541979780278698016) (lf 3293511) (lf 3293511))) (node (node (lf 981871590588432522) (lf 100067101884470) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172895966150788) (lf 1117002667207360584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 1130514568285077542) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 891820483728162884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 109960491941960) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 9150539923744552026166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 9150666050922397696102) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 1130534361910591562) (lf 16577781975) (lf 16577781975))) (node (node (lf 647215) (lf 125357211746404) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 136353804124246) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441649815) (lf 16442818572) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244315) (lf 891789697402585100) (lf 3244315) (lf 3244315))) (node (node (lf 10256777044239291965446) (lf 15435874344) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115624272032) (lf 119859653197914) (lf 106115624272032) (lf 106115624272032)) (node (lf 14698602703) (lf 1130522264061280282) (lf 14698602703) (lf 14698602703)) (node (lf 3391829) (lf 130852890460196) (lf 3391829) (lf 3391829))) (node (node (lf 4228128799) (lf 117660630483030) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 8855473095452583051340) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 138000118448170) (lf 62129856929895) (lf 62129856929895)) (node (lf 1278091) (lf 118760812511306) (lf 1278091) (lf 1278091)))) (node (node (node (lf 1105927) (lf 136348770959466) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508196) (lf 1080963973644107830) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 62128917192781) (lf 1103472077786349576) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007261) (lf 81372987424776) (lf 2007261) (lf 2007261))) (node (node (lf 7600842271574581133446) (lf 963886878959517780) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 417829) (lf 136354743648356) (lf 417829) (lf 417829)) (node (lf 66526963769417) (lf 1103486372243030036) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457321) (lf 111060607123476) (lf 3457321) (lf 3457321))) (node (node (lf 14563942551) (lf 954875276826345512) (lf 14563942551) (lf 14563942551)) (node (lf 8338874188302428700867) (lf 131954281267312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 1130512368859136032) (lf 123709823844512) (lf 123709823844512)) (node (lf 3440993) (lf 11409162282) (lf 3440993) (lf 3440993))) (node (node (lf 1297089471455674384) (lf 1026937274816561236) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 48933166948361) (lf 1008922873220038740) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 134702926594110) (lf 1974385) (lf 1974385)) (lf 136348770959400)))) (node (node (node (node (lf 548869) (lf 14228185172) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 119858981978166) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 1080981565830152278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 1130522266477199422) (lf 2007219) (lf 2007219))) (node (node (lf 106507) (lf 11544002686) (lf 106507) (lf 106507)) (node (lf 96768634421388) (lf 13422641224) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134467) (lf 1130522262853320712) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 891813890416492552) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 125354795581540) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1080973874617516104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 138001058545686) (lf 15101272265) (lf 15101272265)) (node (lf 3309887) (lf 12349292570) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 1080987063388209192) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 1008916274808094792) (lf 112713432342661) (lf 112713432342661)) (node (lf 134155788370116) (lf 137999715794980) (lf 134155788370116) (lf 134155788370116)) (node (lf 3408241) (lf 13557497930) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204363) (lf 868363) (lf 1204363) (lf 1204363)) (node (lf 6778331173) (lf 8043681236124437119030) (lf 6778331173) (lf 6778331173)) (node (lf 1495239061920104460) (lf 1080987063388291168) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523817079) (lf 138001997496390) (lf 8523817079) (lf 8523817079))) (node (node (lf 112710479093893) (lf 14631010394) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 1130496974353940492) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 9127460872) (lf 3293455) (lf 3293455))) (node (node (lf 10537312403) (lf 11543593000) (lf 10537312403) (lf 10537312403)) (node (lf 106115691372719) (lf 1035944475413495892) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853149) (lf 1103473178505953306) (lf 14832853149) (lf 14832853149)) (node (lf 3195211) (lf 130852622024736) (lf 3195211) (lf 3195211))) (node (node (lf 121506572230797) (lf 14228488276) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 9150539935839179931724) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805189808295) (lf 1130522264866586662) (lf 135805189808295) (lf 135805189808295)) (node (lf 3187075) (lf 7969903274725300846660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 963886874261880843) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 963870384271835190) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 136347898544234) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 138004682096720) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302673) (lf 136352328024184) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 14630600794) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804116066455) (lf 1103466581033435156) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244321) (lf 118756651761676) (lf 3244321) (lf 3244321))) (node (node (lf 14429642899) (lf 1032232) (lf 14429642899) (lf 14429642899)) (node (lf 4765294659) (lf 1026943873228505184) (lf 4765294659) (lf 4765294659)) (node (lf 123159933796510) (lf 1130493677161185312) (lf 123159933796510) (lf 123159933796510)) (node (lf 3539285) (lf 12349390886) (lf 3539285) (lf 3539285))) (node (node (lf 10805829787) (lf 131954281644144) (lf 10805829787) (lf 10805829787)) (node (lf 8486466154191170060422) (lf 1117004866230616140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324327) (lf 16845717546) (lf 69826438324327) (lf 69826438324327)) (node (lf 117658214260822) (lf 130856380121176) (lf 117658214260822) (lf 117658214260822)))) (node (node (node (lf 581639) (lf 112160655638568) (lf 581639) (lf 581639)) (node (lf 1342097980609806346) (lf 13691781196) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 101553901283135817486237712) (lf 1103475376321282056) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 210015244697662) (lf 84671522357256) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 3288473613) (lf 116558702395476) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 134700107169812) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260715) (lf 130851816718356) (lf 3260715) (lf 3260715))) (node (node (lf 10805747849) (lf 1080976068271767592) (lf 10805747849) (lf 10805747849)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1103500666699710496) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 8781532981377116962864) (lf 3375461) (lf 3375461))) (node (node (lf 158336117121040) (lf 1008923975818674262) (lf 158336117121040) (lf 158336117121040)) (node (lf 119310502125765) (lf 1035944470984310868) (lf 119310502125765) (lf 119310502125765)) (node (lf 202317723467824) (lf 134703463465030) (lf 202317723467824) (lf 202317723467824)) (lf 126455381057638)))) (node (node (node (node (lf 286739) (lf 14362435670) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 12214681654) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300482) (lf 8855446081551400173658) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023603) (lf 1103490773510832196) (lf 2023603) (lf 2023603))) (node (node (lf 1155211) (lf 954863187030343734) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 1130534357481406472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 7305766411889671651336) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 131951865233514) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 963882483328925772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1130514567211335702) (lf 1794139) (lf 1794139)) (node (lf 3195205) (lf 90170691190816) (lf 3195205) (lf 3195205))) (node (node (lf 10404368998033136959498) (lf 126452293746728) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377247941) (lf 9150611991234194735176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 15973417070) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597587) (lf 16644137080) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 7896125297933001785398) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 1035953265735155812) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 16845946950) (lf 8523800679) (lf 8523800679))) (node (node (lf 7526974222789667537028) (lf 1278058) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 138001058463756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 82472767504396) (lf 3227925) (lf 3227925))) (node (node (lf 14295474325) (lf 1572904) (lf 14295474325) (lf 14295474325)) (node (lf 105565935485086) (lf 981902379396579414) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832804045) (lf 134702523695130) (lf 14832804045) (lf 14832804045)) (node (lf 3457357) (lf 91270471270436) (lf 3457357) (lf 3457357))) (node (node (lf 720662262378037388) (lf 15302230116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768226848774) (lf 963882478899740748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1130500274902138922) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 130855037943876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 1117009264881107028) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 981884781439172662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1103463281693196296) (lf 16040714443) (lf 16040714443)) (node (lf 136905775325369) (lf 16443621486) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433739) (lf 1008916278163537992) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 125359358771296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106603593) (lf 1103472078591655956) (lf 48934106603593) (lf 48934106603593)) (node (lf 3359011) (lf 87970862596116) (lf 3359011) (lf 3359011))) (node (node (lf 118209782145171) (lf 117660629778472) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 1117015865776078944) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130496975696117792) (lf 1843297) (lf 1843297)) (node (lf 3342681) (lf 111061815083046) (lf 3342681) (lf 3342681))) (node (node (lf 10671579287) (lf 954873083708735560) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 8855401042256591503444) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058063) (lf 1103489672657010736) (lf 132507192058063) (lf 132507192058063)) (lf 11543052295))) (node (node (node (lf 1630343) (lf 136349911810088) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 15033958496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 134702523547656) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 828752500516749320) (lf 3219847) (lf 3219847))) (node (node (lf 5435957257) (lf 1026938373254447190) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 1032298) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930391) (lf 16845537300) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211569) (lf 93468555034646) (lf 3211569) (lf 3211569))) (node (node (lf 14563844233) (lf 1026937269984591912) (lf 14563844233) (lf 14563844233)) (node (lf 55531042021381) (lf 8486457146985404858440) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 1130494776941264932) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 111062486171696) (lf 3506533) (lf 3506533))) (node (node (lf 15100813471) (lf 123156846067808) (lf 15100813471) (lf 15100813471)) (node (lf 118760746303684) (lf 1080980467258097748) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175186096) (lf 16443179088) (lf 16175186096) (lf 16175186096)) (lf 12214255623)))) (node (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 900825490804768822) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 1035947769519194202) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 1103500669115629636) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 1035927980323160118) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 125358016593996) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 1103466580496564236) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 107761266884616) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 1409064) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 112163071803468) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 1130522263792844822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162439) (lf 104464342564896) (lf 3162439) (lf 3162439))) (node (node (lf 711654513434574986) (lf 1117024657037197352) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670172896167502018) (lf 1080973869248757832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012121219110) (lf 1130507971215212582) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3252619) (lf 111063425695806) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 12885770247) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 918834386655871030) (lf 1368103) (lf 1368103)) (node (lf 120960038027404) (lf 125352782151780) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986798647) (lf 1103500669518282826) (lf 7986798647) (lf 7986798647))) (node (node (lf 253963) (lf 109964048957512) (lf 253963) (lf 253963)) (node (lf 1369121227842846736) (lf 125358687682646) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12618104419557713788998) (lf 1130514566540247052) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277079) (lf 882806691430170636) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 14362001448) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 1117010368217940054) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101288663) (lf 1130512368456482842) (lf 15101288663) (lf 15101288663)) (node (lf 3244369) (lf 882806693040783396) (lf 3244369) (lf 3244369))) (node (node (lf 990879889489035404) (lf 16644407416) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393167559) (lf 8855419052257054507084) (lf 118211393167559) (lf 118211393167559)) (node (lf 1630363545429098570) (lf 1103489672254357546) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506559) (lf 13288210502) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221601413) (lf 1035951068658057312) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 1008906380545622070) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 1103466580228128776) (lf 53331750412361) (lf 53331750412361)) (node (lf 1121531563521802424) (lf 630578719991365640) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695879) (lf 1008918477186793548) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 136354475212896) (lf 450611) (lf 450611)) (node (lf 66526426882121) (lf 1103475377126588436) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 12349243412) (lf 3260711) (lf 3260711))) (node (node (lf 12416376981) (lf 136352327729192) (lf 12416376981) (lf 12416376981)) (node (lf 14161600707) (lf 131954281152618) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 1103486373048336416) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473755) (lf 96768432144426) (lf 3473755) (lf 3473755))) (node (node (lf 1302679) (lf 954875282731991116) (lf 1302679) (lf 1302679)) (node (lf 44535120453641) (lf 8486511196778003169364) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317645164718) (lf 138000521101360) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126450682626059))) (node (node (node (lf 79791760605864921497911300) (lf 109962706780232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 16107700336) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 1103489669972656136) (lf 5704933395) (lf 5704933395)) (node (lf 3285391) (lf 7305658325498614562824) (lf 3285391) (lf 3285391))) (node (node (lf 9731940489) (lf 1026943870812586080) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 918844288031883336) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 1130491477466808342) (lf 16711885015) (lf 16711885015)) (node (lf 3473717) (lf 107762206408726) (lf 3473717) (lf 3473717))) (node (node (lf 14564139169) (lf 116556688949288) (lf 14564139169) (lf 14564139169)) (node (lf 112713432342723) (lf 954873080621727816) (lf 112713432342723) (lf 112713432342723)) (node (lf 1035953273856082082) (lf 138001058660388) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457383) (lf 12752191550) (lf 3457383) (lf 3457383))) (node (node (lf 106113677893777) (lf 1080990365949755494) (lf 106113677893777) (lf 106113677893777)) (node (lf 118760746287240) (lf 8855419057754612645974) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 2007224) (lf 811091) (lf 811091)) (lf 1080963975456096310))))) (node (node (node (node (node (lf 90117) (lf 13422362635) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 12886392886) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99739700883462732043010058) (lf 1026938369899003990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 1130514569895690302) (lf 2056437) (lf 2056437))) (node (node (lf 13490069641) (lf 126455381196902) (lf 13490069641) (lf 13490069641)) (node (lf 96768634470564) (lf 117661166649416) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 134699301863432) (lf 14295916739) (lf 14295916739)) (node (lf 3514795) (lf 7305703361494888349704) (lf 3514795) (lf 3514795))) (node (node (lf 11879587985) (lf 125354795417700) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 1026930679088971848) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1130496975025029142) (lf 14564368585) (lf 14564368585)) (node (lf 3424567) (lf 118757322850326) (lf 3424567) (lf 3424567))) (node (node (lf 972878684649324680) (lf 1026940568519524392) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377182403) (lf 8855419050058031251528) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 1130512369127571492) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506539) (lf 972886383511928902) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1204359) (lf 15435874315) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 105565331111990) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1035951066711900256) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 1130534361507938372) (lf 2007269) (lf 2007269))) (node (node (lf 95118293082253) (lf 13691486284) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 13691240524) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 1130493675819008012) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 909801896888844296) (lf 3211535) (lf 3211535))) (node (node (lf 5704425491) (lf 123156845821992) (lf 5704425491) (lf 5704425491)) (node (lf 69823216672799) (lf 981901279884951636) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305051) (lf 1130491477735243802) (lf 15101305051) (lf 15101305051)) (node (lf 3342663) (lf 111061412429856) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397525) (lf 1573036) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172896167501956) (lf 8265096220299510841420) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 134701315129382) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473785) (lf 7969885260326791331908) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483134469) (lf 1117004866834595916) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 954863185017077814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 1080990362862747750) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 134704670638160) (lf 16577781943) (lf 16577781943))) (node (node (lf 81605370723245044590002182) (lf 126456723374182) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 14362329174) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134471) (lf 1130534357749841932) (lf 14430134471) (lf 14430134471)) (node (lf 3293467) (lf 108861046964236) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279781031942) (lf 868392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624206496) (lf 1080983770222166106) (lf 106115624206496) (lf 106115624206496)) (node (lf 14698602655) (lf 16845586458) (lf 14698602655) (lf 14698602655)) (node (lf 3424597) (lf 828759099599880230) (lf 3424597) (lf 3424597))) (node (node (lf 2080595991) (lf 123158188621920) (lf 2080595991) (lf 2080595991)) (node (lf 127008023109831) (lf 1035940072937799756) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574827) (lf 1103500667370799146) (lf 69826572574827) (lf 69826572574827)) (node (lf 12886179847) (lf 130855440597066) (lf 12886179847) (lf 12886179847)))) (node (node (node (lf 73735) (lf 11544002600) (lf 73735) (lf 73735)) (node (lf 1333088032240467976) (lf 100064014712886) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 62128917192777) (lf 1130493675550572552) (lf 62128917192777) (lf 62128917192777)) (node (lf 16779215068) (lf 7305586267904576503816) (lf 16779215068) (lf 16779215068))) (node (node (lf 1187857) (lf 1008922875233304660) (lf 1187857) (lf 1187857)) (node (lf 417813) (lf 15301853284) (lf 417813) (lf 417813)) (node (lf 12691792317210438565960) (lf 1130507970007253012) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162411) (lf 8781559987581718446100) (lf 3162411) (lf 3162411))) (node (node (lf 12416376969) (lf 1008918473160097832) (lf 12416376969) (lf 12416376969)) (node (lf 1613893) (lf 7822338331533634011208) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1130514567882424352) (lf 1859683) (lf 1859683)) (node (lf 3473761) (lf 118758665027626) (lf 3473761) (lf 3473761))) (node (node (lf 158336117121054) (lf 1035944474071318612) (lf 158336117121054) (lf 158336117121054)) (node (lf 48933703852041) (lf 9150611997831264501844) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856716849) (lf 138001461477438) (lf 62129856716849) (lf 62129856716849)) (lf 1409031)))) (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 9150666042126304673878) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056439) (lf 16443228222) (lf 2056439) (lf 2056439))) (node (node (lf 221195) (lf 12215091254) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 16442785800) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 101164197216264) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 126454307045478) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1117002671636545608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 1130507970141470742) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 891797393983979546) (lf 3350935) (lf 3350935))) (node (node (lf 1270031589404983306) (lf 1117015860944044072) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125908377215173) (lf 8855446071655795523656) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370084) (lf 1103500666968145956) (lf 134155788370084) (lf 134155788370084)) (node (lf 3441009) (lf 118759604551760) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335435) (lf 1138794) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 8265042165009354391606) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 123153758896224) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 1103500669249847366) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 15033663584) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406084) (lf 1103478675124649996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 118756383326216) (lf 3326223) (lf 3326223))) (node (node (lf 14295408787) (lf 131952938975272) (lf 14295408787) (lf 14295408787)) (node (lf 106115691372703) (lf 1080980471687282772) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 1130494776270176282) (lf 15101305045) (lf 15101305045)) (node (lf 3244363) (lf 828753601907441700) (lf 3244363) (lf 3244363))) (node (node (lf 88521223348365) (lf 14362706006) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 954875279644983372) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 16443031590) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3219847) (lf 972885277557784644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 963886877818667092) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 8265123229802647207990) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 1117024657439916144) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 16443441240) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433745) (lf 12886179966) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 131956025983066) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 1130488178797658132) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277089) (lf 130851279847436) (lf 3277089) (lf 3277089))) (node (node (lf 12282224791) (lf 109964048269352) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 1035951072483262560) (lf 5033730115) (lf 5033730115)) (node (lf 123159933730974) (lf 1103473178908606496) (lf 123159933730974) (lf 123159933730974)) (node (lf 3359063) (lf 1071957877524906022) (lf 3359063) (lf 3359063))) (node (node (lf 10805829783) (lf 136352328155256) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489772093574) (lf 8043744303011894837332) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61030076833871) (lf 1130534359763107882) (lf 61030076833871) (lf 61030076833871)) (lf 123155772399712))) (node (node (node (lf 1122439) (lf 116558702215208) (lf 1122439) (lf 1122439)) (node (lf 10994736874783047434250) (lf 14228652116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901350691461298487312) (lf 1130496974085505032) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162371) (lf 7305631303900850290696) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 1080980469271363668) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 15436071014) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043093) (lf 137998642053140) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309867) (lf 90170020102166) (lf 3309867) (lf 3309867))) (node (node (lf 12416458901) (lf 1117004865827602472) (lf 12416458901) (lf 12416458901)) (node (lf 55530505183301) (lf 7896161336625625464904) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024067) (lf 16442982432) (lf 6913024067) (lf 6913024067)) (node (lf 3391845) (lf 891809488611885104) (lf 3391845) (lf 3391845))) (node (node (lf 10805829789) (lf 1026938374328189014) (lf 10805829789) (lf 10805829789)) (node (lf 110514274869385) (lf 1080980466318524500) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974510) (lf 138001998348358) (lf 1974510) (lf 1974510)) (lf 11543863402)))) (node (node (node (node (lf 548883) (lf 14630838362) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 131953610063926) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 8486529214475047567450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 1130512371275055172) (lf 2056419) (lf 2056419))) (node (node (lf 1269899) (lf 963870386285101110) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 117661435084876) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 10470015082) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1008918479602712652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 190221619183690) (lf 134700241387542) (lf 190221619183690) (lf 190221619183690)) (node (lf 3227973) (lf 7969741125347505913888) (lf 3227973) (lf 3227973))) (node (node (lf 87421711769747) (lf 131948912394280) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289221) (lf 1035937872572366920) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365639) (lf 1130500274633703462) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391859) (lf 107764890763326) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 1032203) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 8043699250522946633782) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 8855473108646722584676) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 1130534361642156102) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046280383705464964) (lf 16107405424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 14228111444) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834291348) (lf 1130507969470382092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 87970325725196) (lf 3162391) (lf 3162391))) (node (node (lf 14295408773) (lf 13422362664) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 1008923977160851542) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832803997) (lf 138001058578458) (lf 14832803997) (lf 14832803997)) (node (lf 3490125) (lf 828759099465662500) (lf 3490125) (lf 3490125))) (node (node (lf 990879889489084564) (lf 15436447846) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 8265123241897275113548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 134702523826218) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408255) (lf 111063962566726) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221568645) (lf 1008923973335646294) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 981884782781349942) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695943) (lf 1130484879457419272) (lf 1695943) (lf 1695943)) (node (lf 136905708437720) (lf 16846274670) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695883) (lf 1035937875927810120) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 126458870415456) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426882133) (lf 1130493676355878932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 93468420816916) (lf 3162407) (lf 3162407))) (node (node (lf 7896026205551422750854) (lf 119859653066792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161584323) (lf 123158188245088) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 1130500274231050272) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359067) (lf 11140726822) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 1008916279237279816) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 9150548947436481200212) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192058031) (lf 1130512369932877872) (lf 132507192058031) (lf 132507192058031)) (lf 11543052299))) (node (node (node (lf 1122313) (lf 10470015016) (lf 1122313) (lf 1122313)) (node (lf 95669055742090) (lf 15302393956) (lf 95669055742090) (lf 95669055742090)) (node (lf 5839167571) (lf 138001058430984) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 7969732104954111623176) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 1080981568782991446) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 136355548954736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272279) (lf 1130534358286712852) (lf 15101272279) (lf 15101272279)) (node (lf 3309873) (lf 96767089967126) (lf 3309873) (lf 3309873))) (node (node (lf 14564139157) (lf 116555346772008) (lf 14564139157) (lf 14564139157)) (node (lf 97926090784102505085681668) (lf 954873079279550536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 1130496975964553252) (lf 15369789603) (lf 15369789603)) (node (lf 3359079) (lf 11811815472) (lf 3359079) (lf 3359079))) (node (node (lf 10805813393) (lf 1117018063457157220) (lf 10805813393) (lf 10805813393)) (node (lf 972888033719779464) (lf 1117009264277127252) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974448) (lf 16845832272) (lf 1974448) (lf 1974448)) (lf 12214951990)))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 918839889314283574) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 1080983764853407834) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 1130522266879852612) (lf 1859763) (lf 1859763))) (node (node (lf 1206973497100812292) (lf 100066027978806) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228243495) (lf 126457528238156) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 1130488178260787212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260685) (lf 7453376393276635529224) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 109962706092072) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1080976073640771660) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 16442900502) (lf 14832853147) (lf 14832853147)) (node (lf 3211591) (lf 107762877497376) (lf 3211591) (lf 3211591))) (node (node (lf 8043492070650799079562) (lf 131949851967528) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7822338331541218279556) (lf 109959619362888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400238163494748198) (lf 1103489671985922086) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375481) (lf 12751339582) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 1080973870792310856) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 9150503894947532996662) (lf 30239321546787) (lf 30239321546787)) (node (lf 990904631520952460) (lf 1080989263351119972) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 1130522267282505802) (lf 16712130791) (lf 16712130791))) (node (node (lf 253959) (lf 112163072213068) (lf 253959) (lf 253959)) (node (lf 11216124826914795094032) (lf 126458199326806) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788950) (lf 134699570298892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293463) (lf 909828289194442764) (lf 3293463) (lf 3293463))) (node (node (lf 10256632915856606773254) (lf 14630469672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288670369) (lf 1008926176184107098) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101288655) (lf 1130514567479771162) (lf 15101288655) (lf 15101288655)) (node (lf 3260753) (lf 12349374500) (lf 3260753) (lf 3260753))) (node (node (lf 1302559) (lf 1409150) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 9150593979034708475980) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098538) (lf 1130511270018580522) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1138695) (lf 118760544075846) (lf 1138695) (lf 1138695)))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 1026920779055136822) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 1130488177992351752) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905573990584) (lf 76974940848136) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433759) (lf 1035940074951065676) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 15033417824) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1130496974890811412) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 104463537258516) (lf 3309863) (lf 3309863))) (node (node (lf 14563860629) (lf 918844280247222312) (lf 14563860629) (lf 14563860629)) (node (lf 15235342531) (lf 136352327729258) (lf 15235342531) (lf 15235342531)) (node (lf 15101305049) (lf 1130507970812559392) (lf 15101305049) (lf 15101305049)) (node (lf 3490139) (lf 12349423658) (lf 3490139) (lf 3490139))) (node (node (lf 1564831) (lf 112161729626188) (lf 1564831) (lf 1564831)) (node (lf 48933166964745) (lf 1008922871877861460) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436039342) (lf 16443113520) (lf 131957436039342) (lf 131957436039342)) (lf 126453166161960))) (node (node (node (lf 9740205152082650513412) (lf 112161730035788) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390292621) (lf 16644571256) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1130511267736879112) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 747672310303211528) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 1035951070067343456) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 954873085050912840) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 1103472078725873686) (lf 123709622493385) (lf 123709622493385)) (node (lf 3506485) (lf 891795194960723990) (lf 3506485) (lf 3506485))) (node (node (lf 14564139145) (lf 981902372551442472) (lf 14564139145) (lf 14564139145)) (node (lf 117111478853827) (lf 8265105225299742343240) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 1103486373316771876) (lf 1876069) (lf 1876069)) (node (lf 3359083) (lf 909834889216999492) (lf 3359083) (lf 3359083))) (node (node (lf 123708011454621) (lf 126455380951142) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 981902374967394390) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 2056376) (lf 811059) (lf 811059)) (lf 1572999))))) (node (node (node (node (node (lf 155653) (lf 13422911560) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 112162400469046) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 9150611998930776129622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 138001460625470) (lf 2007267) (lf 2007267))) (node (node (lf 900799099506311300) (lf 11544002666) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96768634470540) (lf 123158724870216) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 137997836746760) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 7969786148149640167432) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 1080989265364385892) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1035937878343729224) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 1130500273559961622) (lf 16711885013) (lf 16711885013)) (node (lf 3522871) (lf 130851950936086) (lf 3522871) (lf 3522871))) (node (node (lf 972878685320429704) (lf 1080983764853276712) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 117111747322053) (lf 981894678385999944) (lf 117111747322053) (lf 117111747322053)) (node (lf 195719848296484) (lf 1130514568150859812) (lf 195719848296484) (lf 195719848296484)) (node (lf 3285391) (lf 13289062470) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 868359) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 7527172402059630149686) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388872717) (lf 8855473106447699329120) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 1130514570432561222) (lf 2007253) (lf 2007253))) (node (node (lf 112711552868493) (lf 14228357204) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 117661971955796) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 1103473177566429196) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244303) (lf 111059801817096) (lf 3244303) (lf 3244303))) (node (node (lf 5704425477) (lf 125355869110312) (lf 5704425477) (lf 5704425477)) (node (lf 1432179319744348190) (lf 1008922877649223764) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14832853205) (lf 1103472078994309146) (lf 14832853205) (lf 14832853205)) (node (lf 3457353) (lf 10738073632) (lf 3457353) (lf 3457353))) (node (node (lf 88521223397517) (lf 13423181896) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 954875278302806092) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 137999850012710) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506553) (lf 108864805060676) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630618117) (lf 1117004867103031372) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 8043744286519220420662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449747535) (lf 1117019159881777254) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 2007120) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187979) (lf 12886179946) (lf 1187979) (lf 1187979)) (node (lf 132504104607919) (lf 125358956118106) (lf 132504104607919) (lf 132504104607919)) (node (lf 118211661586583) (lf 1103464382010146836) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 111060070252556) (lf 3178785) (lf 3178785))) (node (node (lf 10671546515) (lf 16107044904) (lf 10671546515) (lf 10671546515)) (node (lf 106115221553312) (lf 1117012567241195610) (lf 106115221553312) (lf 106115221553312)) (node (lf 123159933796558) (lf 1130534358689366042) (lf 123159933796558) (lf 123159933796558)) (node (lf 3473749) (lf 7969786164642314584102) (lf 3473749) (lf 3473749))) (node (node (lf 4228112411) (lf 125357211877476) (lf 4228112411) (lf 4228112411)) (node (lf 7896134315035445444742) (lf 112158642618444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574823) (lf 1130522265135022122) (lf 69826572574823) (lf 69826572574823)) (node (lf 112160656154700) (lf 14496235600) (lf 112160656154700) (lf 112160656154700)))) (node (node (node (lf 188423) (lf 1277992) (lf 188423) (lf 188423)) (node (lf 1333091880732491784) (lf 1080963974583681078) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 53331750363153) (lf 1103473177297993736) (lf 53331750363153) (lf 53331750363153)) (node (lf 210015244697710) (lf 82472499068936) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1140957193) (lf 1026937273742819412) (lf 1140957193) (lf 1140957193)) (node (lf 303125) (lf 15435907174) (lf 303125) (lf 303125)) (node (lf 12691900407449987498056) (lf 1103490770289606676) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195179) (lf 9932767252) (lf 3195179) (lf 3195179))) (node (node (lf 14563860617) (lf 1026932871938015272) (lf 14563860617) (lf 14563860617)) (node (lf 55530236715075) (lf 8043699260418551283784) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913040483) (lf 134700912476192) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 12349472816) (lf 3490145) (lf 3490145))) (node (node (lf 1297089471455674384) (lf 1117009267364134996) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12101460469257547055112) (lf 1035944469642133588) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 202317723713616) (lf 134703329247300) (lf 202317723713616) (lf 202317723713616)) (lf 1409163)))) (node (node (node (node (lf 286731) (lf 14228217940) (lf 286731) (lf 286731)) (node (lf 87650737709102135901454371) (lf 125356540198966) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 120410416455883) (lf 8486511200076538052698) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 16845881406) (lf 2023651) (lf 2023651))) (node (node (lf 352267) (lf 900819991501799478) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 16845438984) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 972878683709308936) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 1080990364876013670) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 109964048711752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 1103490770423824406) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 108861986488346) (lf 3547567) (lf 3547567))) (node (node (lf 10404368998033136959498) (lf 126450951569448) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853765) (lf 9150593976835685220424) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099004218327990436) (lf 16443015204) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457393) (lf 1507408) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597579) (lf 16107266160) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 900819988146356278) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920055308) (lf 9150666047623862812768) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147479) (lf 1130522267014070342) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552966797) (lf 15302099044) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 14227947604) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406036) (lf 1130500272888872972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178773) (lf 130851011411976) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670547) (lf 136350985551912) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550638) (lf 1117009268706312276) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305037) (lf 1130496975293464602) (lf 15101305037) (lf 15101305037)) (node (lf 3375437) (lf 747687703466000420) (lf 3375437) (lf 3375437))) (node (node (lf 121506840682637) (lf 14631141466) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 8412679180088710447180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 16845684774) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 13153992772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 1008922873824018516) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 8412697182392592056374) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 16846094424) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695889) (lf 918844285615964232) (lf 1695889) (lf 1695889)) (node (lf 132504104607889) (lf 136354072559706) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 1103469879568367636) (lf 1777753) (lf 1777753)) (node (lf 3293473) (lf 82473304375316) (lf 3293473) (lf 3293473))) (node (node (lf 14429708439) (lf 112163071557672) (lf 14429708439) (lf 14429708439)) (node (lf 5033746499) (lf 123158188081248) (lf 5033746499) (lf 5033746499)) (node (lf 123159665295518) (lf 1130494776672829472) (lf 123159665295518) (lf 123159665295518)) (node (lf 3424599) (lf 891803991053746214) (lf 3424599) (lf 3424599))) (node (node (lf 12819112095) (lf 12886311038) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 8265105231896812109908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324303) (lf 138001058758704) (lf 69826438324303) (lf 69826438324303)) (lf 136349911933048))) (node (node (node (lf 1237127) (lf 123155772080168) (lf 1237127) (lf 1237127)) (node (lf 1342130966160039946) (lf 14362869846) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 101553901350691461298454544) (lf 1103478674856214536) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 720650712538939400) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 116558702559316) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 16107044970) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 1103500665894404116) (lf 14564384981) (lf 14564384981)) (node (lf 3326251) (lf 7969741119849947774998) (lf 3326251) (lf 3326251))) (node (node (lf 14563942549) (lf 963886874261880872) (lf 14563942549) (lf 14563942549)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024035) (lf 16845635616) (lf 6913024035) (lf 6913024035)) (node (lf 3424613) (lf 108863462883376) (lf 3424613) (lf 3424613))) (node (node (lf 106113677910173) (lf 1026943871886327904) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502125705) (lf 116556689129556) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175186096) (lf 134703731900490) (lf 16175186096) (lf 16175186096)) (lf 136350985707640)))) (node (node (node (node (lf 548899) (lf 14630469643) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 136351656640566) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 1035947768177016922) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 134703328395332) (lf 2056403) (lf 2056403))) (node (node (lf 1400971) (lf 981884784794615862) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 119860458373196) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1103464381473275916) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 882780299124572168) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 136349911859320) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 1026932878112227404) (lf 12953526455) (lf 12953526455)) (node (lf 190221619183642) (lf 137998776270870) (lf 190221619183642) (lf 190221619183642)) (node (lf 3293509) (lf 91270202834976) (lf 3293509) (lf 3293509))) (node (node (lf 120407194837147) (lf 136347495776296) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840311429) (lf 8855473093253559795784) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 134702523793446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 891817185193279550) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7158066364012550996100) (lf 109964048785480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 8265060179407863906358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120960038027460) (lf 1035953267077333092) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800631) (lf 134703731048522) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 16644276344) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1103490769752735756) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 90169349013516) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670533) (lf 13690830888) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691389105) (lf 1026938375670366294) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 1130507970409906202) (lf 14832738461) (lf 14832738461)) (node (lf 3178833) (lf 7969786163542802956324) (lf 3178833) (lf 3178833))) (node (node (lf 990879889489084556) (lf 1409130) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118210990497987) (lf 8486484170782192386124) (lf 118210990497987) (lf 118210990497987)) (node (lf 61030076801067) (lf 138001058709546) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441023) (lf 8781560015069509140550) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000375941) (lf 1008923973604081750) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 8855446061760190873654) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 1103464381204840456) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437688) (lf 5903588682303826657288) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302663) (lf 1080973872201597000) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 15033253984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287348809) (lf 1103473178103300116) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 96766955749396) (lf 3211559) (lf 3211559))) (node (node (lf 10805764245) (lf 12885770280) (lf 10805764245) (lf 10805764245)) (node (lf 15235326147) (lf 1080990367291932774) (lf 15235326147) (lf 15235326147)) (node (lf 193520556769360) (lf 134702523744288) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391835) (lf 118758396592166) (lf 3391835) (lf 3391835))) (node (node (lf 1302683) (lf 1117002670294368328) (lf 1302683) (lf 1302683)) (node (lf 40136939708425) (lf 981901274113589332) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436235982) (lf 1130514568956166192) (lf 131957436235982) (lf 131957436235982)) (lf 1138728))) (node (node (node (lf 9740061023700435124228) (lf 1409180) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 94569476931722) (lf 15436611686) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 1103486371437723656) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 90169080578056) (lf 3252619) (lf 3252619))) (node (node (lf 5436088337) (lf 1117010365802020950) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 16107159664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043081) (lf 1130488178931875862) (lf 136903762043081) (lf 136903762043081)) (node (lf 3375413) (lf 12349259798) (lf 3375413) (lf 3375413))) (node (node (lf 12416458889) (lf 1080980466318344232) (lf 12416458889) (lf 12416458889)) (node (lf 97926681079912863791333380) (lf 8855392028460266979400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1130500274499485732) (lf 15504007363) (lf 15504007363)) (node (lf 3408231) (lf 118759067680816) (lf 3408231) (lf 3408231))) (node (node (lf 12953329821) (lf 125355869323364) (lf 12953329821) (lf 12953329821)) (node (lf 110514207752328) (lf 8412697199984778100822) (lf 110514207752328) (lf 110514207752328)) (node (lf 974947) (lf 134704671424600) (lf 974947) (lf 974947)) (lf 900819990092513334)))) (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 963875885588070454) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 119855224012890) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 16443277380) (lf 1728691) (lf 1728691))) (node (node (lf 9887797105876965343236) (lf 100066028142646) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468967) (lf 13691076684) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 1103469879031496716) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 891787498379329544) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 112161729380392) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 1117004870659801164) (lf 136352328261814) (lf 136352328261814)) (node (lf 14698569883) (lf 16845553686) (lf 14698569883) (lf 14698569883)) (node (lf 3227975) (lf 8781532972581023940640) (lf 3227975) (lf 3227975))) (node (node (lf 981871590655615114) (lf 12215222326) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412634141899923931268) (lf 9150666034429723279432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 1130511269750145062) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408249) (lf 118760007204926) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 1117002667811340360) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 918834387998048310) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960037978252) (lf 1117019159479009382) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712130775) (lf 16443326538) (lf 16712130775) (lf 16712130775))) (node (node (lf 385055) (lf 119859653607514) (lf 385055) (lf 385055)) (node (lf 1369155862660497424) (lf 14362165334) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14564384967) (lf 137998105182220) (lf 14564384967) (lf 14564384967)) (node (lf 3326231) (lf 101164465651724) (lf 3326231) (lf 3326231))) (node (node (lf 10256777031044682629126) (lf 15033172008) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 869299194036617376) (lf 1026940574693621850) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101255887) (lf 137999044706330) (lf 15101255887) (lf 15101255887)) (node (lf 3342673) (lf 891802891542118436) (lf 3342673) (lf 3342673))) (node (node (lf 2214846491) (lf 112163072344140) (lf 2214846491) (lf 2214846491)) (node (lf 127008023060679) (lf 9150611993433217990732) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630361895557480490) (lf 1130512369530224682) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 112159246352395) (lf 130855172161606) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 13221666949) (lf 126453166194790) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1035927976967716918) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 1103469878763061256) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056411) (lf 7305577260705321746440) (lf 2056411) (lf 2056411))) (node (node (lf 1695903) (lf 112160655884364) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 15301689444) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 1130500273425743892) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375401) (lf 108861583835156) (lf 3375401) (lf 3375401))) (node (node (lf 10805764233) (lf 954873077803057192) (lf 10805764233) (lf 10805764233)) (node (lf 14161633475) (lf 12885934186) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 1103489671583268896) (lf 15101304993) (lf 15101304993)) (node (lf 3318163) (lf 108863060230186) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 112161729790028) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 8855446078252865290324) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080995317645164718) (lf 16845766704) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9329000488))) (node (node (node (lf 9740205152083120300038) (lf 116559776546900) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 1572990) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1103490769484300296) (lf 6107586579) (lf 6107586579)) (node (lf 3350935) (lf 7969741112153366380552) (lf 3350935) (lf 3350935))) (node (node (lf 11879456909) (lf 123155772162144) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 963880284305670216) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 1130493676490096662) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522869) (lf 108861718052886) (lf 3522869) (lf 3522869))) (node (node (lf 828750302433935496) (lf 1008923970718318632) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125907571876035) (lf 9150548940839411433544) (lf 125907571876035) (lf 125907571876035)) (node (lf 195719848542276) (lf 1130507971080994852) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391851) (lf 107764488208452) (lf 3391851) (lf 3391851))) (node (node (lf 12953329809) (lf 131952938975338) (lf 12953329809) (lf 12953329809)) (node (lf 58829979623499) (lf 8412724221582542372950) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 138004682702958) (lf 679987) (lf 679987)) (lf 1572875))))) (node (node (node (node (node (lf 286725) (lf 13691347020) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 116560447045686) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 1035945570495938646) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 1103500668712976446) (lf 2007251) (lf 2007251))) (node (node (lf 1138699) (lf 136350985846904) (lf 1138699) (lf 1138699)) (node (lf 95119165653132) (lf 125357748158536) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 1103500665089097736) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 96766150443016) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 1117018062383415396) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 109964048547912) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 134702523662358) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277119) (lf 93468823470106) (lf 3277119) (lf 3277119))) (node (node (lf 972878685320413320) (lf 1117012562409111592) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125907840344261) (lf 8412724213885960978504) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 134701180911652) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375473) (lf 111063023091786) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597575) (lf 1106026) (lf 1597575) (lf 1597575)) (node (lf 6778298403) (lf 7822320307239519846454) (lf 6778298403) (lf 6778298403)) (node (lf 1495239061920104516) (lf 1035951068054077536) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 134703462613062) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 14362574934) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 123159530176596) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 972852292208951304) (lf 3260687) (lf 3260687))) (node (node (lf 1243039678052057092) (lf 126455380754472) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11732696719070564040734) (lf 1026937276158738516) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832853197) (lf 1130493676758532122) (lf 14832853197) (lf 14832853197)) (node (lf 3490121) (lf 118757993938976) (lf 3490121) (lf 3490121))) (node (node (lf 86322065875085) (lf 13691617356) (lf 86322065875085) (lf 86322065875085)) (node (lf 47833655337027) (lf 8855392030659290234956) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143297191) (lf 1103500667102363686) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539321) (lf 8781541999571487998020) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483200005) (lf 963886877550231636) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 8412679167994082541622) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 1117024657037197418) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 2056272) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 131954281513072) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 126458467762266) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430036119) (lf 1130485979774369812) (lf 14430036119) (lf 14430036119)) (node (lf 3211553) (lf 9395896332) (lf 3211553) (lf 3211553))) (node (node (lf 12282159251) (lf 16643981352) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 119859653361754) (lf 1597507) (lf 1597507)) (node (lf 1008926177661403294) (lf 1103472079396962336) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3490133) (lf 96768163708966) (lf 3490133) (lf 3490133))) (node (node (lf 4228112407) (lf 12886311018) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 9150666036628746534988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574799) (lf 16443064362) (lf 69826572574799) (lf 69826572574799)) (node (lf 116558702633044) (lf 15972810832) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 319495) (lf 12886179880) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 13423345736) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 1130494775062216712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563640382) (lf 7305604282303086018568) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214731789) (lf 1035944472997576788) (lf 2214731789) (lf 2214731789)) (node (lf 169328146415636) (lf 131956831289446) (lf 169328146415636) (lf 169328146415636)) (node (lf 123709622509781) (lf 1130514567077117972) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 118757188632596) (lf 3244331) (lf 3244331))) (node (node (lf 14564139159) (lf 112157300195368) (lf 14564139159) (lf 14564139159)) (node (lf 55530505150531) (lf 918844282260521032) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 137999447359520) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 107763951239216) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455674384) (lf 116559776301140) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12101460473106039078920) (lf 8855473099850629562452) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 202317723713584) (lf 138001864130628) (lf 202317723713584) (lf 202317723713584)) (lf 109962706608200)))) (node (node (node (node (lf 548875) (lf 14362001419) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 1008926170412744794) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 1130534361105285182) (lf 2023635) (lf 2023635))) (node (node (lf 614411) (lf 918834390011314230) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 13422805064) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1103512759717183496) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 12349145096) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 126454307209318) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 954875284074168396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9150593986187843240136) (lf 1130512368188047382) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178821) (lf 118757591285786) (lf 3178821) (lf 3178821))) (node (node (lf 1270064574955216906) (lf 1080990361923141672) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 125907571875973) (lf 1008916276150272072) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788124324) (lf 1130534359360454692) (lf 134155788124324) (lf 134155788124324)) (node (lf 3482023) (lf 14497022040) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 16643981323) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 9150485880549023481910) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 1117015861346893920) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 16443293766) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 15436316774) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 131955623329876) (lf 12819226791) (lf 12819226791)) (node (lf 9002984002601856041108) (lf 134702523580428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 81373255860236) (lf 3195157) (lf 3195157))) (node (node (lf 10537312389) (lf 11543756840) (lf 10537312389) (lf 10537312389)) (node (lf 105565935550622) (lf 116561118478420) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304989) (lf 1130500273828397082) (lf 15101304989) (lf 15101304989)) (node (lf 3391821) (lf 7969741127546529169444) (lf 3391821) (lf 3391821))) (node (node (lf 121506572181645) (lf 15033794656) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 9150548943038434689100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 1130534359494672422) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359103) (lf 118760409858116) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000343173) (lf 1008922874092453972) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 8486484158687564480566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695947) (lf 1130480481410842632) (lf 1695947) (lf 1695947)) (node (lf 25233924184) (lf 1130534362850115672) (lf 25233924184) (lf 25233924184))) (node (node (lf 1302667) (lf 954873082634993736) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 14630764634) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 1130491477332590612) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326241) (lf 84672327663636) (lf 3326241) (lf 3326241))) (node (node (lf 14429905047) (lf 116561118134312) (lf 14429905047) (lf 14429905047)) (node (lf 13356277955) (lf 1080987068757049440) (lf 13356277955) (lf 13356277955)) (node (lf 119861130412190) (lf 1103475377931894816) (lf 119861130412190) (lf 119861130412190)) (node (lf 3490135) (lf 108862791794726) (lf 3490135) (lf 3490135))) (node (node (lf 1319071) (lf 918844286689706056) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 8412679184486756958292) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 1130507971886301232) (lf 69826438291535) (lf 69826438291535)) (lf 136349911965816))) (node (node (node (lf 1368199) (lf 10469851176) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 14631305306) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901350691461164236816) (lf 1130500272620437512) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3195139) (lf 87970057289736) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 1008923974744932438) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161703) (lf 16643981418) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622509769) (lf 16442884116) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178801) (lf 91269531746326) (lf 3178801) (lf 3178801))) (node (node (lf 12416360585) (lf 1008922871206674472) (lf 12416360585) (lf 12416360585)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 1130534359092019232) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 8781541988576371720240) (lf 3457381) (lf 3457381))) (node (node (lf 12953329823) (lf 1117015864433901664) (lf 12953329823) (lf 12953329823)) (node (lf 119310502109321) (lf 9150666041026793046100) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175186096) (lf 138002266783818) (lf 16175186096) (lf 16175186096)) (lf 11543863422)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630871130) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 12214845494) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 8855473103149164445786) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 138001863278660) (lf 2056371) (lf 2056371))) (node (node (lf 1663115) (lf 1008906382558887990) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 123158993305676) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1130485979237498892) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 7969876220142187741192) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 100067101294632) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 1035940077366984780) (lf 136902151184567) (lf 136902151184567)) (node (lf 190221619118106) (lf 1103500666028621846) (lf 190221619118106) (lf 190221619118106)) (node (lf 3342661) (lf 12349341728) (lf 3342661) (lf 3342661))) (node (node (lf 120407060603027) (lf 8456585256) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 1035937873914544200) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427854647335) (lf 138001058676774) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506547) (lf 108864402407486) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1089541) (lf 119859653468250) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 8486421108292781178934) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713499443340) (lf 1080989262411546724) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798679) (lf 138002265931850) (lf 7986798679) (lf 7986798679))) (node (node (lf 385041) (lf 1278078) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1130512367516958732) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 91268860657676) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 14227767336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389089) (lf 1080981571198910550) (lf 106115691389089) (lf 106115691389089)) (node (lf 8265136760400524181660) (lf 1130511268944838682) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211601) (lf 96768029491236) (lf 3211601) (lf 3211601))) (node (node (lf 990878240020267148) (lf 16107536496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007083520195) (lf 981896876067078220) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 1130507971483648042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473791) (lf 972886377069412422) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074117765) (lf 1117010364392734806) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1958095) (lf 1130485978969063432) (lf 1958095) (lf 1958095)) (node (lf 1121531563521802424) (lf 7305541231908302716936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433735) (lf 1117002669220626504) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1130494775867523092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 8781442893991406600212) (lf 3227943) (lf 3227943))) (node (node (lf 10134659209) (lf 131954281152552) (lf 10134659209) (lf 10134659209)) (node (lf 13624729795) (lf 126456723128422) (lf 13624729795) (lf 13624729795)) (node (lf 193520556769312) (lf 138001058627616) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440987) (lf 130853024677926) (lf 3440987) (lf 3440987))) (node (node (lf 12819095703) (lf 109962706534472) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 8412724220483030745172) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957436235950) (lf 134701986218032) (lf 131957436235950) (lf 131957436235950)) (lf 109960223064104))) (node (node (node (lf 9740205138888510980100) (lf 12886311068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95668988559498) (lf 1572970) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933443) (lf 1130507969201946632) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 828753600028393480) (lf 3260675) (lf 3260675))) (node (node (lf 5436219409) (lf 119857237278810) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 16644030584) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 1103469879702585366) (lf 14564384969) (lf 14564384969)) (node (lf 3391797) (lf 104463671476246) (lf 3391797) (lf 3391797))) (node (node (lf 14563942537) (lf 1117009263874179112) (lf 14563942537) (lf 14563942537)) (node (lf 97926681115941660810297348) (lf 9150539933640156676168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 134702523777060) (lf 15504007331) (lf 15504007331)) (node (lf 3424615) (lf 130853695766576) (lf 3424615) (lf 3424615))) (node (node (lf 15100813469) (lf 126455380787302) (lf 15100813469) (lf 15100813469)) (node (lf 118760746303624) (lf 981902373625217110) (lf 118760746303624) (lf 118760746303624)) (node (lf 974931) (lf 138003206307928) (lf 974931) (lf 974931)) (lf 100064887128118)))) (node (node (node (node (lf 1335429) (lf 15301640203) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 981890284097585206) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 1080983765792981082) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 16845930564) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887797105876965343236) (lf 1573020) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 131955086458956) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 1130491476795719692) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 7969885227341442498568) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 116559775957032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 112163071967308) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 1130534358420930582) (lf 14698504347) (lf 14698504347)) (node (lf 3260743) (lf 108862389141536) (lf 3260743) (lf 3260743))) (node (node (lf 981870491076804746) (lf 1026920782142144566) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8412670170696942895236) (lf 1080973870188331080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1130512369261789222) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424633) (lf 130854635290686) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 109960223506504) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 8265096208204882935862) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 126452293779558) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 16845979722) (lf 16712130743) (lf 16712130743))) (node (node (lf 647199) (lf 123158188490848) (lf 647199) (lf 647199)) (node (lf 11216124826914795094032) (lf 131955757547606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384919) (lf 1103500665357533196) (lf 14564384919) (lf 14564384919)) (node (lf 3195163) (lf 12349177868) (lf 3195163) (lf 3195163))) (node (node (lf 10256777044238822162438) (lf 15301640232) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115624272048) (lf 1035947773948379226) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101255839) (lf 1103500666297057306) (lf 15101255839) (lf 15101255839)) (node (lf 3375445) (lf 108862657576996) (lf 3375445) (lf 3375445))) (node (node (lf 2214846487) (lf 116561118855252) (lf 2214846487) (lf 2214846487)) (node (lf 118211393151171) (lf 1035940071595622476) (lf 118211393151171) (lf 118211393151171)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999)) (node (lf 1277963) (lf 13556645962) (lf 1277963) (lf 1277963)))) (node (node (node (lf 13221798021) (lf 1080990363735162982) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 1035927978309894198) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843418185) (lf 1130491476527284232) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056413) (lf 666607517010395144) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 1080976071224852556) (lf 1695919) (lf 1695919)) (node (lf 100067571941522) (lf 131956697071716) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 134702523645972) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408169) (lf 8781541973183208931348) (lf 3408169) (lf 3408169))) (node (node (lf 12416458903) (lf 1026930672914726952) (lf 12416458903) (lf 12416458903)) (node (lf 15235375299) (lf 1117024661869101168) (lf 15235375299) (lf 15235375299)) (node (lf 15101272225) (lf 1103490771094913056) (lf 15101272225) (lf 15101272225)) (node (lf 3408225) (lf 111062083518506) (lf 3408225) (lf 3408225))) (node (node (lf 158331889238032) (lf 1008922876307046484) (lf 158331889238032) (lf 158331889238032)) (node (lf 44535120437257) (lf 9150593983432754987092) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 1130534360165761072) (lf 131407076245678) (lf 131407076245678)) (lf 131950724382760))) (node (node (node (lf 9731907717) (lf 123156846313568) (lf 9731907717) (lf 9731907717)) (node (lf 97318390243469) (lf 112163608428616) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1130512367248523272) (lf 14430150867) (lf 14430150867)) (node (lf 3449251) (lf 91268592222216) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 1080987066341130336) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 981894682815184968) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1103473178237517846) (lf 15101272277) (lf 15101272277)) (node (lf 3359031) (lf 111060741341206) (lf 3359031) (lf 3359031))) (node (node (lf 972865490509791368) (lf 1117010363385823272) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117111747289283) (lf 8265123239698251857992) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542244) (lf 1103489671851704356) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441003) (lf 13154844740) (lf 3441003) (lf 3441003))) (node (node (lf 15101075617) (lf 11543756906) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 8855446079352376918102) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 1130511271360757822) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1573003))))))
set_option maxRecDepth 524288 in
private def p34730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f62e18ae4a277197c026804f036d44e601c867b00f2090c34480150cda1c641d7513793f644d62e189f8a1ff11242258e248cfb1c8c061867d0d5519ee36986db0cda19ec344872121fd44ce35280c2a1ff43fc03c51318f321c72897c27d04e544b636d875d0e4144ae03380691b3d44a614991290bc62b9a894c65d1b4a38a4892844b0db619ec39083af07620d3425a8e37089e153a893c20504ed44961058242a247374c890c595069a0eca88fc65d2225447682d82ab223700bc13b511980ce090484182051b62445e1558276a1d70ba4875832ca22b43446a95113898e153a875c3371b99439e32e8449089642066ea90131ba54196049908084034194860823721ce08046da4cb1820a042c84e8d2c8403439c1578201068a430a100d0eb1ca6419487390c1055e07341988333060e0804658511180ea001409d510d81ee11148815101a202030a100c2011a111f46494892f0fa2173483f420180de44340e18200a20b4414887c4451909080603280e905320234887820101c210fc06186a10cda1bbc87782bc8403197406682010a95443e04b87eb0b6e37ba886cd3303ea42a2885c7ab0de143ae6e690e7855e0bec8385065855e01bc873820f21d6076c83250fda212030a5b0d0fd01852d663cc86b696ab2d845ac85c916a9442635b91078f321a9287ec6790d4d4196157906521ce024403790fd01c1441614990f7190a440e06185e322031aa415e86f38cf61bca87fc009075d43f6229820f00de184c30585ab04a143ee2db8d10a1f3022c0468d2ca1ef03dc0778c84a1cf0abc04890e300de394c0ed833106660bec1839065068a038486890e71b6a34246e68d330532070c045843f00ca41fc07b8df2a1eb34bc0e18d04a1e734b40e18d02a1d31ea435950e7855e0ccc17d90e9009a439a878c0c320f741ec34450ef8bc637ca876c2af00de43ae17d824ea1d30abc04890e305060cc419982fb20ca0d140fa80aea1cf35e46e6825f18e5419606480fb20c94396494892f0b92249a871c21704ed43861148bfca1bf0cd486ec2fb0659436e17490c8a0ef41dc6b746798cf21ae409d50d9851e435e033907ea12b425436950d5838604ea869c2af061d43460d290a8a19f15442a550cd827a432e25a854ea1930ae48078240a18f1ea436950c58f561afa861c1db066143061428289012a0aac85e50bf851242f61088276a1771ea438c50b98f561a8a85bc1cd054a42d619c8330a16719b4858c6c503c142be070843f215b077c855c0c320f61b12854c65d214f024c0ce50a5865a0ccc1528344a0e7185c305806d00de0c3c83950a381920b3a850c1cd066e0cc284fc0570122197c07c822f015e00bc0b781b3213b074c82d509b8d721e1436c5099827601d484bc6b3212b1ea434446af8f561aba849c7b10f2108de04a8236a12319ec36d508f82ea3242846c7b321171eb43be50898db6030c33d86a8a10319748404237855609ca118c231003e08da843c2fd066e0cb2842c093210102ee05e80bb2107082c1205081822a068283fc2b920fb030c377907b8f521a8283cc65d01ee0ae4377866d0d42030c220844320e941de07a8e48a0eb38cc8098e40a0e7035406b8332a0e3076c199506f8192032c199506d80de41ae1579069841e093a3c6c06f055e083c12846818d021e32833c0cb020241961a28330a0c701c41a7832ea0c3008482fc033045d417632f86150c060e2c255505b8cba416604981a09fb718a47ed432f88a60f1a196c32f01b60cb282bc645062a053c16d830ca0ab1384231901e8e0b18941c2853109551a163428704a0a7189427586568437086410d861ea0a318842808652a09f126c826c7470c9a1a0e34187a48d0f1a1c3d7504b829e0c3a824c12102fd411e31486688def1eb437b46878d0e1e6c32650458c6e0eac25c50438c521932820c215006940fe31a86688dff1ec437f503d8aaa1d043d6875ea07704c40d9503988f6145281bc62508fe13b42998131095940d623a849aa067149c33150318c7a13e4815502f85b208f417847958f2a17fa3a1c7a10e851d4e3d88752a05b040c167502b8c42194a33fc67f0e060bca3a5c7b10e9540a61a19027859a0b1407050258c2618147f45023855209c2810c531072210d23c3c6650bca1ebc3d88786a03f192480ec5550ec31e7c3d08760a037188c2c4501989a2405e2398498a02b0074018839a9fdb0d5c7f65013812e11341ab841aa0230aec807c6d30f521bba806c45303b2131c2a3500b87ae3a82000c009000a000422183d7096e0eb409e90098e3e401e3c286b8a00b034c06c8034842b084c10a861ea00701c422683c4a003025c7ffc44f08353ff62f585f31ff70a9c7fcc45701c13fde29684388cb318ec32c446b888211aa7fac52d0879196e310865a9fe701ac08080849fe31c647f7c7a90e69177615385dc9fdb025c22684128a93197c2b045458a9203742a24feb8c2a181c7f4c5350cc53f9e15682729fcb192c2bf8fe38f3a1dae3d6876a9fc314b43314fdf8c3a183c0e881d306193f761fe85189fb7192c333879b1fb31ec43d74fd78c32183c2d785ab0562093a5ffcfd717ba134c5ff4fd789ae13745e84fd589c2193a7e9c62f0c993f46241848500693f3e23d85129f9b3f3426b84d916013f3657e84e116653f2e22f84631775) (ReplayFast.packedGroup 6 0x15828d1c6030c1613743298aeea14b19746f191a30a8a13e4852831ca347142c8d1831ca34f043c871c1d520b542968d18de28477209c4158943065a08ec87181d306660abc15291a7214a365c6e682591af1469e508832d128620ac413823b21c6074c19982a505660abc309860b0cea08f42d68ae4a3472bc418d91a115dd438e32f8d33066e41ae0d988b084771f4469991a31a5e41ac6938259047634ac14182af21c541ae3e891a31a5e41ac695825d02de316a8d2c4dd1559468e19a832ca343467c3d7c7af0f35467e314864aa14b429469981cd216e4274868802f003a430411750a5a14a074c699519d83aa4666049865d0342067432f802f003a043c8cc822ea33707240fa819ca33309fc0dc46758cea364a3aac7ad0ea9465e2ab87610c991e7e3d0879ea32b34d48328d0aa32742dc86051919a12463e8328d32a31b1eb43a0518b84ee36da8c4c5e315d9461e19a8d32a30b16b42d784550bb5459e0fd8342a2bf18cc33451499c061124707510f8126443a88ec1d30665443e13a8273005e036c82d50f7839243ce08781a0a1cb0724868506583a24192823c0930cba411a850c0930cba00e401d8cb319c6411e08781a7033d1ebe3d887af208d427e69685b71a75421e11d8dfaa0cf032407f9066a023115c2ef4cd388ae32c62f985da93ff042c8b849fb851a0a3c6c849f984be35c23e8c10f213908ee15b823b0fa219d23e9c31b06320cb211dc23b0fa30acc0ed82ba8b970acc147806721b210fc2ef85db0b221784808912485770ccc18a833084770aec0ba82b704760aec2e581bb0cba41944da8e53047208dc309860b0b8e16dc4dd85c30b92173c80985b10bde27e22e7cd63037e34422e5c17502c619c215dc2bb1252097464642bb847606ec729828f0472019c11b865d0c26182c15d85c70b6e173c338905b005e0074117915d0b9519c68af8cf5037a33e22e7ce53046e08ec15d85c70b6e06ec11c865d0c26182c17e90650666037c33881bd18be153c263825d0b9d19c611c865d0c26182c62d8d3b04ba404c2e7c5b121c9171e0dd8d51037a06fc69690651a050aee11d80b9016a394c11b90872142034406f85c721e631ac12e82ba8b8f0a3c11c80670cba184c30585b70b8e09742e5d0e5125e16442d885c3202645222e3c1bb0cba315c64081c30836316c018905a8477394c1478067046e172c4dd823b0b8e0974338817502d6315c6358c53011a082c083813b0d721e1487b85ce8ce3171c12e8e53047208dc3e887d318d6443c33847d38b8e09643e8823b1376394c2e5828f00ce08dc0b787d31ae633f4669808d0416041c33cc6790b9d1f4e11b87d3011a022484f8ca88fa71f4411d8e530b960a3c03382370fa6340c658813b0d721e1435380c30892112c8c147d380a2197c0b787d1047626ec72985cb051e019c32e820b213e08bc0dc802b005e067c2e787850d72347409d810b020e332a2e7c0670d4e1b6406185cf04911f460798d6c8b8f26ec729828f0472019c32e86130c16439449487d30b62170c2e6901320fa459c4ff80f302ea171a11dc9bb1ca60a3c11c865d0c26182c174832d066e08ec87289290fa61f442d889ff01e6404c2e3c5b71ac508ee174832d066e08dc12c823b13f637241478067011a44742e185c704d6030c85c86e4a23b0234147806722020af42e686ef04d61ea437149fb81d245840798c9f213e3522338c0671ca60a4c04680c30d4619c4372820b0cba184c305826b0b6e320488e90130b2a16c44fd85c32201460e32e8dbf202636f28c0c20b0b2a09228bfc7990dad45f609d8d02a2df03bc0748c4ea2cf03bc4ff85b71901457612c825d18c5172e0eb82fd210e0ccc06f82ab0b96058c8b045cba0ca43e42e58d5102c605646358cdb22ba27f4667c6c90cdb1e6434645cb82c605642e5866d0d121b148ae8c5f13fa333a8aec65d219f433c0f345cb80ce0a4c35086d301861124225911d04ba44942e585cf132d447632e8c81202631fa4fec06704ba457233ace53052608048ba9167223a19d40eb9065210e34ac6a681bd02c6319c03190ac8ceb080488e91671ca619746808675037606fc0e18d4d1a564284049905b21a2037c1558031218217bc6d28d910836178c6d085b713f94476043808b011a34ac6c881d32239459e079916f1a9919d61008d0122ce019472991750526030c35086a50cda19d436286b722fa353419b832d05d204ea8bed16700ca19748bdc13d096a079c8bcc5510a8945de2db8da0a2eb11146d2517383ee152a8b8c065018644240a1516f81de05d46335167820a042c8b3516d8cba432a8b5c0f7018545a62ca8e30a2cf4274695516581ba0cca8b1c65d202638a28b0c0f301de317a4ffc23701e603bc6a8817518d50aee11b81d320b6043c66d806705260cdc868832d19520ba4020809b0d2a1a5c33686710da61bc412382bb0b8217144ff515f837e070c6914a6194c629842e28a5ca2bb00ec03a515b8c2e182c0e690a1061e0cca8accda10b2a38928abc7ab0d2d41f683e82baa2ab19746958d3b0b2a404c69c5153a23e38a28a8c57f212717fc8498768a29f015c057514d8daa452e3d586e4a20f441c36b511f88a6447a8a4cda1190244940779010a28f06f48a2c0c3013a1a843d48694a287024402680aea283170c487513f95d6)) (q (ReplayFast.packedGroup 6 0xd1c019806307aa449c1d7522985d2093a913c6ab2443112c2218e488d571aac2218e468d57037406d85db0bc2177c2c8868d03aa477487c81bb019e018c32e92211b92391c14b83d901861aac35284690f32107438e8417075e0d3471f5225896a488e085813c8d57197439c873d0f321c2c38e86ab075e030c1a3834d052e106c6df522183b6383290fc66d0e7148762db826c88030a5c009801503221004137521b807a097c03a5219839e47ea87fd0ff1c66111c720521783b2342a90ac6a10185484e90182911b6d48461ec846ca41b483414e829f1b3148366d7829b1c1d482e2ca8da4a113422412151f98b6e2b22346c68d03b2347236ccd1f0cba184c305826f15ca1b942d887ab20261a8c688844901851a36346920b0db247e28fdc65d0892112c8fd46d98db2075490651f98d1a44460e781db1ab51e4e3d687930bfd1b6604582ed053606ec03181cf239e1ae43c286d90dd2444412e825b1aa647e4907c20b04d148360e78d22a4171a340e78d4ca4131974537468d83b61a328bdc25d1bb937fe031825b007a01d2346c68d1bfe07546a14dff821646da346c68d03aa34ac07681bb1ae7018c39dc10b01161b040c5468d83ba075407681bb01ba036c06a80630cbe19741768d352316022c085917b036606d46b981df00aa0d0c36486cb23d21e643c28db70ce61a3435b86a70e760a5409e80c3096a15142a88dff00ee005c1e783a9068e0f147004dff8192036c067803d007e35f46ff827f01660b4420e84310bc238142358e02a2f707541768d350116462c076813903760324067806322f638149048037007200f401f8cb31afa37fc058914f086247d4701825d051e110483f50f1a1e201f2904c1d51a6a042c04581dd01da06ec06e80d5019e018c32f865d00ee1a243d4866b0d66005c09e8347096a106c2a28e030ac20d2c1a68dff1c020fa41e2518b81b6033c102820b231545ee70283d907c6482470084bd1c1135ce0ea82e9065a0bb469a810b01da06ec031917b03c21b243cc868d0d6e35cc09e84b51c0a48261e780dd01aa0f641ef8e011bfe0d3c1e2517b83aa0ba419682ed1a6a042c0dd80630cba15442a284b5027a1acc3d486891ae645ec70484bd1c020f64702517b8aa638126b9c65f03ba07540da82e9065a0bb469a813901da018c03b807d007a09746b991f48d83197436086bf0f321eac35b86c722f5481e2c885dea40b372c8ec8d8e9ae7036c8f491ad1ae6076c8f88d7ca2f312d48bc5203852e0a346e752018b4e177a66bc0390076329c8238cd6a3ff0a7c6e551fd8b4e38c2893c59104a1444606d80cf210609048938d50a133018c888875d0db6090400880072131444603186910d764442883d107048d47ee6b190131ac147e66a891d91a9147de0768d6ca3eb373c1768d04a3e70a9488e51f18216070c04682ed0316473c85ecb590d8142e600b80c3217219ba6bacd751b62025485e51ef854e177a8ecc21123b147b638e83ac8d87071404586c28e271e6438951eb84220a12391c70b0e4547a6048827b04e51b0e192818b0e121d7436151e780ae09f4108822ea3cb1eac8f1c6a301854786061846d1fde1a828efc2a70bd5477604a919aa3b703f416751d9812a09e413a51d7999e077a8eac20f21d94616309860b2309474e03180e5013601dc8e8c66d0d31473e085813aa37f040c8df51cd80de41a28e5c1d3238b0a9419851bf8392416c011802f20ca024c30b860b216e46fc18951c388ea12628ddc08d04d11b860ce8d43136a1b848e291c32375472685287a28e831d0406151c3a0ca024c30b860b0392416c868802323260c34189919b050a040c19d91bf85460b4c0708251237b17442f546e1936a350c04986e10392416c868802f23851b868de8d4320ca26d45788093033a250c03986170c1646fc8dc862923920c4c11c919b050e0a0c82382b702fe133432687a30f1e1b8413051c983a60aec15582a50505471e82d810f0371471683286170c1600bc107909d062546f68de8d430126088c0e490d120b600bc4da91c385120a1c8e0c2a104ed46fe0ce8d4300e646e418c831516b546f60ce8d43237701cc8dc831514ed46e683286170c1605f43e8830ca36f018c07681bf03be04ec8dacb590d9146ce32f865d236315842a251af8e7a1c2c34f469d8dd61d7434e51ad81fa09fc16751ab8c5241528a7c09101fa09fc8a751a7a16e34ba8d2c1f50365466e10b82a904ed43de151824ea14b1e3c370507b818641ec03b506b803a01340dc819e8e831e14353423b82d205bc1a0419d94222bc431a882b0cba2b2411d8a77063e1d04852831b15de41ac0ce919b155a11d48d390f70c99466e32e8ac90cbe180c30a84ad206e133455e864d08f643de3ce87550a290676415865d03aa0672835c23b14ee0c7c3a0882b214a43dc32f906aa1ef0c6c577882b0cbe180c32e861503de07d40ff8179033a2b5425691a51a81429632e8d3323360d023a0c23b105629dc18f865d0e822bbc18d8d3321ee0d023a0ca1115e218d453b8741234e429455651a7899a197c26e8ad5234707fc2b0474182421974564864d0f3a1eb43a090a5206a2ab2852c13111611a0e3418746a0d30a8c83447618ec2155a11dc23b1a6a197441591a703aa067432f86030c2a429470484ad155a468c56a91a983ee) (ReplayFast.packedGroup 6 0x1ea439a84012442486c1538e48a4431a34031865d07b244bc1d683fd096a09bc2a7820b08ae36ba90dc68d00c619748bc854f096a0ecc2c885df1c9145e622b8e48a25f018c32e83d9075a45e42334d9d838a022c89783fb1b3a486c9179221247348e439d521b87f6460c6ddc4431b81367632e868d089e153c25a809708360d441a3803320260c7c0318dbb233648bc13b920d0542030c35086a50f521e64344871d249e36749418d9e9b3b018c1d683b307aa16546ce4dbb8cba1a34227854b0aa2025c20d8351068e105c20e83fb230636ec91e83d50e321ea439a84671b8144be897921b088a112471b521ba25e0a7c0e2808b0d1a018c32e80c30d421a9435387a90f321e1439a871d0d6e1c1c90d91dd1b7e0c9c6de911f08a648946814327a3ba018c32e834d064e37046d885e307b211b48bc83aca47b1a34031865d0a9e12d41d683d91b810c9e151834d23ba01bc14f80630cba37041ec9243075a164425a85450aa2095423682e90b8a0c9a90dd12f053e071493f8ca32436071414f808b00c6030c35287990d6e48f4944c68d00c619746cf911f08a63404912d2250a9d48f614f806301861a943cc86b70d421ea4377831f0d1a197494480df0a9e12d4941911f247a018c8fa81411a094a2604a868d0cbe19741398277004a0844144928308a6153c2a580e1097a03ec2b052838d421ea4377829f1ba648f612e82b8a4370a7c04581c500c6030c35287990dae1a843d48689074a486c6d091591baa0974121800700e9486e045806301861a943cc871d0d1a19741a6923d1b26486c06f854f096a0eb41ec8da4a437025435087a90d12018c13b8211243635c291ec34d012a018c06186a50f321c74346865d0b2a490c1d984b50a9e037c13b8dd9040a48f2651c0950116018c061868d054247648f48277004a08146519283250f197c32e84530a9e152c07084bd250b040c2b052838d421ea434a808b1b0632dc01e809a9947022c03180c30d421ea434a8ca3007a4a0c04d8ca6a507018c2ca825b2111328e35087a90d2a022c6518039013549fe14f808b038a018c06186a50f321c74346865d1b7e36449408dbd223e114c93f8d02a50316549218dc0a25f1b0472092371b9602548cd8daf063e48340e2808b0d1a018c32e80c30d421a943d487990d121c7493b8ddf04ba44bc719911f08a6347c93fc54f02160bb425a9170a25f0d34897927d87b23922897c0950d1a018c32e83ad00f212d401c803d0a9e330c6c780df225d49de35087a90d12372c04a919b1b5e37fc90246c1a24e1a3422b81c524da47dc3609277223e49bc6c88db11a0649ee12e927985da426293bd2731c4a49d62208e28a4e7111c2218e36a3ef0a4414d8d928d831a349368457038a022c03180c30d4a1e6438e86d70d8249c46de91f7055a481a938c65d08ae153c25a81c50116447c9378d9124d6340a937c2ad196147de0318d9f1b7a374c04a82ad04ee097410282428d83197434684570a9e12d403186c1069a0ecc1d6859107b247dc2ef526d8cba115c2a784b50a960714045865f0c26182c15385df0b5e01c488f84bd0ac2040c07080951b7e36446e08d0305361104935c10b05da45c2934c5e30bde499e57a85c915d949962d892638b2a2b928f4c2a123d14986702925fa1be37ca92ec0cd05a5496e07680ef01e238146ec9259a16e359a33ac6751b2d495e700833124ab0cd46f552519b324944198525386a203f421e5251866a365a927c0631b5e38cc6ef8e2304ba00fc1ea8078a49b17ac169524b8072027a924c33b1bdd491e12e90d8a01f097415f900f2105490e2208063069a490a922c06324870f641d7524181de039465646e380f21a243d486e304d148fe39a8468a47b09748445073a04e0cd4839523b800a01da917c095055a09dc019865d08a2106a8fbc2ad1b811b060318dbf1c6e02548cd82ad01e21b026c2c5af0bbd1b0613b83d91b42084414d8d850186096c01e86a50cda01e2346c1cf0d191aae9008e288d1b47dc34681d501ba036c32e86ab0d8234e48099201245d48e62229162a433342c6888401081143ee86f8db49ae747746da46c1839e1aac34681bb01ba036c32e81db03b2383c87d86c1202648049158d73243148ae68f84491a211b060ec86ab03aa1a348ee90f90376018c6b08d0f2472042c3604e0fa4560a5c14c8e012402383a915d1dd1b6e36f490091fea1f7076435581d50d1a477487c81bb01ba036c031865d01861a8c3d586bf0dca48e480992012456062c008810b04de43ec68f522b8d1a477491552399a1e042c0c55219a43235ba91bc4411c91489e3cc8672a3fb47fc91d5127a3ba372283ad1fd0bbd1cee32e90748d57075434691dd21f206ec03186ab244e1cec6a28d2d224e0a64061473ba47248dc0dd806303b6444439d8d0aa47736dc14c8e0ea47348dc09c81d7242d48de91386ab03aa1a348ee90f90376018c8ff80c3224e073c91b5127a44e1aac34681d501ba036c06a80cf0cba48bc20d912706a234da91bc68d23ba48ac0ea868d23ba43e491381bb00c61aac8ff80c30d461eac37286bf031648d60088268a45748ac6a8523387b201da918c063027948be34691dd03aa48b6370909f1a8910262db8408a457075434691dd1a5a06ec03181d90e76340a8ffc29723fd449e35287990e3a))) (q (q (ReplayFast.packedGroup 6 0x495c8ac921d0761495e32e9251812e106a905c29d1b49328e225865d0d1a153c25a806324160eca208c26d074a26446ce8e5308961974346854b0aa2153c25a808b00c60f64651841124ae16549288d99053242dc06181bd1a99495e03189910cba1a342a784b50a9615441d28d9d1ca60f6430586130b6244fa928c3a50cba45642ca80970836364401991c0a27f112c89f8ff187623fc4236441188960e9432e86a10d4a1ea43cc87350e3a119c1d683b1083a0d1c208915899470f641d289911b3a394c225860b0c2616c432e868d0a9615442a784b500c60d341d687190f521cd4236846707fa178457885c52529264613686130c16114c22b8e53132238049328ca31ba617bc10085e31b3e16c412e898f931e264c2e4899a99471a3406f826d08a6495c4c8c26d08ae394c22986130c16328c70292511bb217bc1008da50b62165412e898d131e170c4c852518d1a037c1368ca31c0a0cc419a8df2994709b422b8e53089e328c92885ef253608047018dcf231316dc8c4529b88ae49442f78e5319460f6422784530c26182c2d89129253316dc94a8af10b8a2bb2894c68d00c637546d0915904ba44a2908c6a50f321c7435087a90e6a0f64031865d069a490c1d68595096a364c2a285e324214946136844f24a24a6470190df1bdd4a6622b8e531946114c2db8af125322b942e285eb15d94a66309860b0b5549461368ca3089e037c34692511c060cc419a8deea4a3115c30584530c2616c41368e5301be1a342db8ae50b2a4942651c45704da328c94c91dd040236da94cc457194617bc72984530c26182c2d89295252f16549348d92a52b44fc573528184ba178c83e50fb85260a746c94ca384da328c8ee90fb1b6d328e13684571ca6113c229843f01be034c045868d00c6184c30585b1252a4a4c65191e91b6e364485b829d2502171c33e4ca384da32cc65190b7037a327a949c65f0132108421c9292a52b36fc8ac8e0304e644fc19882c915cd4a4e54e8aa30b922a6a651c4571ca610fc6548ca7053a328a948c039069a108404e86990d2e1e643d5871d0e6e44ba947c2ed251b16dc508526588a638a2927c06f05460382371ce371c9216dc3715239997a47a46e051639b9647a46614d9d8c26182c927426d84da209e0788e468b2f1b942cb46e3874a184c30592651b4909b6346865d1b3a0a5c13683fb089e152c413928d0dc642648b18e13888a1df439d46e3812e1974227841b06a2404c709868d004e022c6cf92392516374c8b1825d041600fc03183df0dc548e61fd9238a51b209c32e868d04da113c2a58d9d0896110c7248e17056242646584e17812e1974227841b06a20d1c013868d2516385a70dc3db07aa386a70bc08b00c636946ec8e170416097401f83d500f21a243d4866b002e04240858ceb1a2a05646f948278cba1a34136844f0a9615442a784b5012e106c1a88347082e10748098d9d052e0714045806301861a8435287a90f321cd438e88271c26458c939c3df08cd426604b865d08360d4401384170546038407e8ff4904f018c89783ad07aa385a136cd9d038a022c34680630cba09b421f854f096a49cc4138e2500e2447c688810b027a1ae43c286e92132480472084451c6d48061589200a133344421f8297063e1a3430b860b1b420c4c10582ed04de1fcc50b90990b9a0974720928b1ba9209e1369273087e112422083ff104e392415886aa904f20ac413865d0d1a10fc2a5831f0c2e182c946928b21fe49f46d7911f05da0c4c508528d863e29dc0ff8342a517184c30582a70bbe4a1c2d7522580fa11ae66781e684db367414b81c501161a34031865d01861a8c35287ab0f321b9435b826d08d6165c712911f08a64894688446b84da367414b808b038a018c06186a50f321adc346865d2442153c25a923d20ea4a24235926b1c4a447c6885075856241d291ec65d0d1a48842a784b500c6488c93e446b8cba1a34910854b0aa2153c25a8d9d052e022c0e2806301861a943cc86b70d461eac37286a10f521cd4944820b04de0ff4935927d247a45ec2ea85e108d64a0e8a98d14a2f7018c2c8917b211148f6153923ca4fb38cc88f8d1ea4d70714045926aa47b018c06186a10f521cd4723865d0d1a48842a585510a9e11ac23385e107c6176c72784bd1c65488622984571c6548761ec8e36a4231544236426d84da367414b808b038a018c06186a30f561b9471f8597852e022c90e426da422165c1368e412437115c3bec2b1196109b66ce82970116071403180c30d4a1e6438e86a30f561b9435f868d0cba100413680df0562153c25a927d0759165e9088d9d052e022c0e2806301861a943cc86d70d461eac372921b1b423754105825d04de44942b485b90b2e1df43d687b30cca252290dcd9d052e022c0e2806301861a943cc871d0d461eac37286bf0d421ea439a86ef04ce0c7c346865d080248848bc921b0a9e0ad425a83b30b2217542f08da51bb2097415f52119b3a0a5c04581c500c6030c35087a90e6a1a3432e923d054609b472084570bb6152c2f08e370aa24842136cd9d052e022c0e2806301861a943cc871d0d461eac37286bf0d421ea439a8401243644bc1fe826ca47b0e94309860b247a390422b924f854e361291ecd9d052e022c0e2806301861a943cc871d0d461eac37286bf0d42) (ReplayFast.packedGroup 6 0x113c35387850e0e1a943cc871d0d421ea439a91dd24ee0c9c6df4a539bc60a8c03782ff21ee0954017859102a612d41d8418f852e030c35187ab0d7e063a4c8c6a50f321c7435187ab0d7e490c92289911c05002634680091946294a6c1d11f1b39328e21f92a694a7294c004868d254d294e004868d054a0cc419a90b714a606f46ab4a5388ae002472982a50d1a0cc419a8d970d1a00241528331066a42dc0458063053a030c35087a91aae1b140ef4a51a20e030a203c295210500260048e05001209b4346865d0c2e182c651843f080e360c7149013223e0c4c9158e4922ea0bb452985cd14a1360e2258e4899470714004826d01161a340318d83080e483406186a50f321c7435b8e4919464a240048d83038a022c031868d04da101c90680c30d4a1e6438e8e49194619742a784b524d64a0a6c1c26d0cba184c305845308ae45e49328da50b6230662ca8ac68013002460c843f08861114220913f0e7530660048d9904da022c34680630cba44bc2a7854b227e12d42a8920d1ca64a8432e86130c160e941ec8d830b2a16c438c8c19182a1ea4907c5c30e6a11b2897c26d0116114c22b844f1c02394c7018595069a490c955871b08031eac394400984da1a34004843f0886111422084070e7500260e2826d01161a34031865f0cba00242a7854b096a101c90680c30d461a943d587990d7e1b94394871d0d6e360c200923d251201c4809911f097a49ac90c856124fe040c716c09505420382200c65d0d1a153c25a826d080e022c0e2806301861a943cc871d1b061a8c3d587290dca1afc35087a90e6a1a242a585511b3e38cc9358d0f097e38b41f18467083a100471290eb812e105a200c26d011610042108409196e47a46de4d8380c60f6487544078cba36741538071102e4a1a004c1c504da022c031845308ae113c90680c30d421a8c35287a90f561e6439a87290e3a00246cf8da11b5e0d3492d912e8013022c0e2806301861a8c3d587290dca1a843d48695089e114c13692b107b248847128d83080e100c2db8009241d4ac604581c500c648ee06186a30f561afc35087a90d1209b491d8190a113018c06186a10f521a2403c800721114abe04a8273255b0b2c07052ab8812100c6db842123d232ca954c6a30f561afc0e292a584da4a8e045818ea41f36f48f4809f196d360e14d808b084232dc8f4920f1b7910060e2808b00c6002420080791b7a096c8ec8d82a4b7102421092559b2247a465350eb874a0eb41d88347069a495c8ac8e4099a732cc8f48db693230714136808b0823004c0c8426d84da496c92a841125460abc6698200882343ac208865d0d1a26442a5854f04da4a6c32f90f51c514956875841124aa4a94045868d0cba36946ec8e292506097480981c31c6e112486c52a5a5521974346899125494aa692a85bf082209b432e8e012552404c8a45255a1d6197434689910a96153c1368e5324aa4984951c26d21d6381292ac65f1b3a4a6c87ac4bd0ac143ae208899104da43ac8788e53088a43d41008dcf05264a8a87ac26d13221974346854f0a96104487590f11ca611148ee84b50116197c15190f5066642dc1748307253a27fe2b084bd1b7a343c14c89fea1eb09b44c8841121d643c472984451c1e4a8a878c68d056248042ed8e01066249542f950eb8822197434689910a96153c25a865f21e2394c22292a9254e17bc87d92ab223e12f42b090eb0bc643d40e18d0104ba251287ac4450116018c06186a50f321adc9239288a1d7022c0c490f51a0a042c8759170a55717bc309860b1b3e374c2d8825d0bc6263a954d20d25454a9e32e92a58a96153c32f86170c160a9485b83310666158419a84bf061d4a8e208865d0d1a26442a784b504da022c03192a19c02447c685810b03864a7e0619109027943c64c8826d227e43c41458cb0a1e309b44c8913f082219749308e0121e2404c2208e02a4c30acc65850f18822197434689910a9e09b404580631b3238046e7825d223e12f46858e0903860f8c878513f8cba1a342a5854f0cbe367425e8561216e3832208c99104da104489f92610efa0804702529781861a8435287a90f321a2438e807700120eb2930d13f08224984729860b074a184c2d88da524d317bc2ca92949b0b0e946c25261a27e0e944c8826d1b0a0acc7024d858c26182c6c2513f8822197434689910a9615442a784b504da018c22183d9227e482c72982011b9e178c23687390f321c7493483b0a4170ac4905513f87b2104432e868d1322152c2a8854f096a09b403192591ca6182c1d286130b624a5c89f525987b2110c031920b05160acc1568db71b32373c105825d24b20eb41a3834d24ae380a92cc7190e421ea43ae87350db611b412185e10b221752208c26d08224964930529d831206f43388d5b250b0c1c199525988220a8c346865d1322152c84c91dd0aa2153c25a826d0116018c22183d92416394c92c8e031b7e42dc19982991ac60ba418381bd13fe344292cc06313221974346854f096a152c2a8841107b2110c32f834d075a1c643d4873508ce0ff44158a89249e13bc942520b8886176c2ef85e11fe316447f84411874a2644136808b00c63674729844b0822482c651871d0f321a9406181bd253649646ad529ba16e3812651c44b074a1974346854f096a018c6518347069a)) (q (ReplayFast.packedGroup 6 0x377a260c19100120afc6db8dbb23060fec36042bf887e49ba0c8c00904da06444c882bf0402130432e893a93ff404c2d846ef80c609744ff46d39b820aac6b942bf831e002415f921b1b490afe0c88d75051a1a344c882b306660ba4031825d21061b4c3d486ef057e178422b85da9aeb26441598191031e35ce346833305d2018c6e08095233609dc6d2820504ba0a3c8644c19831e0024136865d159e2b242f78d751c9126460c78c190116018c0c880091322477490980c30d461eac35f92a4994745dc6d74c19838a38124c8c191031e3694702829b038a437a39dc68900f9063e004826d0d1a197430b860b031e10fc221844508821cec70992610cea2644809911f1c0630646d04991888609b432e89911b3d30661898d1105da28224c8c25d127519d632e9080831f0024136865d183217bc0c782011ca606442f189850983097433a4191801237720c7c009183217bc136865d1c1e43c460c819123ba47f4045806304da063c00485ef1c1e41d40e280c30d461eac37286bf1945064687d8e0f001230642f7818f04da1a3432e8991032207140e18d72832330649068e0f0116018c0c88e53250236620c8cc191c1e00242f7826d0cba43c460c920d0116018c06186a10f521a24136818f001217bc707899100e243ec6d7825d032201e41e783e307be393c711834f078a12d4260926b1a3d0646045806301861a8c3d586bf04da064287dd0fb1c1d41d632e8e531c0236dc2f1901320e943ee0048c190bde063c136845321f5328e6518dcaa1f7197471990f18bc62b2a86fc08b2133018c12e907e9323184c3058e330b622642707c009183217bc1368e0e983330640048ff188ae498260cc0092436063c346865d08ae30640e281c31c0235ce8898d0a9833063c60c84570012022c0318d731b3249bc12e828f1b6e082c8bd85d50bc241f26b9c0090be6022c031818f18320a4406186a30f561b9435f8ca308ae176c1568dc8983300240458dcf1ba6071422a926f240236c46c991f7041645ec193c5f30ba9063e004818f0bde0c9c1ec826d0d1a018c32e8e0f1ca6153c2a585e3132212d42a88ff09323178c6b9418f864e00249308009064e1df4346865d031e07142a7854b096a154492c418f87b2063c04580630012480c91d418f8012063c4c891f7051e36624c8c18f064e0f6404580630186306491782ad240e264260cc08b00c6030c35187ab0d7e1a843d4868904da364412e8079032300140c8418f8012373c6d8922f055a063a193c00904da197419391dd08ae08042f78e0f183207147298db7089e178c83ace030b6e306a60cc26d00120c9c8ee8457040247f4045806301861a8c35287ab0f321afc372871d1832328e136808b1945383e32e8ddf15922b3c6bac5c3159530662f7865d1b62372c2f18c1f18361724921844f1b7d0c9e1ec83a5001209b432e86130c16115c2f785b1170a30640e28e531ae6178c6e78d93064e16542278c150b6e44a26b9c65d183e306c2e48c16864f037c0318d931aea0c9c2ca825b0cf530660048457170a022c03180c3074a182c30985b10bde0f641368c191ae636bc227921122b24a5260cc3a50c16184c2d8865d1b2630646ef4d738116097484485951ca52e1687d8e5293ff037c0698277040a43224fdc9fb052a364a193c68d01be0ccc17480d31b2635d412d9118831f0024045806323ee030c4c885910be6175a004c68d00120a8c0c7843f064e27fc3558e53089210424ffc327087e111c208c65d1c6e42642a54327887e1974221844508821cec2a59201213238920c7c00905461a34193818f038a4a6c94e418f864e002492f8327001247741368063011638140c78dc0864f0024151806f04da1a3432e83270822071494e8103102e0382208c32700120a8c8ee808b0d1a197c32e8411063e42dc19982e9060e2e148788e530a9e152c25a89fe970b1044004868d05460ccc183832704da022c031865d0c1618541d283d91ae6102472982990a9e152c06184cb0aa21a8427787a91702483c5c24411864e0024151808b00c6104470780c30d4a1e6435b907505464774037826d0d1a19742a7854b247a426486f8ac9102e16dc9438e24a1bf12d40318dbd098e488c6814411864e00248ee808b00c60f6486f91fd01861a943cc871d0d461eac35f826d01161a34031865d0a9e12d420883aca1bf0024204c3d90d1a018c32e854f0a9612d42a8920a864f002415191dd0d1a0c9c18f90b70666437c94e82e9060e10248838e530116018c6da829901861a943cc86b7239e3422883c4551bd51ca68da81e688130c9c004868d05460ccc18382e9063e42dc94e826d0116018c32e83d908ae394c2278d730532030c35086a30d4a1ea43d587990d8a1ca438e86b7220e12d42a285510812079c6b14409869a1022883c3ad00260d340a18d109ae7002486f8d72864f0c9c88381c508a63802883c3270012477422b826d0cba441c6db8e011ca6404c8fc8e02a20f00248ee845723fa022c03192a90185294e2298dbc864f115c004826d01161a3403183d9064e07140e18e531a16113c701834d25561cac3cc871d14a50c9e00491dd08ae47f4136808b00c6030c35187ab0e520c9c729844f1c060d3495543278012477422b91fd0116018c06186a30f561b9435f826d064e328e91a8190864f) (q (ReplayFast.packedGroup 6 0x27f466542ef80e2025400480631bfe01d46938037007e084401a834f1a6d09b605c819100121b8413691dd1aea41946a08cc31aea1974049868d0342043c8ff83a521fe018c1778dbf19ce023401d80c30d421ea4344921d00ed0bbe32e80930d1a0684082906523fe00243708063011e19e406186a50f321adc86691ff00c6023c06186a10f521b1434480090dc21974049868d0342043c26082ef252216dc0ef8c188cf3328c68f43279baa36c42db8dde84db0e9405c819104da41941938dbb0cf21302193c19101724834136865d01261a340d08105005e182c8328d41074a185450c80df04ee2642136c3a50c16184c2d880091a8a49a469540b98322115c3be873b08ae0644346865d19ba024c83281a1021e09b405c81c7038236ec6638cf90a9e12f401d90d11a32325c94183e323a509b60c884570e76337404990650d1a350432e81a1021e32c4156810523ee018c2a784b5064e36446808da1011a04f435986b90f521e1434486a704da030a193c45703220c9c22b865d0d1a153c25a81910e76337404990651a8206840878cb1055a04148fb80630b22377412e8d85224a023410586db22f61d7434886bb04da3444711c2ed028509b60c8844104d937760c88ddc9c2f49ec6874d85a4f2340a66ed1f700121a3432e8d2f1a7234ac077825d0a9e131c67a81c724f11cee22b81910efa115c1d2873b20ca36ec0c88d4123ee36141568cdd1baa383e6d0927b1a2136ee346865d0c1618540e381c119f2153c2a5855f0995350634680ed01de44549204cdd869a111c04791f70cba024c34681a1020a419403180c30d421a8c35287a90f561e64344866f0d6e1b5c6758cdd1a0245b409e4cdd8cba024c34681a1021e041483280630416005c01d8cdd198e0974176908299d71974049868d0342043c6d88cdb13fa364250cc54f1c1e152a39dc4570322002469d877d069a111c0c880091a5e03bc346865d0c2e182c695825d0a9e152c39d8d41097e13bc2af8cf5062634f41a182ed07b2286239dc65d0d1a153c25a806307b60eb438c87a90e75102690192131b610bbe413806319b6370401d923284db209c6d28ceb13fa37620c8c0090dc21a3432e8409032234d47298093034200c413685b705d73ffc701426d832209b41508db683231024346865f0cba064417591dd0546204c6ba8097082e106c929924e85d70644004868d0cba0bac17780972026106c69c803103410bbe1758409241a064400486e10d1a0bbc40982a11ca636ec2db8e3e9b7741946df8d03038e1c3e32e80930d1a0684082906500121b84031808f089216dc6c88d0305da04ec35c87850d4e030c07680e51aa2434465442ef80121a3469c8d7500e20254150928685d71024906819100121a34031865d0a9e12d46dd83fb012e105c20d841d006600c41a3835120b634dc6a28d2b22aa00fc1ea844b07661c6438d87210f521eac3ae870f0cde1b6c1ba837323820024370856700c643e4696820b224a460400b825b05de0bac23c91509b77064432e868d0a9e12d42a583a50812483430586151b764194707c4f3099536ee1d290ff0012018c6a28d2b1a7635d42ca834d23b20ecc6938721040e096c3ae86db0485204e32f865d102535d6004922c9ae7340c8db8d5083230644260c0df01a60024370868d0cba45e42278d3d1c6e06842db802f04ee37020c8c19101be036406980090dc21a349109287089e13042db8e24932310fc00486e100c6264404680c30d4a1e6435b8d730b6e368464d8d109ae7018c68f8c9b1b5d264621f80df01a6018c2088d911a06023c17680c3221245f20c8c0df01b2034c20480090dc21a3432e899120ca0684017810f04ee47fc33c82510b22113c66183d901e210fc06f80d300c606442088ce7011a00ec83d467981be034c32e868d034200bc13b810520ca002437086170c160c4c22786791987071c68f8d11194716dc6814679a3fe03c421f80090dc2018c33c8ac7011a030c35287990d6e328c03185951a3e326e176813a8cf30e9430586130b6203c421f80df01a6018c0c88e411b421044688820b011a19e260ccd6f21a2330a33cc2ed0cf2297a563cdcb0b2a36424c8c0090dc235144c891dd158d26460048d45053e0f64078843f0dc234ac2ca8991158f113c84f49918012018c8ec91e91a4e326c12d913892770a6c6c84409854e0024346865f0cba115c2048d3d1027024c85481a10046043c369c6d301c1102622b80090d1a197c32e84091026480469c809321520684927810f0da5204e00488130126350a409c4571b3a01c4346928a8813209c22b83a508123672369c0fd020606e233ec3ad0b9742ec344426d80121a3432e8d351b6e024c13644c180121a3432e8d3904da36f2208c0090d1a197469d8dbf04db446c0d0419180c6023c33e924280131a34136800901de039407881910cba184c3058dd91c9248e45648acf0b6e172471b8ac72026113c20885b08323002407880e501de038c136868d0cba376465e82a70122204c7fc4009801230620c7c063201d0026004818f03221304369843f017e022c6ec877d1b4a09742e546d38da63762260cc190982064421f818f001209b4346865d0c2e182c702877d1b4a24ec941915305da0c4c504493b8012064421f877d031e111c70b8e368983130460c46c1a1ce) (ReplayFast.packedGroup 6 0x9b400482af06660c1c05d80bf216e19c42278812817f02ec0048417001902ee004800d017e080434680bb01260abc03790a906620ccc17d834503f23fe205fc0bb001a002434682af06660c1c8ee90b71026173422b8e5281770034004868d055e0ccc18391dd04da19c46ba90b724350026346865d0176025c17780bb012e064413680b5017a0034004868d0cba34ac69780bf1a5a0aac199827705d200cc377841a817f06440048d2f1a56097432e80bb202634e41fd826d017e02d405e8063031e394c8aa91250cf60f6469e418f84da02d405e800d0d1a0acc22883330bb60ba42f0818e81770034346865d0176024c0d0802f222e02ec34690650322003400486e10822394c19385cd21a2430484345cd84da002437085c70b6e173a208c00d03223fc205dc19104da02d405e800d00121a340318d2b1a5e097405d8095055609dc199820521b502ee12e80091a7609b405a80bd001a1a346ba8d2d05660ccc174818f0176178436d85db0bae1d7422a85910e4234f49218d3885d7115c6ce426d801a0bac413826d0822105e260820088230034175882704da1a341578333060e0ba48ee80970cba42dc20881a10cea204c08284511ae60a6472944118d1a003441385cd04db0bac04b868d0cba064413681a10062106c06f843f08a22e1420b426d85d6064432e90130012184c3058d2b1a7234bc12e826d1ca616c422585950fb24362175c827001a0bac34682af06660bec19891dd082219f485486910e3307d41a246918cfa1a34006833300e642dc8dc467d801a1a3419880091aea34b41468d2f08ae176c83982c90fc9104600682eb0d1a0abc19982fb066201bc031865d0cfa024c85481a1020a19d41a281f901c210fc34880c3011a023c2084691801a1a34157833305d2018c35287990d6e04ec006868d055e0ccc17d8009232119d632e80930d1a0684082802f001a0abc199830705d247740378063216e204c6b980cd087e023485780c30cea33e233ec00d05d61a342e6c2af06660bec0048d3285d7003430b860b05d617348328d41239647cc19a830e8b9b03bc076800d0012469c69142eb801a1a3432e86170c160bac145833106660ba42e6809320ca06848ad830f005e041419a827713f635ca2e6c00d0d1a0a2c19880091a560a3c8c38d2e85d70034346865d05d6024c0d0802f222e19f40c880090dc21a44729832722ea173412e89488d2319f421f800d0322498233ec2eb001a105c155867d011a023c6df467d80121b840c8800d05d6105c15582b3064e394c03180c30d421ea43448ceb0b6e491c6d044178cba024c34681a1020a00bc832800d00c60ccc8ad827705d235cc04680c30d421a943d487990d8a1adc0ef813b19f10bae0c880091a5e34ec69582eb088234f2175c25d001234ec04790d883230034004868d0c2e182c152833106660cd48c7830e801b0024346865d001a34d404981a100620bac004800d03221b8420b8d9923ba36dc2db921b1ca519d603186a50f321adc914813a882f023c004800d232a34d432e80930d1a06840878ce3032235048508dcf13fa1a2c3d58697082e06fc6ad8e0521a232cc210809c882f06440068dcf0012465469a865d01261a340d0810f19c635044fe86890f521acc350828f011e041403180b9818604f421f90ca801b0644004868d00c6197405c8097202600348ee8409098219d405a80bf089e153c92b84171b7612d41a38351083a419425f8d2f1a72351470d83ad1a7a1c647f7867c8ceb1974809809700121a3433a82ef1a7119d632e80970d1a0bbc33a467d87b2178c234467580121a34031865d1a5e43e46a280ef0896030c35287990e3a113c92b834706a234dc1ea90cb07591306228877c801b197405c9013032200243468063001a02d405f844f0a9e495c6dd84b5068e0d4483284bf1a6e34bc69c8d2b1c3600fc12e867d00f100360c891f70cba02e480983fb0012003433a8d391b3e03bc8328e16801b064405c865d012e1a3400682ef834200c47ff400da3ee09b41fd800900c635146978d2b22aa112c077825d089e495c1a88d3707aa422433d800d048509b6004868d08a2495c018905b1a8502e600486e101720bbc8ee8d7520ca330c05c82ef23ba35d432e80930d1a06840878105006200bc0c88d4120ca47fc13680630d2238946888ce71b7e00ec04684c1018610fc7098e36898301bc03186a10d4a1ea43cc86890d6e01dc09e813b079e12d417484c08d2302e417791dd1aea1974049868d0342043c0828031005e06446a0906523fe09b4031808f0d221c3c061469180121b848ee867900de018c35086a50f521e6434486b71ca616dc6de8cdb22fa00ec1748077027a0f3c25a84c1849e037c1e242ef84da02e40c8868d0cba48341779065215213040e381c11a1e33e422991728983064405c826d241a0bbc6a090650982383c33a44c1817248340c8826d05de1304348870f889248da348d10f011e1974049868d034204146a0906500c6030c35086a50f521e6434a86890d6e1a443878cd70136329c03a827d13f11c3e04790988d23018c6828c9b1b2513063878e5285df00243468d451aea34bc69d8d391a56023c22482ef038e447c67a42ef84ba03bc00486e100c6030c35087a90d120bbc67a82ed14a2170483e42ef84ba03bc00482ef021a))))) (q (q (q (ReplayFast.packedGroup 6 0x185c30583b3062602ec90681f8883716dc53b441180ce47c20fcc1cf0c26182c20885eb0b5a19d494c8e52817738fc04f80dd01b6177c05d80c901aa033c004865f0cba185c30583b306261a348f482770872007c0e781f90836319c04286911b2d1a3630b860b07660c4c04f80bb011606ec00681cf082219d43468d011b4a3534032810b088203d406186a30f561afc0c5468d839e036c06e85df01920354004865f0cba1a341768c571a120134042869182f60ef48d8468d8416019c06d80dd0bbe16440dd865f0cba07e45088a09049210d41ff86db00b21d7435480c3017e0fac7f94675839e032406a80090cbe19746358dc11aa23644681804d088203d493584b50a8a0214338c5090ac1104632f8439036a07e42e682ed1b4a104465345cd9a2a325c208c421114507e632e8a1114120ff450240bb8116027c0dd80dd2256367487f920d0176380c6cc8e531c02462c1a681f91a16042c20885b71b6e334c8ec8d7d0086005c33787ab0d46030c07391108823182c6cc80dd1b3a394c70085950c2616c4572426d82de06ca0fcc139242d02ee305809f01ba367430985b10c2e02ec6d08e4122b2076413640bb813e03746ce860b0c2616c4895808b01b6033c30b83b30626073c72980bb04ce476413b82050822106c6cf8d011a9a49546b8834d0216010c073801703f2026a20dc2ed1a3910466d69169141d02ee30586130b6202ec2e68dac8767076404f426d8626106c68840bba51a0eca04fc0bb012a0a8413b8025250e02ec04f826d1a8a34ac69d8d3523d2197c30b86130c1616c469c859508220c4c67a82ed087219d2208c09f0012316c0b18d32813f02ec04a82a104ee009494380bb04ce027c66991d91afa010c6cc806704da4524701808b241a02541508277040a38041a684111a16042c0e180170cde1eac35180c301d63812208cd9904da394c70085950c16184c2d8800918ee02ec1338cd31c0647a432f84391c0a055c21081b711b5027e05d8095054209dc0129287013d064633a8a610b921704532409f838a022c136920d0176185c309860b0b62104418986710cbe47a421c809523b20a8413b808b038a064430586130b6243fc895820504ce027c346869124aa36946b8842101d6010c6cb914702ea3532348c2ed1a2a4a4c64b468da3d2099c33a869124aa1a346d246758cba19d452746918b2a38a465b868d884228e42e48a3c8ceb29741fe8a36813f022c68f8e4922c64814719810b013d064687f912b03211046305826d0c2616c487f912b017602541508277005e00948f491d904ce197c30b8439032204040b180e10616054c0ab816502ba14f40db8dfd082249546d48da51a9a154c46c84211bdd10466f58d571be637dc2ca855311f509b605d8457012a0a8413b8025255e176a04fc34d00861084075809f002e07e6913869883230024640800918ce32146318c4f0536010c21080eb228902ee309860b017606446a181c50386380c6cc8db71ca6342c88f85b70b62498c700419183f234d40e3819119e907e60e281c30322342a05dd0f90012197c32e80bb03f2350c208826d0cea31dc6f1817508a6152c33ed0f50a9d19d630b860b0626003432e86751b42344472080670416042c1768a171422172412484530a9e1b6c25a875d0d76050a33ac6170c160c4c0068453074a19d432e854b0a9e12d425e867d1b5e34042cb806502161eac35a813c8cfb197c17686791a1229dc19d85608ceb19743f88a110cf216dc0858daf2442082c2a784b502861ae43c286e904d109b630580bb001218541368c771bc605ec0ba84cb236509b630581f90c2616c430b80bb062609b4338cda11a2239048ac841b85da283a136c41103f2350c30b860b01760c4c00690f904da106c30586130b6217346d785b71b2e0cec53b45cd85da343c68f867924c509b687f912b083617346d78da504da35322e6d12b04160bb46878cf91a2a347c33c859501ea1b6220dca11082f16dc729441183f2350c30b860b01760c4c006865d1b6e36fc6c88d031b960bb422483b308a6153c25a926b0cba114c2a784bd0a960024635810100d6197c6e0856101d632a40268411086a0fac0424411809a024408081f701610ece309860b1b7a16c45638a0e83f30a9c32f865d05d601c422a92870a96153c04884bd0872158432e88171056201c1fe92490ffd02ee05d81911a860ecc0fc815d0cbe19742a5854f097e15821d9c191017607e40ae80bb032207e41d981631bdd0ece30581910c2643e405d911f0b6200341d98d991c02394c2ca85b715c90ece09c83b30dc64a0a1d9c60b0c2616c4895843f076616dc2cb8ae50f561a8c06180f51a9a16546b043b3887e36bc6b7820b01ea0bbe06186a30f561b94134426d81ea47942cb41f98012184c3058c67190232442db911f0b62498c63f419188ae360a0c7ce0501ea356a05fc00918be03d464240bb801231ac0ae8dbf0176372c2248d9100ce003487c8d51017e063c6e584491b22019c32e86a50f321c7488f854f1b7a12d41a68ac7076502fe6a88dbf1b9611246c88067001a02fc0c7c0c301ea370205fcdcb08923644033800918d61a943cc871d14a60d345638dc1075e0f5c0b28dc481770024635815d1b8234b46db8d5101ea49b2006c00d052e0a546cc400d927636da004c68d001a) (ReplayFast.packedGroup 6 0x105e0ba84168d7f0cec08182a300de185c305815d061a07bc87b8255005646f492741cb813e0afc05f8103054601bc30b860b0d1a072c048815d02ea0c3412a859705a646f4355c1cf01c1165e3058615017e05dc265865d03fe15120e5c65f087205d408182a323ba01bc30b860b082e0a1c1688597003e006c87b8251061a46f40e580e08b2f184c30184170b160afc081806f0cbe185c305861502ba0214186817702d243dc25683f100660e8220bc06f0c2e182c834815d06190ece004833b18e509a604f80bf0012477463581751b6902fe05f8343013e09a453e8a772436105c7204327841e08ca13ec147023d09a604f80bf068609a48ee827d0b2e0c9c037865f0cba185c30583b3010a1aac35484530ac215142a5900d077a036c12a830d02de06cc72985b711610ece32f865d019203341d946aba3ba0d0c2cb806f0cbe19743058615010a1aa42b085450996058c20d8dfc8d53197428484f70a89165e2f78db11b9637042f18a78864f197c32e804d2276014c21d88a911620ff4451427d813e02fc90d4269a3ba486c19340bf817e027c134800904fa31da05fc0bf0012320404f826904f902fe134809f23ba43e405f827d8bd6040415191dd00de197c32e860b0c2a0b4c168834104fa0a1c0268085062a058c0bd82550ac21514136c3bd099502fe0e291dd23fa00246488c6b089216dc41285970f561a8c05f80c284d3383471f809f0546115c15f91dd21f21a34080826d059e449c36d86a91ada0a5c15f86bf02020a8c2ef859100de03d407386c10d561b84026834d0412021413483cf0dda1c8c1d746e19b1209fc65e46db857e115c03280690f76343c0ec924e8d531afc354426d813e0afc35f91dd21f20a8c22b85db0d1a0d0416491270fc61aa413686d98d82359c0758c9e8d8303d40738cbc84db040432f826c8d7f111c93a46a99ada0a5c0e290ac8d1b002464642bf88aa480213ec06f062a41a204fc09f1a8509be04a8fe6813f027c706426d84da450a0c8c06b00a2021204fc191013e09bc2f786a904fa0afc34690ef14f11a3604581c5013e0644346826e857f0afc6e6427d84fa37f2354c1c501160cfc346c27d057e05d40048c6700ce44122e6c00918d64624642455f88a616c215fc00902ea31ba13ec009211d09be04f86170c160d0c137827d1b42076418985cd1a2109f613780db019e027c1a181910c2e182c0ec8313057e09cc15a827d0abe35342e68cf88abf185c3058313241247dc0e2808b0abe03cc53b83ff0d1a1aa468080652202170c53e46a994ee019c880907f0b86096451182ed19f91a366d78d8f00ce096483f455f8c2e182c1898d9323ea280a15fc6170c160c4c1a191f7057e157c6a68d511ade4a3c67c455fa412071404580f314ee0ffc33c806501861a9c3c287070abe16dc6c885cd85da280a2afc1c51b5e0bb4192426f813e06441378e41068629dc53e84178b8617bc53c426f813e0d0c0c891f7038a022c32f865d04de105c2af85cd1a9a35bc1d9806723f6025406f82731ace09f407b85e31a92096483e45cda3ee0714045865d01e617346d791750d52152c34686cb0f0a1a9c06180652256447c68046a99b5e184c30584530bde36942d886a88b9b03cc0e2808b0cba019c2e6844901861a843d486c5219e019c04a80df04e609f4886907f04b236222e6c06701e60714045865d0b9a152c2a784b50d1a1b2436587990f0a1adc35380c3088e49f40858e228d1b15440f345cd80ce025406f917904e609f483c82591b1d157e8fb81c50116197c32e81b5056a037c2a5854f0aa212d42af8d4d1ade47ec64f806701d2030c93586a519f21e6488f871d224235822afc1c5011603cc3e1865d0abd105e8fb81c50116002432f865d18de364c6a986c11bbe105c02680f90766019c0048c6f00d6114c6ec8dd303f20d342ca86a50f321c7404283cf075d105e03381c50116197465680e701861a943cc871d056a037c2a784b524d6341488f9122856b025485f827284df027c1a1819123ee071404586130c160ad415f832700d6173404880f901c2114c2f7912b0b621afc34686910d461eac372826f0416165c6d7426f882e09ba35fcdcb1b821aa62f18b548b9b027c1a1865f036a1732346c6e31c5117361428876864f0024648841b18d50afe1938a7683230afc04f8191055a173215fc09f03220254156827304ee084414482bf01f600947fc42bf813e064415682bf0b9b037465842bf812a0ab4139827704220a2401291f7038a022c00482bf08ae038407c8c6f0012319c8b0915d21ad06460c880dd01b6176c04f85f2832300240c88c810b9a05d46f7467582ea0cfa2afc1e5118a22f436583ff0e81064604f81910abe17340ba8d968abf027c0c891f7038a022c32e80670b9a115c2a5855f0cea082c346826902ea1bac3ae86a91be61a46220916a8d1b05d46e6467588ae19742a784b523ee07140458db11b82371407b8441018649c43528dbd0f320d341eb91ec8b9b197c32e84570767152c2a782ef89e615820fcc441018603dc07a8d52832347dc0e2808b0012319c6428c6b18de019c07b844104160bba04fcd43013e383205dcc7702ea378a04fce3f013e07e432f81cf23d206d413386170c160ecc18980bb0c2610e42f585ad1ca606442e682ed1b4a4a4c92a41f9813e)) (q (ReplayFast.packedGroup 6 0x1d215fc55307c64892134c0ef13f908ee27a863d0ca507e688586e4834707140d091b503bd06860e2806705da473a0cec0710799063e2a5854d090e1482061c75d0e11027e04f800d01730a94838409f801a42dc30b860b013e0c3c05c8165029e46ca05cc19f013f003415283352185003605c8def001a02e46f1400d813e419405c80c30392062430b860b061a067400691dd0cba024c0d08023005e093c158823a801b027c0c486170c16419405c830d033a003419f80c30392434432f82eb0872165a061c0b91bc6027c00680b9033e030c0c486170c164194186819d067e09a4871867500d64194309860b005e043c12782530302032c15884170109030e04f867500d602e4832865f031e032404281a3208e030c0c041a38cbe10e20c7c09f0cea01ac05c90650126197c32e90a90342043c0dc818101f20214061c3ef086902e6006809f001202e40ba8c8118ee023c0e490a903464344832800918de315c8b78c4f18a60a4403281c70082026c34b87ab0d461a4464240b98012063c05c8c7702f6382404f8189232a356c0068dcf1c0606fc03291dd081207e205cc00d013e002405c8c811baa358c0b780f302f641946888ce7020e01946b185cf03be1b243cc86b707fe04f205cc00d031e47742048343013e02e40b7817b03aa027c006834323ba102405c82bf038e0194049865f0cba42a40d081b9020a03e41d983ff018604f21ffc4b523650ece037843f01c20ac438740c38d721e1435380c2857f023c00691dd08120d0c04f906507660ffc223922b057e343a1d9d1dd00d220e468782bf0cf102e6832800918de458462b8c5f038e0ecc629810703aa00248328c5700ca023c32e81df0d921b2c3cc87850d6e1a9c05c43b3a08e0a144d1418f801a027c83281890012063c8ca8c771c06373c0bd8e091ab6366414781bf076607e670280f3011e1a442a990b30d41063e04f906507660034004818f190236846ea85cf1ac634440b782ed01e6339c05d817b0d6638ec3d486c503ce154c71b418f813e003483286170c160c4c1a1818f02f6180c20d40c3811e07e40618dd901e6359a1ffd06519f234140e080f32159063e9048189033a0ffc04791f720ca0ecc0048c6f22c2315c62f81c7215902ee083813a801b0034037809f20ca024c32e86170c1602ec0e481a1005e43dc186833b237d02ee006806f013e419430b860b01760c340c740bb813e003403780bb031f02fc87b40bb801a0a8c3468101062a0b4c2f5868d013e00340bd865f0ac21854832865d0c160afc2658544802300c41d0400d813e024c32e80110392068401791c1013e004483286170c160c4c004800d0176197404981c903420414854810321a206240ce9065031e07d417585c70766197c21c85cd1b7e39046888e37197202340e3813b088a03ac87e45c78cba024c0d080231ff5165e2e3920885d7165c684419f801231ca0c7c33b02ea4824004865f18ce320462b82ed07fa10e450d4011813e0044701800918ee024c32f865d031e47a41508277005e067c0dc816f1bc5063e0478d5b031246540df906507660034702818f0882030c35087a90d8a378c0df800918ee05ec70482d58aa60782134c2eb241108ee6da85b71bf9004604f90650c2e182c189868d0cea0044906810100d606240ce80930cbe197404283cf05aa47a41508277005e067c0dc823b02de0b4c2f082691bdd0b5604f90650c2e182c189868d002248340c4819d0d520d0435285eb05a919d602786be85ab040483282d5050e411c33a46a58d1a04042f580930cba0b4c35280db21e51afe049865f0cba41aa2e6d2090cf20ff42e68a1a8d531a340c4819d02de419433ace3f0cf2071c6e485b719e641dc08386748d4b197c16982d501b609fc0dc90a88ceb0ecc04786790e1e030c35287990d6e04ec2e6c2ed1b2216dc6d74011854e027c83286170c160c4c3468189033a024c32f865d002247a413b8439005e067c0dc823b02de48246f782eb87fa34242cb8a1a84d3023c1344011854e027c83286170c160c4c346810100d600441758341059e0a1c823804d03021aa404245c787fa286a2cbc2ed1b2d0bae34686030c1605ec175841b8ca60c72175c68d020201ac049865f083601340428597016610d41f582ea8b2f0a9c16491850bad16261148fe48837197c346816f0372072e0ea90a88023027c83286170c160c4c3468101054e0034008808d031206740288ff3079e072c1a082d3235a17846f782698db248241d983ff07fa34240e380c304d21a8400287a9228a1cd42348cbc83971a34305817b039640ac18e43b380ca019c680426981861a8435287a90f321cd435b846902760bb46d241cb80a23fcc15386030c26466406e8d9d0bb60fac1648589046100468328dbf1b2235442e38d031b82023c03382ed088203d406186a50f321adc36b813b00ce0414008905b0492037490340bf805e438a04fcd4304d2072c05f809f0766165c0ba921b083637f22cbc0bf0766072c33a441787da16aa1d9c1cb013e477490d800918de320464885ef0b99072e05f809f039609a41d981751bfa105c20dc41b1bdd105e04f806f017e072c8ee83b30c2e182c20b86bf050e01340ae810302ea0c341518255010a02440f7924f0776165a35fc10305460b4435f82ce8767040c15183b32499) (q (ReplayFast.packedGroup 6 0x29ac5348a6f08e6133c24c8fcf083e1552682cd050e7e3f643324ceb9a2a227a575c52f0cc5164e6758a7d15d6048431f863d0c4e1804305889f140629b409882d914d6198c239852f14e23414267873f1fb21d2c33b86650b2612e2675c63f063633ac18d81210c7a229c45b8d271156343c68fcd1f1149349e18d8d189a470c6c68fc5050cb53466285865a9a2b142c688c52f2351343e3a184cf1a0a0c7c8c683410ebe342e0ee85569a1315942bf4d0588e6133c24d4d038b321b443b4474388e61d0a680c4cf22be155c67ec7090f7133ae0fa834101720d123a1c4cf22be126c3a187b495d718ec4578a75063633ac31d863d15762bac090862703ea04c41a08aab063e11cc24d873f1fb219a2675c63b099a33ac56988af14ea33e60fa852f0ac133d631f88af136629d4679c1f506360d041a282a5058e0ccc0e981d7036206040be80a70a1a0212675cceb15d2137426b8aab157640dc4574ceb899a18f455d84cf155633ac09888ae99d7183c2568533115d339e295866299c714ac2554cdd8c7e195266dc10f0331335e2e1866699a7182c3314ccb8c32406a663c4810e09330e24084aa8daf15f4387877e87471b5c2154399873200841d14cbd80b210c465cc351073532de2928481095932ce8c6876b0afa17e424c4cb188e6463424c4cad890212c2654c6450619329e1c58ca388fe12ba64fc38b0965326e08181cf1ff90d4e30c858b2036017c1a9839a992f11fc2564c9187221632396c645029e0c3236bc6d70e5932361c5901a991315cc01a4c858f4a1932640c3750d721cda63fc79d0c9931ee311866298ef04d42584c738ae615c401a4c6f89ba12641b1843c98d70b0c9564c67826212b2631c2c90685317e16485f298b70b242f74271842209c262bc08f011a3062629c79f0efd313e3ab879f0c9930662b385bc8a3311d428c4b5585564472572c09101f60382563c01d045d2986293852094bb0d3c1f483c48f2f077c3cb809a94a701640584a51a1d649441a88ff4949f016c1194a39a2ae1c6a511c3af1437172c03c4a1980820194073809b017627f68748694864b0a4419249fb8c4608ca4fcc52f037126462e5807692770134058483981361e5c0f0478f869e131c3c8469d852a082c34e45a381d601143c7459d8b3a168c30f45798af2187a413c531104b18943314813812206da3f8c25b080d0d6e299866286b30d6c1ac861e83430bb40d0909b04811f8e1aa839a8fb30a940818339059d1eee23a85128f63081c6ff909504811eb621284688f570a9c16747a9853244ca3d0c1db0f291e66274847f0e091e5e8ab86c68f2b0acc7fc479188a60f123c7c42501391e1629884ac8f0300e403a477b842a08ca00bd007002d1de6019839c8eef18843314773827a43a4356476f8e1648fa3b6c497024d063609e90bd03191d9e1749170846b085411a47658cda01e23aec5651fc91d6e1c3902520351d460de874f8d361afc0ef474d869e0e7a3a3c04304121a7604d869d04d506b60d6866286ab0d541a9861e8e83425c35b473d8e12155239dc53303690c4623a836909310c2618486110621091e123912d075d0afe03182be8cf701a433d473581e249ca399c08923a50cbe038832e817706fc05d4731837e48c2397c08924951c9e02d822e8e4b0f8c80547218cba400203cc06300f101d6031807480f7018c03d407780c601da03ec06300f9062e045818a8483019c120426b811a09aa0c6c08b03190ebe03483ae8137022404d4405811e10121d6c06907590ec603483b0848b019c122424980ce0922121c0670485091e0338246828701940a1413d80ca04f209fc065027d050603281408277019409d4403811e100a04ec0890139028604480a08477188411d471d8f421e5238bc7a10eed1c463d0874c8e071e84381470f8f421db2386c7ad0e5d19ce3cc86728d631e64358470b8f524852335c7a90cd51bf638686fc8e131d9c3b247078ece1d6a377c7670e9d1bb63b387468dd71d9c39946e98ece1c9a372c78f0f011b8e3c787788dc31e3c39846db8f1e1c9236cc78f0edd19de3d88676841b1ec410646d78f621dea368c7b10ee51b2e38587508d8b1c2c39e46c18e161c5a35fc7850d9519be3d5866e8d731eac38845ff8f2e17fa33bc7910bfd0836368820c802f19dc00b46738ce6005a337c66f002d19ae335801685d703b403182ea880f019c20346b782161ace03290d48d5301bc87b46a78c7a414a352c0952045196631086588827025c20940b3812202ca2c5c6230b15093e037824e882b025c20a4419812e106212bc06f04ad094e037825284a301bc128425580de095213bc09504ed09c604a827084e702541394275812a09d2256c6250959148632e8520878f01c41e3415380da054a058c091016102be04880ae8b1f188c2c7458d8c461632259c625096512be31284ae8957189425544b18c4a12c2042c06b0109195631086548caf188432b419b8126066a0ccc09303310f2603883c8879701c41e543c580e20f1204fc3fb013d1a8e04a91c08d4318ec815469786ae400a348c0511fe519e60048c908ceb00246444653801232122e7c009190117360048c7e8b8f002463d4597801231ba27ac00918d5106e0048c66882f002462f44098012315a1ffc00918a50f360048c5a8767002463b42eba3ae) (ReplayFast.packedGroup 6 0x400e2b7858a9e7f186430684ca9d0f3a1c73f46e98dd21e9274dd0c704853a4627084db10a204c43e64465831a1194741c0711f7111961ed84651d0605cc0c68fc49d0706347724e798a62325a734cf7f07aa3e12421cf8107aa3df2232cf8d031b01c40c684651f091ef625a850e88cb1ef423283cf1e960634421850f0c4a400c06c80d52016151a421c3e300e23eea232c7bd031a11742328843096a0f8c038806f00da00640128f4f1dfa3eec76e8179020e3c7c39886b5200e455c3478dff04d23cfc7b6822f04fe1cbc7614e618c82392272ec6290cc9210e3de83e3031a01c40b98fba8f7b063422e8f4b00e201ac3de84cd09c2136c2a984d51086215c4288e6b0a6205ac64b47bda00611740c6806b00e21ef422c846501b2035474f817302f239747358e61096a1532730c06b00e201b473181bf020e01bc73c80d701aa34cc14d828f1d223a0c19a83308f7b01ac0388c7d011e022c3de8e9b1cce147c8064403815a10f20c6c3d908b2117406c80d500d63a3c81184b50a960f6403583d71d5605cc7308e65031a05e4737418d837e1444083818d027a39a435a851f0802100c752502381b203542a6500f8ec2193a201c34d080535860e18d60a01b03540118fe90335402e2928662a007036406a865d0a953ffe0358e8e944701ac7304015802a001c5114e6580da01ac7324e6f80d639ba7fdc41d07413fe601f807706ea1ae43454ff188e641123fac2c906891f5e3fa823d0fad28e651c809c9fdf0b647f84f4b9e963fbc8154e8584b2096c7424fe781b20354038806d0a9a3f9c2a54ff5863e0c4a7f8c5651a1218e48494fef81b2035431e854c9fcf121c2654f4b81aa036427c854c8e7b19a439e87b89d0f09647434f338a52198a727c25d04b63cca724c07100de39062b785ae9c7f007c127432583820c9271dc64506b119ee33d82429c6f14a40dc48f191e2135c47c476588ce1d9439c472b8e261caa719d005078d38a622a83c69c4b0abc9424e2386a2104a28ec51d20b1386e10d824e8287070c08581429c2f0d7c30f4249852a09220c6c1c302160632709c0f90109383e0da89f9021e4162704c79d0ed615f2702c62b0c91380e23f8e018c8a187a382c4830739140628087049bfb17ec1734df386da37be2b3857c9bd70dac2be4de3839a34da3acc7590bf217dc6efc5b9211a19923acc7590a2537761b68cb29bb306d40d98055016537562b7901a9ba71bac3b84cb98b16406c02f8cb890bf170c36bc5670dae16e242ec5c10ad216e23fcc0ad05091fde1be838f0069004600e80108fbf13fc65b47dd856e179a3edc0d10056093c3f287c10f4e1f6c3fc87df1b9a217a3edc7e50f821e9c3fb87db01a603443ee85d90b823e423fbc7e50f821e9c06980d1012e02543fb8f5b1f12176442e85b71f211fde06887e50f821e9c06985d901a200ac1278dcd0fee3e426e7c70f0f151fde2e087f69b9b08f47a44dcb82420b9a40bcd99102d372622f85e49b8b18ec32a4dc18a5a36826dfc1ff068917fe2ff8dbd8dda12626ddc3fd1f9d36de29a84389b6b024400d8095005608cc1434db18122025414247f389f612aa3e0c091012a0b2414247a7863620c43f987e50f82365c1118db102420b6417386fd0f4e36b26d8c091012a024c0d8833b050936be04880930a6604c40db4dad8c5e192a6d4c64104d9369629584e7192d368604b80910871367e2b3857e89d713ac6cec63d2055366604b80930a4a12042904d97812202541434d9380363646015822e9b1f27ec1434d89850a034406282d29b0b0a1c6c1c01b005608ca342c6850c9519fe33f87b48d0b1a143d34d7d8d220d126bac03900ee4744397481b83ea0d023ffc091012614bc0fb81b482ab00a406781530f8235d43ff815902aa35f441841558f8200a406787ff02aa04840a99037101a1fcc04880930c5e06d4294852f102e206c23a84dd209d1ffe3e08091012606c40fa87fe9afb18f432b4d758122024c0ad8161036135ce31e84f90cad35c6154821704a135be1518d6692c30164059495d92e225841b5895c9adb087410f861e9acf083c1284d6382060cec1674d61821634ca6adc1d30331355e08181cd01c1354e08186aa879711541e54d519d7e010476c4d4d88ea14526a4c58516e33f8c325475d96ee2dc43ae8b6e9a8b159c2c14d438bce350634087a2932326441d64d3d8d961a4a50dc44307b2286c1d84d3ba3a2026a69cc4411a651db6024876c9a6f025415580e09a6b0abc1274d3380ca4a7a0c5c1c3031642f409e4d2f80be00d2696c5750573190c30f41f9851a0ae40fc91ba9a57074408a81529a2b06fc87e81409a1f0a8c16847598e0e1ee43ac86e50b8616e42fa866499eb03f40594cf38a6a02b40dc45938b2618fc6878d1519ea22dc67989ba9a3f0a941994d159a1e164c31f8d1519e6349c4554d15935e21d4680c50b19f133d6687831b0b2618fc67a887503ea0d041a282a5066603240e981d7036606c40be8535009a02ca67acd0f063618ec2c98cf50c7e18f467988a71a2a0d1419f81dd063e340468f4d1591160b2416088b310ca09542e2823d1e96115c2ee4cd38c02334a687c59314fa343c6758a709a1f227c31e8a6d0c7633d431386010c16345433287b30f7246343aa87091a1e198a68ac5c914ed343e29985350a52)))) (q (q (ReplayFast.packedGroup 6 0x1ef41d482bb079e414a044c07508ca06b41f284330f7a0ea400c82bb02f2041c81184b5011206fc07a818d024f1ca409e4089879e39a40358e5503c2198a00cc179020e0f3c037806b00c2009c00c842f011201047518e7b1cda111c1a681bf01ce0e9c20e839b092613fc282812709521ab4874866b047e02ea1d3c0410112041c0df80e7074e2142217c3cf00d639640f082bb20a50ea600c83cf0f7a009c1d480d907ca0e6c25292570f990ea63de802701b2495c21787cc874f1a648ab8b59075204f406083a704d11f361e790530f791f2e0dc819a8e1708bc2c642bb81ae035415d800c87531ad41d491e28953041c699870b096a1ab425443a9875204f23dec43320e11e5e020869581ce1e5a254c695024d10ce03a8433079e0f541ec84a90012198a34ac4930a1d10ce03a81ad07ca10cc1ec81791e4a01d41ec83e508ca041c1e787cb094a078434a87311e961ef234ac02700320e6c20e803b0d2a1ad23e5c07507b21abe1ea8fac8867156c2194695a2ae214476344a99cd23852219c3d90012391433143e5895201d20d6c1ad1ffd09a60208089020e06fc42880e70d321a545ac86730e1608fc09d41e1804e00642198e56835b01d41ec8f8c80eb01c403a8f8483471294331407580ea3e040d6407582f201d2063cfa507be3ee203ac07500e23c7a03ac07100da031c03a81bf1df901d60d6846501da00ec1e7807100de01b40d18f4d1df63dac083826904ba1a2403a90e90aa21cc483986af1f6d068e0d6846501da01c4037818d03c21b2433681a304d23d3a0d1c0711ed9031e1f28e83031a06b41ef81a308ca03b401d8121079e035c0638071004e00643e68107037e1f2c19a81e10d920b3c3588cf3024e124c1cd8fa4831b15440c647cb835a399c23287cd020e1f2a3e6c07100da3bf23e5c071236e0bb47cb41a3835a11940768121079e01c4037806d00d605f40bf8e630f963d3477d8f0b0f9a0cd40d18f948f9b01b40388efb00761abc038806f1e9a03b406b80c71bfe3cf4167827f1d821d4404d47cb899a06b41ef87cb09fe13cc28587c70f921f34239862d1f061922733c07100de3d3a731c02301aa0662357c1bf020e03b401d86890d161a3c87486af0d7e1cc409381e1096a124c2a88f4b0a1d395e252839a990b12e43778c848f9706343e543e588ca0484036806b02f906b6038806b08ca3a241f281ad1cd6395c74e855100d601c40368e63037e041c09e8b590d9203d40f04e5780d601c40368e6308ca3a241f281ad1cd606fc083813d16b21b2474e80f5031a078242dc08d041619ba428c0e7013906b6038806b035a05e474f47738c8a0c4a0d6c06b00e20f3c06a80c7004e00640d6849309b6125c26f8e930736214472b87730a5a080c18d885a9caf01ac03684cd209121461e781ad0926009c00c807100d6125c749839b0a6a1dce038806b18fa3a2a0d6c06b00e2048442887731cae31f42e680c7003206b4058866300e201ac2198e9d07ba3a4a0d6c06b00e201b43b98e57099a04840bf806b00e231f42e681ac8ee701ac038806d1cc6041c83c8e6703861dcc83b507981aa008c82c4851899a32dc42385391e962134270885087cb01ac0388e9d07ca1c9474f50778082049a746c027003214ac74643e587ca13fc1f2806b00e231f42e68fe1079e009c00c839b20e141d630c84b08dd314c41c88ccb09610f9603580711d3a01c403590731d3e12d42328121079e036406a8f4b031a151c287885b0902149431684b106c6192437483e4a0e7135426c8f4b10b541c6038806b1d423a641e88ea888d735042f2407588d601d2835c7a30c9d1a0e341864ea0d3067c33150539cd2198a7c5c62d0c993e0e34184989f0301c48064e8b8b9a198a511cd41233d12a6035884309520f5c754484387b641a2254c06b1d5511961e78a2308ca210c7458f8107b20f541ed8f8309523eaa7c1ce8b1f02288c232884307b60f648298f8a9f03288c23288431d160f3c0388f8307c20f8c7d0906b1f013e0e03883cf1f063edc1ef906b1f451ec612d87b09d17210c2328a23079e01c40358e8b20e23a7c74e83dd20d63a4a838ce8b00d60f3c8388ea707a241ac74b50719d1601ac1e783d707a63a54835c4a920a705ac2b044a9804e00642548e8d8a5a0e6a745c07100d63a2474683d71d1539860358e610b2d413e0df81e69cd3009c00c86250c460e7a421ca2308ca210c035855b02e6067c63886629cc30364037806b004e495c42cc09f0b9d210e511885907be0d8c038884290b300242328a23079e009c00c855b02e613fc7bf8c7b073d11962328f4b10b6413c82984cd1cc221641d5862b10a619243ce918d1cd20f5426684ed20d539a68298e69144541ae24f884c9cc3414c5118e611cd301ac0b98e8e9cc33d2c1e78071004e00640b98e69094e143c730839e908705cc4215053a0a611947a5885b00d6213426f8eab08ca3d2c42d884d09be413c834c3d91f89413e2328a2320a63d2c42d807100d6213426f904f00e205cc7c2505388ca288c09887caa09f3a7c806cfb907c63eea511c0711dba288c1ec8ee489e318f4278902a9d23192472fc6770f3511960358551031a11947488e5e80171c7c89890072266002c09e4e918aa23d2c748900ca08b1be48528262a01b11940358e8f08ca063403581731d4d) (ReplayFast.packedGroup 6 0x179277dc01f00660e6a627c14f09a90ae6311856f057130061fe8c4e97c314d40548efa96f32f842708b78885f18d42174a5794ae136c5174bd38b863f6a5bec2d90c5e0bc25bdcb2509c22bea5b6ca3f09be28aa5b5ce1302f913565b68b7d16d613525b6cb6d16f62f4a5b6cbcd17be13645b64b7b89a6137c5bd4bd3971a134460044d597a613545bb4a5f8c5218bc3158a5ea2eb15a42e085ba88d7117c2355173839a06ca150c2a101fa0b42409c093102545c60f981b901f205fa50ec62f0c5a28728b7c0df019a0b428b6c361006945ae2e18e5c8eb30ff43ac51698636196a5c1c46108ba2e0a5ccc46108ba2e628b1c46b2085457e29981310a0612ca890c13122413f760c48fdca2bb350c8cf515b8b8a17928acc5af0b5a11541e251558722406a8a9c1dd036545462868658a2930d4420c4a638c5218bc53151478452248a8a2c6430aee187a496c229125939a62998e68a27318643079138a28714c40548393087944fe22e8554a273092c2d8512f9fc61922896c6410c3d44ae28184ac8baf190c2eb51298a4a120402f805b0961449e875841908a2316c1af5125a03a410a891cb711bdd36f61b68df30ee336f43b8426980ce09a286fd0df0c9144860fa81b8a23f43fc332511b80be0e7a88cc5c90c621992748c2d91d21445e1b78cb2a22b180430285aaa22708a44975111803e1aa2846c63b2119443e368879aa21b15943158fe4a2170b6431c86769913163c2c58395191144268ef85f2a0ef47bc2f946ef8e121bbc376863308e641da883c643061d4416283902a9c2f18ac325435d86ba385a385c4d309ba2ff21afc03300420d7c1a8870aa203015c05850ff8b7e17aa84dd09b082943f61148d08a1f70c5419f50f98b7e17b287bc22910cd301661084cf180943d61b79016a1e719042d550f186ae113420a50ef89a623ba873c47503c1438e15985eea1bf1e743aa8fcea1b719042d850d980624942392c72514cd31de298839318ed20f600c883c906b006441a50d7805e00c413b80df24a143560fd8d04a15f036c06e90aea1a311d40568c6f89ba31bc327479f83ea0d0a3bfc77f0f3e192a867c2d905cd43361c38e24a19714d43bb50c983d6038285fc35f24a131be29a879d231a31ba0f0c5690c56078285ec6ed0ee142ce928909b86be426a10fc21f0422162a857c27700664942629c62b18a62172627c62909ba313c3dd50ada1063cf679e87b4a153122c01a50a189ba137c5c44b8b89ba137c5c5509f870e375284dc351203542662fe849aa1270d8c2c6508f8f3a192a83ec56f20f91e263c485e4a11b0c6c32a508988c61792841c6310b8a1992840c5671cbd41fe12c8598a0f741ec5f5507d8c7616aa83dc5c517c92e562e185c9172941e62e185c917cd2dae26b84e116d541de24c84b907a21552839c48b0c3d41c6659879ca0a71434815504d81ee1dba824c5670b11403618e817c9fff00841194f9588a217ba06bd04d093d009601280d704ed3e0e16382889f0317045f447af8f5e19327b5c36d2031210e4218b989e9f0e1c2c64f4d872a3d2e116858c9e7b1e7c8cf4f0b8392038277dc395087934560328d1491af136c26e88d69d8f136c26e8b909d8318a47f24ea585420b4a751c18107de05f2746c2ad0bd92df626d84dd099e2df2745c1c90405383e18e8df48ecb03c43b24d058a5e383a41cc0e710710afe07882be943718cc682429b81e2286a0d0c29b034137fe0818dfe8d4b02443524e838086027242dc06710b51d662e187589c0718947014d57854a355a0c5c10b031539fe020809a9cc30a5c8dd473380721cca3f9c52b0fe5382610c8e0890a301044284e258a6a100a0ebc1d71c49343e0808d0e8177019405d472f81ca1cba3b3c02501ae09dc01180d520b643e4036806b08120f3408580710b9a009c32e80d924a2173c2238e6100de106c147854f096a070c006915b22c21d9c199451d83aa1472709c04d1c2539ee18d8d729cdf43ac20a848106a212c2736c0df082900562ca80149cd7114c25e8a5c9cd304c42584e67863e459a732c4610aa9398e107824e9cbf08a42bf4e5989d212aa72bc2a304a939563b586de932300bc00e823280074a5c001800f1321382617b82529bff0cec1014d03841e094a629cc530c992e5e2f48d410c9d2e4e30e830e8cf7425c03b4015802a19ea4adc4571277076c2a5424984160922429c05b026d21367c48f910b6e3d6a3dcc6370c5a18cc622470f8c8a190c1e447078eae1c1c38787b90afe17d433440c787b2031a423c843172e17045cd48438b8a170c5c947cd8c8615bc2d547bd82020b4a392c7bd1d521c9475547bd908640323cac36f06da256a28ec11d0a391a9603580f90f291a1e07c893a8ccf21ec440836f10f9175e30f83550bab15dc01a40618c520182254c2170d49129617e8b5488cb218c11488808867175406f85d6885f171433387b50e061c5c17885fb0b310f962b28d090b8a340a1d4c2a304a10e9e02c80ae857718ac2b28e090c9508fe11f884d09ae211a11fc4dd09a6214a0f0ce5f0c9501d629a81b8803300647328075003201b41ec8f00835b14c4258418d834a02c2044c3350be50186343866480330f9423281ad00ea05e421987bd07520064044806f00d601847378e7f1d4a10841d34089879e1ef40448e8d035a)) (q (ReplayFast.packedGroup 6 0x46fa800c12904f91ee63dc9000a0e70a1c14482c304ed3e5690a84d309be2bf2740c08502fd165e84385969cef0ecc4d14e01872210f265ec64120e50ffe04b83fe8ceb003433a909d24352f6606280d1059d1c962878724970b143c7c74ac7890e380242dc663238e06d227ac0df09e91d9e18f8fda8e4f036c85146f39d021eaa27ac0cd059d0ece0448623076614bc0fd8aeb036a06e427a87d118c50ece0448623076614cc331865d0de60b248608285001a42bc7ca854a8de714cc0fa84f58c46198c30984090de616321d9c0890c460ecc27a86630e4e0b24860879e8e4f07d4379c1b5037202fc39344f583ea13d2378c61b0426474a27acc5f09e9173e0e9905889eb14d41d984f5025e08bc01985730736406a27ac529076602240d8841703aa416220bc02f158d104602f901a8767022431183b30cc6184c2c681f508131d9c0da81b9012602fc08787d100ba00341ffc35100690ece0fa83b2879b10642b883510b190ece04485eb200614d4294858b0b1e17cc2b89015058a0e6c2ef80dd00ba485a1afc96f047a2f6215ec107027906f61648288835f03b40ef40899cee188c0d785330cc6384c0cf80890c4614cc331865d001a449c056835f0e4106be73b81af037a14d42c78059245507961558276837b400c70980910bc2188c33186130ece067c2c68cbd001a0cd419b8597082e45841d981b3079a05640de83ff0aa2079436686f3210e028c14182bd0f4235c45c243ff8c1618540b9867509aa418c26543b3997a003484e9015015a421a0d7ce771c26188c0d7852f15d60ecc309901a835f015c73b8e13035e0ecc29a839b0066317c11743b3997a188c331819f011200320d7d1e71cee384c3118dd507fe06bc0d38663033e13d432e860b0c2a0f3418a817323d2340c33a84090836135420891df03b60eca1ffcdd51cee384c1ff853518be49221ffd1e700ae178431186630cba171c0cf84f507fe01248d2822f015a0b248938597001a173c14691d5066e0d2c20d81b322c2427415e810510b61bc28d2c0bf2349492e92b800ca493015c91c80b296db18543314a2796da1384513520181924802923c14f209632a4922c2af04a149060d281a7030d48fe15985dea4670c4c18e51b78c463cca73bd1b700ae48cc73b822f0ae6406a91cc0fd247148ce91991b79cee163a517c529145d3cce32e8f32945f123c0cb91910a41289e5138a2b09ba28ba795c64313ca187a738c061165e2d1c58691b716a5393e0df8d3284b309647388e4f1e5548f618781190c3d48ee06580c9066148e674085ee9cef384c73b80590be603f40598431059e0a8c42c853518f548de322907293df274c26e89d093cb0b6c91b49d593aa27bc26d89e49d03032c06685de84b30964740523785ba00d291ac2b104a139de73b923384fe17ca918c45d0ab148ae1cd85710b1539de02c80ad2455096612f82591ced48b60ca81eb036548ae311858b0c2615c41ad839aa4530c747c74f659d1e3d9412e8f488327064c09481eb03612e86322848b05ba187a5a8c5331fa200d409684ac968b2d145a84b8f837206dc0f5905896f32e845c78b78a44f052c0bf504b8c8a412a617c0ad1b6d295e0a783089483295c5204bf389ba281a585cb7b16162cb426d8b5096f72dec26f84dd16012e865d08bf309b630ba5c7c4df09ba2e3a7a1c4df15053a067a18e4f1d01000e0348002835306a43314ab588e62ad2912c52f0eed488e08881130c3d48860bc81b8a43b073c2a650c983e6432290dc1b502da06da90cc5350875485e82c81b0a3eb18fc8fa51b7a36e2c7a5a2cb1d168a2cb48db8b0aa00318ac6034f3d88c62e0c5b24a519e7a3972205cff714a2102c800521595f6136459052138c8216b26f5c5671bd516f613383fb0b7948461a783c8a41f159c2dc44bb8c6612ea5fcc47508e62fe2906c62f2245482e23a8473166148262e18d4320852f3e1b78bce8f131dac3c44d459a8a470a903c50907f1481631d9104a407141c2b05201819a153a5e7c36d16d11b0e26b8bce82130a7c08486c29feb409c1a2474b8c82187c2eac5750ba919a61c2843489771d2c7ec847b097619a409c8ff4a3ff3cf48b551fda31a447a3d7c6290f5d41ae835857ea3f70d8c8af471d85b218d438e41f981ee07e2835c6d920d53a463178e909fc719247f18d9e9a8b42f46a240a9815201d2490c229124147e626790f4a3ef0c6c40d51f5863219528f9c1310a0a12b28f8c5670b7544d62e491349cab39541324dcf9b9e17a28f7c5690c7217048f6c23d0b3147a60ac815f036547961c2915e86bb11441ae9250884f0ff421351e386b206728efc4cb08a6152a8ebc6910b15474e80d91cf80be08ba42ec0cd0a991dfe315877f10b9447e3d9911ea383113c87551bf8912187a8ddc5c322b946e626d903d203146de1b4845d09b646d681e91c2a23f18cc88f51b38a1a45a28d8c5c1178546a6230845d1611469e02c81b6a3371fdc80d505f80be417c1cd519988be2e228cac5c30c6a19928c8c44f0829456e1b490189c0b456c6a08e04a31f1e8c3718598a2fb15bc8be51538312454a8c5d0f323130ac41275187877a0fda8c2c2090ce61b9c8dd51838ade16328c0c3150e5945f61de90f2a2f711d41fe84db06d2117424c84270dc21d123b9c14f0ee545e623091778b86) (q (ReplayFast.packedGroup 6 0x18bc325879b0dfe0bd41728239147e188c310862507ee1d725efc623215e2f361188d8c947f181430085ae86bf01b409c86050c4218944278bdf179a05340a7831d147e0b64317868505ea0bcc11c835f063e436c1a18457215e277a955c31f0cfd4aa62668121254e05fc0c386610c4a131c9548d2b23d22382954c6251a7b0c5459044e389c6189455244e3899a0484953817f0aa2131c9538d6b191638bc01d80ed07b601dc69e84e2a54f35ac6fc81631a3639148d281bf254b2d6436482d491af188446b890109be2342950c62300a208cc10882311c261a44142529f8c4618945eb822912dd4a7670e805f25254a6e1038243851e090a947c4310741241e3118621251e241a51cc0eb0ff6108451c42bd838e0af294cc0f1224d4a5e20e801091eb188447a52958c4218944ea4ec797c63b1c6104b8789be4a525b7cb871d8e2dba94ac4e117ad4a4e31186250e994a463308560a51f188c31288e509ba23e2946c6010c0e01b403884ca9ce317ac22a83f68da7198436945478cc2181c0698e710a8d4a2e3218312a3db18e48f65253a4a6395c2f642ed9e923bd41768f78a5130adc372435b8c4a0d6a659ccb318fd1de600f87789e8f117c2f44f378a620e442554daf9b5e00d26e7cdcf0b093a1e79b8e871ce93cde7a3825d04b63cda7a3cf3104be3d1a943c20f149d4a1623f92838c8a053c265500b8c4a1974805501f8c5a407a895c53322551cae1a584050e560dd2520c04d1481276e21189daa50308a448c527fa4960d44006527d9be6137c897527b9b4a14ac273805d095549e60a781828b77170c2dd526d88ae49b293bc5330961396623f8e588f0f17143188786a4eb19840d94f07811a022c7834d35841e0c1c69a401588960052939c4b7234949c60728078855b0ab413b4f519ea23ecc2ca8fc29a8335042f4499f8452267a937c03d00ed49b615985daa4d700b41ce47a7862a1e9a412c52b104949a61a68447075d499601c8076a4c704640a950c5803a498a0ccc1d503311b1e86286c6a4c700c41ce4729837e1ca409d52618d821a7a92fc051203608ca16ac0f505a9496e4c88152a4b3225c436823d11f50aa610b82a9049d495608082a305a50d5e22683570339005e17a82f100ca005a929c2b104a949360a78184a4931104234522b849608ba178c2f105ea071c09e51f18cba14a43bb512b9fa212aa85ac1ef06560cf2776c6e30f6d319e24584ca907f0c540fa833c8dcb159c36c86e523e215fa3b3c5c30ece0d0c15b915c907b017c1ff483b8b2a3e12410c76b231a1614172849c8cff18d433f903e903b07240cc4819839a42d2404ce09033a478c019830104a51fee223834d07591f9e0e080d88faf03bc03c467b81da02ec01d867a8f8f112c1d88107038e1c7c803813c800703b4001423f899a12e411f40d581aa1fea25cc53318cd0aee29981312255077e23984b881b303b40ef8ccf00ed0356811883d0c8220843e3801901aa1f9c00c883f18be42b441d40d581b20354274854b19860d8c1c582bb10391f1e9158641103220f441080190f8e191425a862700e201b4035817f0242202426e864d1dda1e748c6849f06c60fcc3eb47c783ba189c8cb81f50f8d465e26e9196907b48ac31e883d1e2701c403583f69ddb01bc036806b1dda39f478980ed037e077c364866d16b201dc002813ca457006427b88008fbb1a043ee4d419a82192a910c06f00da486e30d860d061d48663b5908b1a1247c68f8822304ce0a0a90accb10f39480e1c58dd4a3e7169c91a43e58c620f928e9c0ad2431471e29692029d0714cc8f946698a6219a2352c1db0d4903a60748e829cff039c73f4cc38a4a330a8dfd01300192d860328b608017019400551a5837e0af2893c3df007e01da6b0c08b1ac142de27b83f6a15f0b1c16080e0a1431dac2c25077a0ee17aa84ed0a116e613845ed506985120a1c16082769f07028c7c1501181b603742ed4e778122025c21d4e718126025c2904e4982a20cbc2654e0182a20c3a6d7c9e5246d32e60a3830e968b0f0c2e890f2948303e40594a278ae20e0c80d4835a16e0032392c61b0c1a0c322d2c5a50c3d175e0fd89f88767190c2d74089944e2902013c089004e14cc7008027202237541c185331cee022431185d7076620d401385331cee022409881b71b5e4044801822b1baa0e5c1c18035032e009c81b85448ceb120424290588baf2bac32e840923260d4e20c800c860b15cc115858a843f087c13b40279cee022480890030456009c14285f10327174c13b4027a022375401383810a6a39dc1d980891b6e400c3488623012e41a4801822b045a0c743218e49006a064c8de8c6a804f40442b78cb91baa39dc801822d07360d3c013802d06a6405411583b30112188c18291271d1a0a143489069215e469426a8674860b40442b78dd51cee400c116839b069e009c0168353202a08ac1d980890c46197c294852f213a0b0c34891a50e4a47342eb87cd060a16fc2e890c9030a13347388b448e4b16bc3208724a34b0c7432185d705ee16ba8b0c1c920b140460448e7720220a2414282112139404673b82c3202217aa746d1d91d19449e0fb8aeb13f206d442d865d0252173c06e90eb001942be18e8645029e132c0b99220a14715cc2c5436189120d8284ec2851d1b3a3413b50878c8a) (ReplayFast.packedGroup 6 0x379495f83df0d121a4c87486c50e6211b425a85510a1d34c621f85e1025205b41018df50aa24af46f841a1a57204340878d310c4626446bb8145005e0b0c0ed8d070c0218241868de1049e365412d820703414b0e803868f25834acc03b4d5da3e617aa234c145007a10fc0398031003a188c31285e1079e4b0403b86930d8a11a420e8d5ca58311542f552bfa56649ba05ec2e9017a02d40e387b11c0e0bec6d34e0f8c42383a713c03b002a4af471384b71a254af607883e308da487c03b52ab9aee337c94fcc21002931e663c8c2119f612dc6c04c218c461884955929f09a63084114898aa557188c3108625099e135c1bc4c798c4600546688ce9199a154c6bd41458596007463c80850592008c01482c30bd64aac2e880e1028a06ec2c883cf020a39140aa8d1b05d204ec35e8723257a169c717844307620ebc25b83491c960fbc70e52bd8c021824303928b061e074c0b7811ea5570b2416182cb0bd6008c014802f0c0218241288155028e1e841894c79990631e40118029193531e69558c5d05924aec17482cb020a178495c810d021e315462c81c302761af43628c78a577188418e8c7098f304a463c80f508de154c643817318e131e6018801d0c46189420e83a1016231e42128c4ca5730b2c01180290c12181c7fe81d903aa047a95bd1af08d1446e3118625050e363c88d52b59ae235bc14341558c4205526c7c0330042363a4fec9fd02814ace72292aba5560f741ef8e4b19164ac60bd8df8a5570f3c9558e13066e4abe70e92ad80b24a4a955c3cf0cc2188c31282c31c3a0e649558439050e0d441cf801f04ed4aae33086230c4a0e6402f843906a20e7a893c0f124de449c6bf52a99a66002c00983aca14f3cec7a4825b1d1d142e285902a8a37075428d90a6a54f1bc4118529d8a9641d4070529587b20f4474c528d820248ce0298084a1c3006c01590e0909f14bc0fb86709097212c26984dd10a9212e42584d7109d47a62308558a3a311cc269849a8e770244049873aa28f14c41c88e76a25f0e2c72c50e1845e400a86dc09701220e1c21b50758cba034c0c7c0cf012e024c0c75045852e2d827a5cdb1045d388631d90529c230244014801b012604dc0b581b49ba703ac21084689b73129c1cf4d5d87420fd269ed04505cd2f7e095814909da060a5e6c531072241d46484025850e0a240128e2c947f00c4246819914c127b68978dee90bf10f421c836307f6217a48ac1f5026233ca47ac65d1591235e1cb8f4a90e70a1c438c0fd0161215e3118a3e85df198417747c986de37ba19bcc8b066e39123e0d1d10e5d0d7e1ec83df06bd1d7604a8091050a1f92342c7c10fc90d7e94e8e2e866f0f64717423f8056025400d80911b1e1f9200ac23f002a37e211fc35f099a1884303928d0f9208fc42b40158eba04541af8015099a04843008607066e21c40e784cb07721a12438c015066e0cec3128b21002a0cdc19d86211ba60d7c00a833706762cca3f3c3b9099519fe07880ef1bad0cde00a81750cfe04543108c8b1a36376c01d810701de0cda3aec67f06be0054312875d11ae233a3aec6250c4207d458546858cc237fc08188130d090cde03b868921d20af409f8e0b05d20cdc18e46858c0218243108d570676493c919467f802a37e40ba8c8b07c63912271d24f0b591296083813e848b081c12d824486f32f8c114897686bf00540fb81ff113d0bce484822910e5055618e8df8822b00540af8df8802b0d7c24b84cd02424a9c0bf81870cc218840928d3d063a05543ae82f3037249d46958685002a045467980a3014e131c036862306f235fc6ae8c791c22479c13f823301da36e41a18dd1041e0f6c14687a11b36138c71043798c4618941d0839900660f3c11987e7066a129414141158c462f3200ac4cd02fe49d469581d1022a19840dc81550c42061c18e806d0c4600541a1837903ae137494a84c707ed0de6857854120b1005616c8621002a0c720ebd14713d9005619a831f044634ac0e8811502aa01b409c86050c12188431284c7094a0a0c19981d701960a2c1598221002a01644b0803506f219fc5bc40159aba366c7108c791c2203b41ed825b00291a16695811517be14e42e742f39a7a1d7426692a706be23d417992910d0a241c114886c8d0b18842a884dd120e08a443842f38c420bcc26e88b485e70b64266812102fe04e40c389150c5e436c342886d05e60c7c5ef491585b2188409c890117be4aac48a50db899a04840bf814d05b218840c3831d02aa049403681390c46181426f862f0d0a0bcc17a831f047208f41a18bdf0fce23ec46b8231077a436c22b90ae91eb0d7c266866111ea13742b088ee9a7b048426692a7030e0c540bf814f06be188469e8dd389ba2ce269ec121099a4a9c0c3831502fe053c69e4d7ba1c225f269ec661099a15845994ccf885a374c2c2475d86be133409092a702fe061c330875d1a5647a44494bdf8c420c741a1814d0292055403686610c4614f429c90af17be41648f48464947f09fc11847e798c2351c3f38d7a8ebb18843ae84dd14291d7609084cd02fe04942638d6b191638bc07683db00ee333c0f444e384ba00521afc4cd02424a9c0bf818706be138c3128a0689c718940a78d3c86bf0d7c310862515610d7e16c84cd02424a9c0bf818709c64aa41af813909c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41648621063a0bfc2348cc5037e33b40ee8ce9033612d4952814088d305bc31082c900020c7417d82ff03ba09e468b84691c0e02ec13d827f0d6a370c6c5914b08ab0824730427982de0b24310831d05fe005425a819b8cc21884312856109aa02040a28c790bd601ee22a807a828b188c193407ba3e6169c019819c800301dc30086090c420b240008c651b2a0c740b781630626335467f8a19194a1a942f5400180ee000403d806d017b059c638406d80da0b2403b92bb0296043421f814f03ba188431285e1190e4a4426a83cf190603d42a9846d18e21cdc0ac915718a239fc94f8c4d04fe318203dc00102ae058c66f81dd00020b240ab81652522058c03b82c31bea077433082b7253e35dc8d68279037232bc6d980e71cfe010434e89070d3245fc2038e551b3d000603d866d000202f40bd8d07143205c40bd8cde817b05ec65740018cda02f403d82c90bc21aec000819b028a32d46868a1919c9051607a853b0e721cdc5ac9157028a1b9e0df84b7028100060b78caf1a0e37a46f881bf0aa6000441c46bb8c021824707846902de0c3a336c0bd00f601dc30086090592178495d8c5518fa313418781bf01ce28646288173190e12dc0a086bd0d8a320c29dc4430aa60f5c23640bd80f601dc33086010c12188431282cb059201c405e831d062614ec62a8c4d14323144708818a8a77182430082c90c4201ec05e831d062605bc0bd846903ba19840dc86210c4a15840cd85530a76331400a88e309a6240229dc1dd0cc2158467780710c460b2c94f8a191942360c0c54469997e345c50c8cec833732ec6748a191a2502f60ee80770cc2180430482cb05920c3c95d8caf1a0e286466f804f02e202146fa867107d637c421e8de50aa6109451a407b8c021824164807b017a1824300862105920c7418982cb00e202440c5c7a10bd501ee13d80770592062c6458dc71a363914717816f011a0a540df80f5088601ec677418b8c02182405ec30f02a901ee0838b6080ef01ec0768df90592188418e818b05fa0bec174807704f611a401192b324de1a2487490c7017a096c2038dc6817b189467f80bb0d6e335469481a71a4901ee6fc82c90c420c740c582fb017a0ba403b827b08d200f46a78d4b04b6101c863868900f5062e05e8d6b1bf2062c0b38d1b1bf2062c0b98cef01da11a416486211bf20c74174803d258602ea0c5c07704f6371c03b80730c420b246fc80bd08d209ec18e818b033605fc31280231a4a069c17482090cda03b429d466d9ab233dc1a38d208a7714ec7054347868e1ada29dc469041200f473086e70cda4b020cdc2e902b20bfc6668cd919c2335407682970f61062e05e82c90c4237e418e82e900ee09ec23480730cc204840bf82ff0316158494f418b9ad2370c6d380ed052a1ec205ec2c90c4237e418e82e900ee09ec04884690046180430482cb058617840b5817902be062c2a881f103ee066c40c8313249e10fc2298e271a2e02f47038e43020e03c46e181a5811a41120cdccd9198a066c40e8cc88337082417486b70d6a1aec8a590911cc21d020c5cdf90c420b240af817902d60c74174807704f611a40cd8ced19b2331461082090a7606940c58cc88e83338417d87f119a914ee6ff81bb039a050467083478d6a452c730419b9bf21884164815f02f20c74174807704f611a401e8063253e370c68b808d0412041c05e813b0d6a452c337819b1bfe07347308e0683370d1c3118625014e02b41d08e1906920d2c71590f11c7101ee959807a80ef11a401e822300460b2c164828725661d0407880770d1243a46988caf0c420c7429d82e91926066c0bc8167193a02ec64a419b8a76324c3308cbf002a30842b081f70c420c74174815f0336325435b8c988a77188418e82e90cc205cc0ac816b197e32542b08c9d184207260df8140833702546ad81c91d1614ec0cd4741a5661d026bac4b700291d063998cba8a7718043048621063a057c189853b249d11a6959874108d233026a3c05f07411d066c284691a8e09e46c787411aea109470e4d7581e235d23a0c0f10c46189402f87409b0b11a46a382791b1e188c3128d852236017c1e783a1083a32ec716c0e51ae936169598469197603946ba8469197610742348d4704f2363c8c88e35084638526a3c469194234c695987329a4b015409b468f80b2188c312868e8e833fec6ba473180ba04da347c351251d11a613f8d8c8343107c9244145998a39fc64a410d8c460b2c6358e2d01223612011c6230c420b242f08991028a4ae4086810f00460c740b5817305d206846c58cfb1a4a351c35b86bd200e1b143478d8701da188c31283e30aa6449c94b846e83434ae4011816b028a1cc4312862308d2004400e8031073e198495c86210592008c0b9816b0ac20f3c20e831d05d204340a281050bc206849378c210d121a4c87486c5027e33dc689855308dd11a60a28023257205ac39884691c391cc607880ed1ac911a6164862100460c7417492b902e605ac0868145020a19840d083e124de1a248748561184204fc68d41a185921884011831d05d24ae40b9810f021a051469f92b31a2e1d049374023828a008c0788df080474ae40868d07028a0b241658623132235dc01e81a1004600a46358d311aaa10fc03981050062007431086250bc206146f88469073e) (ReplayFast.packedGroup 6 0x400c1588e629a27120415d438d82660e34257422184960882686c4ff0971341e6a1864a8623137c1884c4b8aca47b2624c5eb1883115c83b4a5b94b63eda11ad129046930f661e8c410b92311a61ec5c30b8a30f2622cc4518961704624481d8a4e103c1c0843a8237046c40e4cff8c82132a123c44b0b2a091a2ccc5690b9216623d7c1c10f5d33de08b82de99db0e1c80d47898b861e246f74c9b993617ca674c5310955339602e8db899c315bc896400f861a0c3c157800e8e2f1e2c38b91ec8dfb1bf41734cdb874a132a1b9c04506e6498404e4cd9863235ca66ac4d71fc5333618585ac9997135c7c54cc5846247ac1194cb5a0620c72038c457056632d40ed81b5198a01c493680931fea0c541994cc9826a129c8b64071998a01c403781db0566115c199831524420ecc91f4cc58566430a65fc457247d32d6294852f12b5316630d82dd05b6466a22cc4e108b244924b2c3870b1d25762278c588f2b1e544ae8964995f0d641e2495f805e00cc77d8c89073d25764ae879506d2257a3cac79512b9327621e852724a210da40dc3151035326602d8057036d325e06280cf04052f7e1da864508fe18941c683eb13ca1a345ef904b043600d264ac0fb01630154058426d89ee09b25c1cf3d17062ee2649c4610bc9323e3b586f71bfa15fa32bcf571e82096c756463f8a1a18fc32b4c7d8c9647241314c7986de15f263ac05b00a2060a634c2f70496475493f9237041131961de8e4098b30d449284c518a561582355c097089e1aaa627c60f0c3a0c3252dc10d07be3a7a50cd26d1ca51b2e03786ca940312043148cb7096213341b189ec920f13b464b49018716332c25748198c1a32323f8c4d321e91ec61b18e248f5b04a4679430b8c36183418540b381fa015c0598fe9229d10c621891488e83083c6b78231239e3752367c0cb049d1b2e10782088d77135c26e8b208d3f0d3c1e2419d807e0f7c0ce443f855247341434245848a00f421f400f84360942005c443037e0f5c25b800b001e4aa2005c3d7037e12dc0054241889e147c928400784ba151c00382408d3b16842d4861e8b4b167c2d2466f8c86092c2d6466d85b644e48a2454784ba1f5a005c00b0759139684b807c88df071c13c446981ea1b9c29d86c50d791016220834b08090ebe1a683ae88ab178c826443fa12a01e21a3c06b0202038213cc08d052e44ca104c3551a5d07360668084833b03c403c419b8d9613920c9ce3f0109062e888808482bf147c8094141814606e208ac4ad0972336a086c10d1d2e0f647d5410d87a20f5475340bd96921374593409b9fa6296a044ca0113e213744f3407793ca32a2036c5350869008e075842108824adc04d400180ee00040118c5d011205ac0bc815f18a2321c62a8015096e31f4038806c811301dc6388023800218841648089063a355401181771c1d008e164862101120c740008d5502ba341c0118cdf00d6005425b8de900db073c0364089804601ac00086010c1202240ba817b02c633346b48cf704f2005425b83131abe076c03640898002355404481771be902260118cdf00023554035801502ba00046aa86010c12341c18684b7039a37a4036c4530219011e6c58cfb1b0235d46684023800205bc0b48d54800301dc31082cb0592178400082e9063a4aec011804f02ae02140b88d07079e383c0df8df101ea154c16a86cf0d8a14ec236846f1bd2110420e90f11bd9008e164862100020ba418e8cdf004632bc73f869b0d7e01dc95d81dd0cc2188c2f08df1008e341c0b28e0f0ac2045495582d5096a06ec92d40479cfe1a7c362869b0d7e1a645ac804101ce188418e8625037e469441c82d5096a1544707850f07da0fbc1e78de91bca110c3d640238592188400082e9063a337c03b92bb00d6077433082cb04f609fc709804d1b6635dc338808d04124a7c0238e0f02ca0fb41f78d07028237c46f48de500ca06fc0838de101ea110c1a48297217100060ee80770592000404480bd25763154011817d18a20bec50c80bb18ea313435a827b04fe452c634845518c1008e1648077017a022462a8c83257601b4000806f0046180430482cb058605cc186818b03364ad41288193006610fc1e384f70339066e1258d5c831718043048089059201dc05e92bb00da05cc1868c55190600040378023059631f42218193256a092c0c5805b13f5062e00082c900ee02f495d92b50496062a0c9c1bf01ea1894048827b1a4a069c6348c59011a042c5b082990f42323a05ec06d02e2000405e806d02f602240c982a90d52341c6bb8cdf050e36cc1028065020e02ec0238e13011a1ad41f683ef0cde37a41a48de48327000405e806d02f6022403786010c120b2c161830d0282007c02682510317064c143414183ba1984042867109ee17ac3d081db0a8d02f60288144811301b403b8165017901b60ee86610ac2050403680010316055c6fa80890102051495540898c4218946278088831707743308561028201b400086010c120b2c1648181009e05146cb818b061a383c6f885531415062e037818a8327064c2f5406d83ba01b40c241418002077403b80230cc2188c30086210c0e0b2418e82ff05f6050462a8c8702fe31d49438c6103364ad41258561190635746108553099635ea0cdc62504f6349463481a704120d1c62c414182de)) (q (ReplayFast.packedGroup 6 0x3ef47b68f5d1f2e111407b813b838e0692089c113027e04ec25b81c71f39044e22180650d7a2d6439180c1096e1fec7af8f7101763e62060c0651eea3d8c7ce80bb81ee11ba05bc00b07de0f3c0358591049a02dc22180bb0d7a1c8c08983b1096e3c9c07f86aa81772fbc2cf82e9010e0fbc0288145041e01ac35b82330182129425b8e4d01763c3a060ccf101763b3a05bcbef0b3e09342c882e90016021c1f783eb079e01440a2820f00d638c478f8edd01fe05d4119837d070e02dc05d8f0d0216070c35b86bd0d8a1c8c7d984410181042e04b8451082637b403740c1820e01ac7d984570182073c57282d501d63b0a060c6a524da3b0c2f08dd281770df404987f7023a3caa05bc643027202546f687a10619002e8ee83cf07d60fbc060810b05d2077409c8087041e01440058d670b222fbc05b823303020c541be838723aa1ef42f085d1082a02ec77384691db902ee07a81bf020e02ec80482d4816f0f3c1f583ef0182042c0058d6717de164417480f5037e077409c808700a201ac5ff837d070e06048ea8291020e02ec35e872305aa02dc228865d08250b560898f5d1f2e3ecc22081a48227110c3a8400b87d60fbc060810b05d203d40df81dd0272021c028806b01be0a2c15882af054649fc14880b70016041c7e08fbb1ec63e7422381a4821703d40df8065041e0aa48e6824f05160ac4711800b1f763d8c7e48443011a440a005c0f5037e01942a9800b1eba3ef404684452156413a060c1bf010e0fbc1f5820f1dca3f147dc8107096e030415491cd049e3d847b9828b056202340798d3308963f1a060c3cf07d63ee41f78fc5096e021c77292730d7a1c8c3fd8fbf1c8e077409c805100d602de10783ff05ba051411981810b0e0e1c180861f091e4522043c08702de3e32043c087020a365475781bf143a0ba41f783eb079e04ec5ac86c9016e0b547dd40b7820a06fc174813b0d7a1c8c07a810f05ba01441078443016e16441d884b71c9a044a05bcd711e0e2e4a043c06b041e20f47578a1d05d236541f783eb079e0144605809301a2359c2c880871f723efc22386e6810f02dc043809302de3abc50e82e91b2a0fbc1f580f502163e1205bc0d11ace164404880931d5e28741748d9507de0fac1e780c10dce02dc7dc46e78ea21c7c80386e70d6e3c3a3a8c3b1075e12dc7e040b7816e3b0c7d98f0d08421d44050410b837e110c0058b6102163c3a711ce231ed9044e08982b904653abe0ab816f1de928766ca816907de0fac1e7820f044608e4039806b05524734127906d1a06055c7eb828b056205bc19e915104da28747828f011dfa3bdc7778ef31de2111407a85e300d2070404691e0943b3e1450e84b71f1d388e7b9800b1ee928764a88b39143a31f26cac16902de3c5a605c7f704652fbe5f78bfe85233b6c7738ee51dba3b54148800a97ff01441934bef8f9a0fac6ea4a199e523c7c2ca8f148e63286400644e590a61cc42c6429580ae08ca135cbff185a302c2678bee8417082c14a826a80f3139409e403b80f2365401d8eae80df01bc01a8251049e123c15c45a588a248d4711848f0b4916062b282290b01276e7c48ebf1efe21344ed4eef9e06154c78049d389be13744e9406780ca019c77746cf8d9e021203fc06b003a01fc070824d05bd3e8676684971df13e2e7c8883b1e9111562228454988b06c40dc85290b9d30f661e8c449e7b38fc18287f6889f0754227905b0062495a1d3c439074e10d2657ccaf0b613cde79b8619192109f616e827c998f140c6634de1869e3782756c47f09da12ac8318d8e9d4f11842f44e5589ee053c0c08e55005e122c088826d248d3a7e23f890709da363c6dc834f09553a7607f81909d2f13dc0bf4e95803649aa749c2230b193a3618e81809d173a2c0bf433186620a948714e3f9c7e406a745c031004204da730c61b0c32054408f4e55829e0604926804f026d394e1978f3e9c7f31cc116858e9c730c148cd4e35849a295a0cdc19b0d79383e068814f09e636146d28ce31b1e05ac1a78e0e9c4f0344707c9e51c1d384680a87309c1f191486980768f0303943c04ce388fe338a703c2d3050137fe30d800e9bfb2a4426e8a969bdb186c16e919a9bc30be42654dc38c22132a156c61b0c22185c30e8d6d23ba0ab42d6419983321482642c62d08f63212524c62f0c5229225d9c46308be2eca6dcc12b026600d22ccc6310b311bbe26886ee84db1904136400b81ea002a29dc0f50a7528fe3198664881f103c51f41af837e06ba202c41f08090e36281838c8c7f0c6431f42a184f60a820c5c1010315165e86085969b6703949324da785920a0a6cac03924e1363e2769284994f0c5485a4c9589d2329a3dcc6470f7106ae0d58c949b0b11fc93d41d183a242126c0c2111d1935ee16e923c958f197456347b98c521ee26bac52d0ce1357e294922c9abb0b6c8a24d5b8d2e10e26acc0fb14a5063607d818c9aab016c8204d4f8546354a5c9c25304a20ba41458b60816709fc0594a5b8a5a1582123c29d048d0f6e3078b92821b296c08683db07ae0f4c74a4a5b94b6353c1f083dd1d39353e7d083e31d25296e52d8fa29a9704d409685d499670dbc26e8cb2993f140c64f4d43a0e2193a698c533207534be26b901e9a530b342f947618ec23e2a692c5331cb1348631d907d1c82) (ReplayFast.packedGroup 6 0x40406480c51c2605d4037806b006a086410b8113027619740a9c69d19de0054725413b8502169c8c19013027e1a7433087cb027504fe100800c827706c4677801508ca362a089c4c3078901de037805307d60d3c03b8085019a05bc0bd83c702260f1203bc34f07d6014c0358077027e04ec1258085018a051c01a413b80de014c1f5834f00ee04fc061929302760f140ab816501ba054c08b9263029712b432f869c82770fac0c58077027e014c037806b078604ea09fc3eb00a64a4c1a7806f00d648441e384c9098a034c06f8157029e095c4af821b0cbe241a03bc3eb069e0cbc1f580770316014c037806b039a04ee1a780c30b52169c94983c508fe13b4089812b0276086c01a83ff012a0244140884d0fd504ee100927e8227030c73c90030739030e801839e80ef014c1f58085069e0fac387805300d603144f29067061901be0358051041e051400580850d9e031406580cd1ace190c03785a102260d3c01a83c5028e31a4833807681833ebc7dd83d11f8901be028800b010a01bc34880cd0ef901be107805100161b3c04280cb00de359a005c0c102de0d4409c800b041e052c681924506ed03061a881390016083c0a58d03248a03040bd837681830304061820f029648d468183a9044608e4039863f0bda0eba060c0c301821234107814b246a340c0288251046615ec06f80d105d249141d483510272002c1e7814500d618fc1bb81751c12497c30c861318e612bc4048105023e04ec76b8f691ede125c25b8aa4827704ec76f8fa71e42125c079815f165904ee25b813f0d6a1af435c87230ff604ec78e80f31672057e35d872882770d241488ee30a3e42fa061c0c1041e052c91a8d711a060144128823301a20ba492283a906a204e40058145044608e4039806b096a08bc25283a50c7e0ddc92f8e3f064a05d42b18e61020a057c09f86b5080204ec7e38f291f3e3ddc2a980c2827730f4202848f0bc63c947df8f9b1ec203cc224813a891f123c57386dd0c561b442cd44059eb23dcc7b88f670b6e1012252c64509963cfc30a861d0825030625284c10296340c028820f04a208cc11784b51ae20344174924507520d44005806b1c7e041409f8b591f8a111406044c18296083c91a8fc8894b083c0a58d0300a2094406f924506a204e4005814506ee497c309880907e1123e131898e891b083c0a58d03248a0ea487d446f8c5a2922233c4410842119c8d7809c88db13ec29584b288d33f442584413a10e36ba1a8c00b041e0d44089820f00a201ac6818251028e08cc0688c7324bd0d46005820f0296340c922835102de0dda1a8c14b1a0618fc1079235248a0d440058223047201cc1bb831502f6497c30c84af1e0a3be476684131652125c781441388d2104c5af85c116b511a64ab85c112a9104e3158c7c875f30f43dc83af24ce31f42e283b18b82265a1d7cc7d12810dde392925e86a3002c1078113064b083c180c3a9246a17c216acf3f24bd0af66dc84ae83cf11ec59140c381e607040f386cd01860c92148c49700920dda146c62d19a9057632e861f091e05720e1c26d091242a20d2c1f70a5e06ca0aec48d0069052e005820f02270144119856f24bd03de243854a8177477414240b7808228e2043c4d309ba25f2037c20f0f9a08ca011c443088a11047da400b8016008c78081631f19008e028820f0466477405d802300de034c3be406f86fa02ec1588e63041e48d42cf8023010e0fac00580b700a205140358ded0fee01bc69a8119001a3caa037c7f706fa48d42cf85910562110c03483cf1a3a3bfc7798ef1174201bc04783af01ee0a3489891330376042e22b854e8177008c043800b07de01440a2820f00d617c405d8bef1ae2094492280d101be49fc119863f0b0e0e2c3fb8ba1028e3c0c77f8ef31e0a3bc42db85e3188e30242698bea8177008c10782a9049e340c06880db01be0fac028806b045e08cc2c3837d070e1fdc87982850d0e28bc2a74087841e014426080bb049e037c1198351010d02ee1a8820f00a22fbc12880df0466021e1c384148047083c028806b1ade4734151823317de0df41c380230216114492b402380a20fbc005811302964734043820f04660e2c1c3837d0e8235bc5f7859f0c7e09fc15183eb028a01ac01185e10f7a02ec19d81ff0672057441a8c4f1d623bfc7958cff0842212c4224023879e06940ae8ecd1d62008c77f41a5879e3b447598f2300470104011414b9e4e05747814113a39a021c028820f04660e1c1be87411ade2fbc2c8827f079e0fac1f7800b016e110c0ee80f5017617842e88415022614ec2368f030aa2053c0a5854c82270f3c39c87372262455c1d78ee11cfe3b1205dd1cd05461ef418a8ea31a6a0d0205bcefd02c63e12005c08707de0fac1e7820f001602dc15491cd049e41b468182b101763c7c0ba8f84817716440328113088606940e184b7076244c41488ed31daa02ec76d4291857a3c640ba8f7883873c9c0ba8f8e834b110c35e8b590e46030425b83b082273b947e28f9b1f8e12dc3e340b7810e0fbc1f583cf00a20514107806b05d202dc7728fc51f72391c25b84a504661af41be83870e461fec7df809707fe37b42d287cd1cda094205bc2e907de0fac1e7820f00a201ac05b83a91ae20944922923501a2037c119837d070e1fdc20a81050226))) (q (q (ReplayFast.packedGroup 6 0x31948c4917c99ab3a3469581b2999b09fc67a4cc983fe35d2479d01711e52fe65fc8498948f18b43178a46986b170c61a4cb9877a0c142b7918b18c92e4e2748ca28e172e4c6d346c38e161b0a613cbe909ba309a658c14d04d9296652c84dd148532be2818cc298cb19046324cad97260a0a64ec0fb050906660cc8cb6993740441994c89964e137c581416d82da05cc1a04c7f8702406a259cd71096531f602b805b037131ce36781b898d715bc720834f22b12f3e2458bce98d337545afc38316bd3166326879d231a1bdc84c82e698a30e2c2c74c4781b6302e06482d097bf032c52944b397be0942043c0870965002e005858c96bf15bc1cb8b5e82271384089407b80f60fda277c4ef230d3026387901a97ff0e2c8af4bef8d720fd23f3c4f70fcd2f7e151828297bb05bc1fc4b33954a135c55345d38c86174c12685ac964b0fac0378e408d771aec59984d316492f5e911818291c743bc4714bcf8c8a39225c9d10105092e46322847f095904ee30d813a8de30e5c387430d8c360c3209dc60d02751af62c783810d790c36378858a82770c3c09d830c8dd3289c1c886e9203615cc3d04b778ae2394a09dc13b2489080e06680dd04050dee1bd86cc8a47148c3314b618b5217ca338c4570bd514860ff867083db07b41a0448189fe07fc6284199890214940cc810f0a412176064885c895b189430f865f09592166312865d0902187a2cbc8590b2d2d7e312853b0e39002e00583f492df32c43d9496d86c6405a0b0c17902c20c3a361c6c317ad12ce4b684d712dd01ee03d928a86ff14c425984ad09560dfc3d044b38a62120c29d87a1072612ca2bac5770ae92d6e29986190ea212b22bac6190aea1e8425645ab85060a5414244c38c32130c2d54b5180021c9a273cd8509ce0e746714235890208d2252c15109492ce632182a5054e3332596c2dd19712ca62848cf89647092c1d942358c4a197411a4ae586560382030c4d700c11ca6244872894930adc7334a1d824249da4f2c36f2245276e37f8b7c932f139c671497d8c2a209a4afca8f150e0ebe54485670c520eba4abc0ad0a6a06d2404c4ff12ad086610c80ad101120f6111883c885f170c21749578a5e07dc4fc81b31c2607440bf49079ada09d241ec3631a9120262998cb7095a12145c742cb85962024210841f1d7120267bd84251d750b2e75e8f8708463df210cc533196e12b4259848509060e7410c80590595086610c839c9003342c67947fb81fa0b4a3fbc6190c3a32ba0e9c1d322e5057e2998d0d026207dc28e81b2803300640af4469803211a2252c0190949057600c815c8827006420942bd80320af20e1c01903851fc600c8e9e8fbb006470747cb803235523e3c0191a9d1e8600c8db88efb006479e47718032389a3b0c0191c711d4600c8d4a8e97006464d47418032332239cc01917bd1cde00c8c588d570064355472f8032257a2eac0190ba91ca600c874a8e47006481442098032082238ec0191e551c3e00c8c728dcf006494e46d380321b4a36ec01922551b5e00c90ae8d9f006486443ff80320ffa366c01916a11b1600c89e48d7b006464446b980321fda35bc0191bc51abe00c8d528d4b006469b469d8032355a2d4c01918d5169600c8ae48b4300643d0459f8032409a2bec0191ff9038600c80e0806b006401a453b80323f42264c3fd1f51130634b85b089472be43f88afc892308a4499448f8bf231e2246c36f196617d42fb87710af911ae3d187dd0685113688b8c7e889308a47f74437815a0a1a217c6812512179a206c3fd0dad10165bb8bcf172109a6210826888030dbc57d43af8b1224ca165d16103710b0e1bf8ce880ef0064056829105860b2c29a8cf3036e01dc617840d20e600bc8b0437782063a92140c46b0c9107a638e87b481ab18746e1401981aa00620f1c23d085d035614080d4816b07a405a81e286a31494656432589ae1d82148c0ad0511035606a902309ee3f9a140c5091e25006600c880084af15948c7424f8b82179210dc25f1cf9086602e91a6842f11741b5842c818f031c75486af1f71031e06392951d4107360e68a7f08c22a2a0e6c45d08c62a7a0d8c5330965064e281890082bf189491184a31aa904ee2b9820f0b1501fe210872e80d701ac2d385ea80ef024c785406b80fe04ec12680770202495416880850036013c0af845302ee01ac857832b0681057e03f806b08a60f14857814f03de06020a9c5230a56124203bc15300ee384c34b84370b4e01fc0af84a913b5057e709806f0511054e03780770b4e01fc70983c302a60a2425441538502327487889da827701fc0c5813b067e01fc0c582af049e007c04280ff068904ee0c5813b1c2601bc154807700fe0f1414081530d9e013c25e8ed91efe328c7c78497137d054e037807700fe04ec1e281550b4e062c0a98e1305520a042d4821b090e404c21b89da82a70804925413b81be03340c9407f80fe130c3c84113985a2e2c5ee407f8276044c00f801b02a6113434b901324ae1a742a1807e82a704ec089801f21da0074006869d05ee0b7a09dce1302ea05bc0378077230619840dc813b050e11946c6413b9c260aa418a84a900de0a240009254822705ec0b7806b010a031406683c5096a044c017848b0d9e43b44f2924b02a5044e03b817b02de021406683c5096a) (ReplayFast.packedGroup 6 0x18bc20044c98a6211fc25583630f3218bc29c8401917e230445c84e113d90d9e317903708020d9c325879d09922d2459e90d1164d13263b587b11bdd100627988c686cf150c6da85410b520a44111862f0c961e743b58d9f14e5012e1b3804b0c5e27344e485090c95012e1b3887700960d9c06b8647109e009c81b862f137a10044e244a38ad217248f6436789920d9c06b804b09e6229445d88371182128c45c84df0c8e48a2251ccb91186219c317864b0f461b8c25148678c8e0c749298dcd10cd20de452862f13c91326025836701ae18bc32384c9109e009c325879d231a14e441b8509163e2cbc5a38311161920de5958b0916360c445a145098f363f648ca44c980960d9c31784c9162a2c3c93e884f15f11326025836701ae13cc317884f073210045938c8916060da429c91c109922cf2200d12306d610021b3c04b01ae265c1b19037241a23041c18539083202f6412832d0019012e05e8877017a012c06b9037137e13744e140bd817a22ec02580d70c5e191c45f84e109ba22e4452847f071a0d9c4608c9507162704090812b063a192c3ce86f70a120ff48e08f8886cf02f4317864b0f3a1dac87b8d9e817b012c06b90370c8e2c2c31780bd0c9646dc65c879b06ce137445e8b4a817b18bc05e864b0ace1e743b5883709ba31e45894837a092253a025c9a30c5e19243d28709009622ec41b88b9227e22fa41bc83701ad2706292912e929700e434a48bd8ad2442c23a8b3a809718bc324879d231a1e6c02580d706ce0b648db8a6f08ea470c33b856914ea32e4533836914d120de32387c389ee48a2284c837219e1c3c749447d8efa009a1b3d03714d5012e06b862f00960d9c46088a5089a22ea1b3ca730c5e19243ce876b1295012e06b90370c5e22ec32488c10f3a27b43b583630a1232bc31789ed06ce3f8c02586490f3a422c2b387c3117a3a441fe847d18ae483c60c82992309254654084d91549231e0fb8a5a9003213c01347df804e33b44b2857317c2342c11747058b8637220f3d20b03cd1aee29584ff0ac205a490345b386c6163a06bc0d7113d142645c8b391181128e43388c723de230a201c2e51b3d07860fb852f0372029c6798d0d09fe1c140d840d783c218bc325879d231a100c21484a30a123e5406b852f03ee06cc0dc8647004e10a47ca89a31a560264386862f0c8e33cc0a086bb0b662bf459b8b1106d231fa2d9d18d08e6405c2d990928d77064480645b38ac60b643c940d78c5e192c3ce918d0242474406b8afd06c60da45888e251381142629781f70c8e142466a812123a229b2251ca6b085314bc0fb813109fe327c0d981b11a560e5c8b88e80880718bc325879d0eaa1dac0f081f7080610a435d87df094633cc4d144a39f2a463425185b28fbf078429781f70c5e192c3ce876b0eaa100c21486bb036634ac32385091d191aee317864b0f3a422c8c6876b024233d48e885671bde367c1b78b1113de2702214c1e10c5e192c3ce876b0eaa100c593862f0c961e743b58d9f231a2542201c52f03ee343409884ff0fbe11c40d981b103120d8c6f785151679078621484030d7629ac536862f0c921e748c6901708e60d8c6ea82d903c229d2214c42914e116ce5938b351606456c58a44a3a31a1dac2d98b21094516ce5878deb15f510a6317840308521aec4d186490f3a422c51780ad164e2cd42398c6e8853100c35d8a730c5e19243ce876b1b3e0b9453586490f3a463422691d11621100e31784031f9a423c8af83631a261dac3aa8def1001100e098862f0c8e19243ce8755080632dc0d8836313da20042d98027072210a453845b38c5e19243ce87550262100c65b81b106c627b440085b3169120068f28bff162a2cd46dd8b3c8807140c31786470b662c044008403004e2c4c5a782810b862d4a201c5330722100c4e148019a4a2d222d9c5330c4a191c2d9802708520e445b68e688b6718bc32487a50e1204c42d98d25100227122d9c62f0c921e94384879d0eaa14cc09885b31a4a44fc58a45b395fa2c0c57c8b0d140236ec57f44298c5e19243d287090f3a1c3469a842920aa2c6a214c533026218bc91891a903ba06e404c842d08520d8c1fe8e6906a211c45a18e910b660a0269acb091cca2be2692c62f0ace448c1b18e6908e23a4268ec363024206c23b7c3cf0edd342e866802686ef0a441bb843699ff04d4096870e929737bc1b185670c5e252c6928589129e11344a6494b8ace16244a68deb1295254611482e5129e47444a84c8595ba113454e4c7f88be10b25bbc5c119252ce66f588ba945f3f8c2b389ed13df088c1b185bc87570eac39749df89fe33e24eac56f16ed1d061518b3889871904261448d89ba1232397c4d719090ab630482ac851f00ac147435f879e0d7a337c5770cdd1a8e0188a2e8813197c20444a18ae231fa026c04d2275072e14486a3050d013600e81cb0cbe1974026804f171d1156250874085270a4c22a428f803e1cba003c28f000d091612d8244822b19d408a48e391c627522dec4370b7a474a4e9cf7f1f0a0f447c648e393de274c27089de91c3238c26e84d711c12c8693e85f71b790e86055805d08790d561aa805d074110be8cf842f0f45044e323811283cf079c5904b5b8972457c5ad860f07d616ba27dc4fb19f133d659a91d1164d077e1d281de99c7)) (q (ReplayFast.packedGroup 6 0x30044c44895935e26cc4da8b77134d22363bf81bc90db2464129c1bd04a60f9e1f3835a8db7118c8924253911a21b480181bd0c46224431788970c960f9c575825309ba1e7416c86db1129225e446889104a613340de804b05b233e4801886d09ba30a460890e71849094e129858e912b303c5978c0c84a72234129886da006281a129d00306c622440de886d0c460f9c5758895060a094c31786490f461b8c3ce918d093e470c44b8bb523de2eda44bc62f0c921e9438482e51e6208f47328c0c912b2244446862f0c921e7416c889506c616342b1856f0f2618bc32487a30dc6226c23a889717e1226e60f8c1b0946305a44ccb111771225631786490f3a463444a87a30dc6225c8e18c1b0946400c60b48978c5e19243d186e317d6128c8018be6912b307c8e18bf0912715cc38780a720d122468db81bc911f188c575488d837a191c434886d18be012a436c623037a3ccc80189b505b226cc4d690e7135121ae2668cf890d33144013477f8c462bac1f3c6130b150d9e11e8be8837b06f412cd003189106f64598259037a226c44786230a4622541fe90030efe22620dec259037a224412c889b111e225c26e84610c9e1e8c340824f2006226212cc1bd04b218bc1b3425990ca18bc325879d04b20b6431183e70a4623dc36dc4750f26158c2c543e78c5e192c3d186e323de400c45743ab83fe1d9a12cc62f04b206f41b3c64b0f461b8c474900310d50966317864b0f461b8c12c886911ba47bc80188da84b318bc32587a50e120d9c12c886c86cf18bc32587a50e121e8c37183ab23de400c1b343ab84b223f21b3c8fb04b31374732421b90f2137c43e41bd98a22db444f8b6910ca0f9c80181bd0592086c266825906860c7c466862f0c961e6c37f8b7d047a234c270925884b335640d583668437227c5b683e71b4e0aa40de8e1310ca0b2412c900b20062da410d84ed02f20d0c36d888d146a289451b8a33075628c2446c897111a2e2c44946db863e193c3cd86ff20062df411e88db0c9e1e6c37f831f16fa08f48019259171a234a1f3cb6907ce1b6c466c89709c2223236dc3e716d21b6c46c84e111991b6e31783e716da21945b486db09c223542308b748db718bc47f8b7508be23421f3ca2b0c9e1e8c36d8b6d0b1e0e5c43982a906c6219452a88df119a118c1f38b9704be09747964a5594562da446c4a2b96da21945b48b6f14562e344464a2b94aa28ac22f8b8696df2db44328b6f171a23542308b86971b193c3d28709227d2dbe5b488d116d22db447f862f10ca2dbc15b845f1a812dd65ba8d40971711746974b87972e2dd615b8b6f85120a0c70982a91d0d2db65b48b5310f22db443d845d224a22225b6c87f16d3120444f4b5390f2138443f42818bca0a045d9846323862e8a3e0c45d11bd1e063e0878085fb191430f84cb05fa003213bc8730162032c13b4b4fa0d22f7c13b4b4789be470a2d2c095012203140688e06880f3fdc2d28a5a8417101c8a6820a967313b46514579842a15e259bcad91562133c5604b27a31a1d7c7324b0f965e2b5202bc05719992aae5ed8461174928265048a05161e2c9c5084a0795562ab45578b2f140d239e49b893d196624d2435c86b11ce47bc4484b33990a2ab2597cdad221e47ba595c945127a250c4a08b7712692c9e1fe8c52956b30145f1497f88ea2ad21abc35707e1021e043898b12fe133c4bb4afd87fa2e9a202cafd08092c86231845f11b12c6e0d585609623470c5d3472b88c61caa587cbf314152c3659984d309ba2ada585d1190b9248643d9435986b240148f14b03960641e483d4b0996de2e1c7634b0397e23e045f640c181822c0c7d683d71f492c0e1ee83d31f712c062308cce90e721cc1414afd95fa2f8c1b4836d17792bf61b5836d1751211e7e588468a471974291440f881e149c83a803495f745ac8418c2309ba2f92552c5c1186928be7f683f09403297c32549ef809e3fca4f2c359099527661b5836d13b1194e32f865d001a49fc32949bf81920cca394ccbd0e5200d21f0c9bf13ca0f841ee8ea893cb3a641f18fac939300c41cf49c593aa16324e1cc45068526fe7d78fc507be3aaa423cb9d16d211845c647b7a2920034860906f220117362e687b68437086c7428e7304ba3cd210dcf4504363cba02ec05d073d210e2d383ca8ca710f487542b38566326a2e6c8471085171e32985c707a217324c3cf8d129f3a3c1ef8f7e918f3f247ba85e31f8922f67478f8d07b23e1245cc5c30b82301a433c96b07fa261a421cb95173d20de22e8bc68fbf17048a047c381be45923dbc84317351ec61a283411a3e0a9460547178e2e324a089cb8b02262dd2332c70f0d8a380a0f0c13103c1175669685d50e3916a60cb8034885340dc2144509a28e2f3464884c9825604cc387404b8096280a257c0911b11123e70982888803140c1c583678b1a186425741f38bf21272025c04b14ed035e24788208097012c31780d70c9505060f9814083e313b423f8ce881af29e42848a7c817b159c89189ef1b3d012e4d180bd0096191c3ef889e817b035c025862f1b6a0d9c05e84f314b607c429e85a90bde16fc46088cb0cca1b943db40bd817a035c025836701ae18bc32388bf1182229426e927d0f8622e205ec0d700960d9c276847f0f3214c42558363099210044ae80bc8803) (q (ReplayFast.packedGroup 6 0x246a200c875233e1e743b582290b0a0dac0c389a487cf277c43d8863233e1e743b58229191e1614090836306d611b443c41878a06061a1c1d19f0f3a0cfc1f3919f0f3a1dac114858513520dbc4d3433f827626c210bc9bb134e04ec19f83831362467c3ce870d135e21d42999037026223a40fa8099148206cc695817f0a06085c4af4383867e04ec1c189f513e2277424689e6870704ec19f89b10276467c3ce876b0c5226a44d38cb306de075c2c2433f867e04ec1c1892f233e1e7449283e78ed6247448f80d786de035a1e6c5f910410cfe19f83cd09fe33e444443cd867e04ec1e689f50a5e26844ee89e70c5e113426f852113ad0f36444833f867e0e0e4ef8874867f04ec19f89b1233e1e745948382872f0dbc2c243838ed60e0c1ac89cf09be37721c1c9d1045227642c2435986de08a42c2433fa33e1e743b5888108ca199c2c2430b89c244fa15ec2bd05a3075c11484dd123d0af62c28d09184e467c3ce8c8f092e278a157c255055e0cfa13bcd8d1b56096c64540c7818e05ec4e942599bf2198a129c8950c95086e114898c837b04c4404413ba00604ea0a3c95109a63d0a09dc21b04b2094c6cb877d2146162c09d81bd0c1a186c30c84b3028e400418991cb04ed0a061c183971b321b14351870f10b1003e0a8800e84b3086c1f3813b0c8e096410d8027236e2dec327879d0f4646343408a7914fa299c2d9862905022c0c2e285c32386305213bc1e5050509d6075846684b31dfc10d42538276268a123cbab202e2ec202ac05504ed087e23f84ed0579086e44f813ba00604ea0ccc3150e3104ee089813b17fe06620adc61919fe49da09dc1bd0332044c594813b048e0c7c0ad82b7236e087c2c78363161a1ee4324879d0f461e6c8c686811fb21ee410d91c3202e2fe45fd8cd717ed087e18a88d082b706f4123832902b6087c1414247837a206c0cc421b9606179c557415b827606f40cc81131652056c194821b161a236a10dc1f5062a13dc214808305a20d120adc83f09520adc5868890827706640fa81bd062a044c59483cf05d2188c2c58c5f1a52163c85182591e660c0409d83cd0c26186c306857112c20e3c1958b2d029e485c35c900506b2056c0ab884b247e3eec8538fc91eaa3f041a682468333400c0898253037a09d4195821b062a140c0cc850320ba0e2c31184010b1a04cc095861b0c1a15cc26a835902ae0fca129c1bd04ea044c1858339066a39543dc82b704360cac33282530c921e8c34088b3116222ac2f387671d4e46c2332c58b0b1e428c180860d0ae20e3c59690050a99135630c86131bfd0c2e0de831510ea220c141427582263144801821b037a0c2c13a88e109530c5452b905707510c2e801821b037a044c18a825904ea0adc18587b90c921e8c34088b1115622cc75385e7241246c2185c31514ae053c82b91810e4a094416e858d01a21ae213ad0fb037909662c590a306020c2a10dc4812006233415b81bd0226086c12c81d104a71ee44598d0711622c0c26988b8843721d480188cd05920adc10d86290c56243a10dc6490f4622c445986810fbe179a0e8c31503fe3952089c1d1099a06f43238253043633e408982c70b1e48cc4368397070609d404886cd005e224a089c1d1099a086c323802719f206f40c38647022642745bc81f50ecd086e12984a9043513161cb83830cc9086e0e88b530902086a129c1d1099a06f412984c50a66329c09881f5022a06ca0c3c315026207d44748a41030d131646c81bd03a2226c5a941999b1e237c878819884a707440de864704a60a24262889b1f06029c042886c898b094c0e881bd0c8e0a2434384cd11361354434814f1389094e0e881bd0c8e226c471421b843607462628253037a225c46a82c70b1e48cc47b81d084eb0b0413a41d1862a04c40fa8d3103a205f247bc6a31b32224e449858a826b14cc00e8135171d23a629991209133003419a819e912f191c262802704a60adc31188d50b1e0d8c77d877f20d20264799889715e22acc5678adb154645ec5474897a0861e74386918d1132482444b48d58c8e13140138253056e22464db89bb241226d23fbc1fb0a5e3762272d22309c919b60ff814f112213cc4f78184898b094c43a84a9858e0b042c78a5304eb087c143426f830e05f40a7850e84a7400c129422185b6088210ec643046e12a413a827304de241c10e80df0cda4a2c26287f6910747742c5830503ca0c2a129c25307ce2352129c8d90be6094c6df888291bf11fc2768645029e477a46ec3cd0019236e3dc8649112b1e8c3408895136d23561298647119a23545c248d98506163c1828b4e910722cc45588b7110626942318e04827704ec2c548d5837a094c468d0a3248e186c2c548cd837a226e18a8dbe912307fc279888d829e0602436c4cd09aa10a60fa842890d3133426a8e11062a49e2214c3152499094e18a81bd837a191c129886d10d210a45088a13140a282c50b8a2322f121b612981bd111a21b48db8a1320062824507486d8096317c4ce8253837a191c129888d10da21a4448489791362a72448c8d1128921b6448804b10da2234129862f119a225a468c62f119b192c3d186810bc2400c595489b8bc210b45cc9198912f317c44b489982262264215842d11360ff45c18c1091372e64614489792ea264c4cd8969130a) (ReplayFast.packedGroup 6 0x15ec30a861d2286368408a853b04960d74334821c86bb0d744ff421da28614cc6d0853b0c2a1894617821d044308c411047cb9c5217aa3dcc4d721bd1e261b787888f5b188c7f047358aca166a220c441083e1cd23b8c50d16d51dbe06d80c905a51d3e06f925c8e7b00744e4410382060b4a379c5eb0de617ca393c06300d23a222afc4570abd1c9604a884d10c11c8e751901a8d9b0e3c1be86cd0d711bc61c5815b20351b7625087ad0d7b0c1401a822d0d79003e32286c5001e00d2366c15105861dc412846c78ae608ac2c646a98c32235c29d4649993a32b231bd03d206917fe6c783b50f410b0e32282c289931c9c27a854e83a313cc67c81d08327323426481928beb190c6ea900318d6017c91545cf8a1204ea261c55519fa420a254c6f102b511ae80d858b00be104a1cac381072a1b121ffc5c518710dee1ff843886af10cc61e8f7683a312040e843339fbe19d2195c22912510b4623f8d5d0fe10b0e16e8e0083db0cac0f642bd92de28fa14bc4730c6e17fa148c45d23710a364238c2d106e2e72139ce13010a014c21e4259891200d20fcc14f04da121c627895b098507861ab843483831e642988eac826b029c09a41418a6604c40a041af81b603742ef419586f61b72054c39f00ba02a208ac0390095039e0bc817319e5028616186cc811314d403a81b50252173a038d0d920b100e611381e10072245411381f500e200e481b822680e301c401c81e1044e209c8058feb001a04c44748431035901c611381e10a6a00e409881b303a611bc33a8115096213341b189ed136900e611381f5007101b639c87ca8073089c0f0806d015a14d40da8cf300722d543e882590ff100e611381e100da02b4038841d0af600e42668b0d01123c5c75f8f790382039c3a780a0811302b429a81b519e6056404482c705823fac66984cb03aa114c37340898ff20a441088a4e807302b467980891f1e3c5c7bc8ebf02e2070434a80391d1d02260b781731e4e3e747648eab0382252a036c22703c207e4812806d136a26dc044831f17a626ea044c07100da26dc4da8647032a06bc3ce919f011106be2bd876b05a2367a0cac5670c9e41ac23585c3222501b6036831f0bd616fc7ed89ba80db089c0f0853519a601c415e80db04e606ec06e841d051a12a42bd82310bc21e7c0ca81af0b5e1aa4019924b24a2198c0368d6b1c1639146e38e3d1c5e030c07a808d052e1104034876e835f08c429a9013001a01b4331874d07d235ac7228d8d1c96154c0eb4195844e0d040dd85111e66150c6af8195161a05640b7816d1a7e345c6b48c8725461b1c0d742bd851a1f9415e8d1f21c60cca15ed1bd0e450a3603882bd14be19243ce876b2502367c1464259866a096215ec57b14be2dc415e44a9825e02a20fcc1f5044d01c611381fb03c214d403880ad036a075468281fb0a6a02b40da851f1fed01c603889b503f226ea038c22703f6078452d84cd00e2193c3ce876b2502367c4da4071815a318c0388c5a83c3061c11182270e7a13340f084a9044e3f9481b846e895317d4325879d191e347485041e18e7a1ee46fe818704461c942b384a903c11c9676087248f731cf42668cf9044d1dfe63e82328e7b061c111864f0f3a1dac6cf85850e7a2a741b182270af60dac8af895e8e7b061c111857b0c9e1e7483585f50ed6367c599473980663ffa317c7a50e1239920f0c1e1178916ee1188186844f22c4445862f0ace162443241f9a33e1e743b58d9f0ace1e8c340908b136e170c8dd90810b76089c0fc85e48e4b3f94835862f14b11c661b68b468e1b0c7c4ed405580aa072a24ec36f093919b60c3889e83a307443368dbe8d0f1a1c52983f28e1700c45e742218aee0882161c48305851b9640c90508cfb19748098835001a114c49d865f03b619f2333c50316b5115609684548ccb1ce46c744fb902631ca0a5c62502951356164870a88cf18cc39e40b390ae02ca1e6c76b067f367c458428da21a27da0c3c13b067e061c26a83cd15c625241148af115b60a3481b8ac2879b061c19f84fb07990786615848d17d9061e26a8467027607840c3446789aa0f3419f8aa308ce2aca27dcaa315b6123455944d5867e22da1e6c33f02762b8a19fc13b233e1e743b583cd0cce13ec19f870d0cca13548cf87a30d021e743b584a908c245e44a182290b0a323c1b181210362133489246658e1a467c3ce876b128a1b9425486648e1b467c3ce876b127a420456a433f95be2a648cf87a30d020cfa372ca9f233e1e94384879d0ed60c2c4a28a8b045247ec2c244fb879a061c09d86e503c313ec0f046e5879a07ec333919f0f3a1dac372870d01ae1352386c70d12e61d9c4ba470d8452367c55646e5879a07ec333813b15be1d9c56e44a9a33e1e7431480d711ce412455643cda33e1e94384879d0ed604ec2548667079a22b445588b310ca228c1148585191e0d8c0908e6509ae2ce44534667830e0b248cf879b1fb210a226ac4d50ccb08a4306cd9f153913564b491ff12cd035e3b580d6895304ec24083cd915a228c8cf879d0ed622944328e5f06de0f32233c36f10d6350a226c0cb137e0d0a214d0f91cb9100616490f90dc90f9e164819887070c546fc433f95a245e456e4217863e46820c3c9bb067e085c1c189a710ea0f9c8cf87a50e121004491830b030e))))) (q (q (q (ReplayFast.packedGroup 6 0x47c2b780f3041e338c011819f17420ef45f7411f81e6340c6b380d1041e1b3480d80f31a061e3430d872c81e703cc011900320ee043e1dc90b681eb1c7470d40f392ca04ec11d89b90476259409d80f300460c142c7858b06c60e3c35c85630ade2ba425980f50132043c43986a3023e30f42198656823f26544cc896b10ce17041d185b8821f0264133827b1d0e26544cc896b22ea1e0c375842b085a219c2308539131503d618281ca8047008c2c7858b07d60e3c1f78f3f01ea052438740f58046259409d823b01e7025404882870fd9008e0378c6501e6008c05bc0d101a6177a011c0f3016e01bc63280231a5206bc2be4023816e008c08085f2804702dc01180510e1e1d8428f80f38bd602de0378c6500a213dc07983eb016e02546c884af0f4e1f6c941814f07b502de079837d070e008c0378c6504761ae410c810f079e020c1f58213016e01bc4d980f500de3e2c0b7896100ce175c43a40f581ea1dcc18f91a1139902de4b08c3d016e05d47c840b7987a01bc05b816f1f2102de61e8ae9096a02dc7a891491c6e221a087c06f18ca10ca07ac04b139503ce0378c6501e60144037802b012a3644257925f0f4e186c82587da81e701440118c0880cf18ac12940238c4608ec0378c6500ce03cc011810f07de0fac02880f508660c747c5410f80a20fac1f780f500962ba2011c62300ce03cc1c5838700de319411d802281eb00a401784a4816f03d47de8ee9016e3b2a011c3ef07d6122c03781492506008c0b7816908663e2c574811f1b7e043a08fc0b905da283a087c433067a0c7c08788c72342309a087d1a11885008e1f583ef0292319c31386110c16122c041805100de088c039811f031210cc0878175082e06340118ae90c961e743d1879b0eaa42947ec819b0a82250413282b703522f9c6a68c168353231c57d8c2683370754014854b0dae1a8c45988ab114a1374463418d99f2146c33140238062122c6338611023e1064313860b020a088c25a802303521a1a011c4331ea2066c3258a190f46429401180f59ea63f1c2ca8fb880473d44047802301ea06341348eb71eaa098c210855312c509a614e85951c9e3bf20c6cfbd1eae3ba4782818d1d95066e2198c3d1e523ef47ab8ee91e0a3f1c7658447031b0d34134410f806205241f5848b07de319c308811f08320f3c751818d096a3e347c48d511f0a28e475f40f381e6317c20b40f380ce0fbc1f5848b00de319411d928300962ba418e806f1e9220ec6208f9080cf01bc1e78067058613dc0a4810f009603cc13e8105096a3e3c7c68ef51e2e154c0df819a84fb00a43a540f3847601bc63280670586043c02580f28337066c09e410f829200c40178029043e13dc037806718ca12d420b8c5f08663d247c88f8f1f1a3bd47bf829d1606111424b8ed902d2043c78b8f0901ea3582120c5c50b862632093cf571f623b2c7e1823d084628ea079cc3d0701019e27b817509160414018802900de3194028823b096a0b541dc80670c8a05443628313063e076c65f808302de0c5413e80e104820a2c15285f106ae468453e406782920b541dc806f18ca41dc16a83b902ea04140188029005e01bc6328051047612d41e78433082e0c7492f821f010605bc33483f701c2090436b828b06ae019c27180f3160629447ab897906ce290a079c4dd024e3e840798f67092e3b52093cf1b092e3b42079c0f3037e049a271cfc91e063f047d78f271eea3f140df808f083e0a4a1abcc3d08660d5c7e18f051e523f1c079808f037e34e216ac02f02920b521fbc0cf03aa19a401a437381960a9c27140eb80be0fdc1cd40138b461a6435880eb092e1db400983728fa3131c34b47aba3ae17ca220d299243e11021d6d0bb21d20eb4009813c8f5317ac22b8dc520ed1dde20e839880db360c0364373884a0dca378c6891b6516a66788cef0cc5165e056885e870310cc7c8437789a23fc215ac7ad032f184c7a6901b070e065c0f5ce130d19065e3468085251a032c15a828481bf00342cb91d5033d01c631180ad00e23fa43098409203501de29a87771a1501c636e80ad0a6a07ac5f08e251b6e36841c085a9036e01dc1158219032e01c486b80df08a21fe42f5810280ef01dc1bb45a99c4a0e0429a8da102521af2038c071103a16a236ec6dd012e30ba36ec1f50db91bb6378802683e7160c37681f28ceb427c84d451f8f5617ca13acf8d1aa23e2413a8ebe8833147c20c46698c32186c08f42578c56095c70b408d811a1ea2288c5110a89199e2108ebe8ca715d46c645d198fa08ba2bac92d13e514ee010868d08d3384c04280cd20de194a11bcdd51cd63482110c223030d0866116822b0069074e62f88748343084c67b40fb81f644020b0c41f03420d2c6404141964a3752050c1150c86402c050413580be01640e540a1822a028409882370af60504266864f0f3a1dac6da813503a605841b1822082c314cc25884690c3a19d412581610365074e05081310a6603740e98e6f001a0d6a0a0c1411b6a14cc65b82190aea04d40ca866f0ba6092c2e8866701c21b3c91342378af608c40c389a2844316146f78223030e087611489548143402c812821d18ee14cc2bd8da1022a088405088270d1a05ec6fd42218c4a00cc6ae824b0442494480985d10b6108860068c2f046e088210ec5330c4a) (ReplayFast.packedGroup 6 0x346a007c031005200bc3d0800f0022405439e807900f605cc061407b89160b740178d79083101e600e8029005e0e540cb84168023122c0a882dd003a00a4017864509ee1f9c008807905861dcc4c889fb02d6161c1d38ac70a9224ea03cc151005200bc00e81c305ba01e4922918080f300440a8864509ee319c1f580790c46161c5d083a3033d01e6017801d046600460a8864509ee319c1f5848b0fce00a4017801d0386003c01887a108260c540b580f30022032c20e80f3079e054416e8105005e12d43b981db0662268c7758f111cea02940df80ed1c5a0a943fd807b00f1003e007841b862a227a052c2890b560294352433183b60cc2065c2511ae2032c15180af0512268a061c031003a030c385400f8446003c209441985aa491a209c2dd02a200c400e802f00521e843228c67248e0ef4061400f85ba00bc01480310916007427b8ce502e2188c0cf82d5001d0e5631183950b0e104a1b0c57106c11046038889e881713dc94140a3814603e429b84e907e50df61c7837d0d8a188c1de856f06a61ca212cc3b918ce09642654295841e0a521fbc2a91cae0a0a1f7cc790bf21272057c283015d07ce114836f05ce1be437d86d903e504e616c86390dfe1b4488582f50b3611c409c8cda87cb106c026c04d08d10ec60808344872308f41f242878b420d0a0d8c1b1050e12040afc1b1050e057c44f4287850e229c14384d311490a1e0d884cd1a2106c658681b109ae096a0d8c1b1022a13341c88bfd10aa27a4477828709710e462708a8307222ffc1d8439189c22a0c0d88115009613346018a470c961e744f588f10eaa14cc25c81311a2607d448a847117ea06cc7ee8bac850f12142418219072106c626681b1062a0fbc1d88533050e12e21f7c131076322ac26b88a6836306c4098889e83633f3426681b112020ec20d8ca6d099a135c31688bf169a06c41b1912287632d2426b8b34874f406c3118ba10c8a11ac01a861d1bc10e8e32e90dd237d0e4679b813a870f14d40d980751c2649043b884f91a5505060a0900286d718b43dc429186d20a421b3c6bb08d90d5e088885286a715dc591434da28e1ba219ed0e52326113c00640c78cba1eda060c0c701810cce24489e4861f0c547c743078cba14ec1a942f7a2520e72176c37d1ba906364c7818d07610abe25086bc84b726bc5388c5f04b60bb2143c1f5066606ca13cc4f71119096e56b8ad523fe2b6a117c25b055e2b5c1178a0b115626bc5388071062a0a1a117c2e9045e2b641578ad704b609e449e42af845e096c01388aa84b72b44157822f15b222ac12d812114e207d467989ae84b72b6c8cf879d04b6323a157c2af05db08bc56c42af95a22a1454b836b15b6467c3ce876b04b6161213cca710c8e09e45698a0b1b5a1e748c689af055e2a143d1868111561b7454b8adb0e0a2b52157d203197237545538ab7161a25b2143ca97150a117c7c6427994e20a1c13c8ad6850f2b64505823d135e22ac70b82c90f361c343cf427995b22c3c505425b845224f2117ca7103cb0c6c2c9865483b308f47a481c59cae0aba072c5c522b900ee0728d3b007506be648813a835308c433640198c46148c00c410b8056006c7a540eb83ca32b206fc027113d0326208858a80f73ad475b825b1cb5006600c80df0352042c075801901be09e48e082ed0c46032406e81db03b2318c0068aeb0bd641dc8018dd5038a198c41286430ab606bc592873700f5071602588b4835f0644708817e821703ac00c80df04f247040d480dd03b600340858113835e17aa085c2790c46400c6ea86a10c7648146e281c5045a31ac27e82f70fc503ae00c81130bd60064900822f04f2042c0ea81af0fee400c0758191240a22d2075c019021606bc13c91c101be48042d0800d050e400c6ea862318f6156c953841720c2054c2ce80ea850f188c673422f845e14bc87f8a51116d08be13c801901be47040d481db001a31ea0d4d2010af9044e26485f2821b32fc2f740198a7a09e48e080df021a41dc3208dd50ade400c29f82790afa17cc07e8101035213bc82f8da5144e0062086c53d0a7e2d8206fd0ff04f24704311802b012a006c014802d0122031418384f1045e02140138113050e037c33188250ab60e6c6ea87cf1c6629440868840822709e418384f1045e044c5ec90e1016e17b2089c027018a025426a8112845f17ac01184ef016d044e00d802b045e044c3e7430781a6033c2a7427985da296c6e0852d0c4609e427891c70bd61ea4250910908ae19441e285df1c82400c6ea81c523aa0bdc183841724fe1b2a13cc8010a5a188c18790030a46198c30981970b1a257413c430f8c46148c205914f0be50c1e0cb8c7a85db188c2ae874b0be6025c41a866285ab188c670429da2323bb42cc427d933e245a13dd11313e909e621c9239074d09a629a859684a728f42308a6482b745541c8914702b5074618a81d0848318b43dc83fb2041084e2e19162838b15bc80d8a5d1a4106a66ea90030ade182c06f8b250f550636120898e82874854665411f829e047c0a186450e6e0c3a0a1c0971f12024475f90db1f1a1084403411f81e6008c25a83cf041e047c2c883bd19c60ba4393818d0126025404880971d7e3a3c7ad8f891f0a3c240729269088e1c7c898900702863bd41838f790337071413c418d8c46)) (q (ReplayFast.packedGroup 6 0x3d3409d40f181ea03c207fc37d1ba903d618a81d10c9e192c315919f0c8e2de40fc8c2681e3467c53e40c383f62bac0d980bf0ba102ce31184e48123405477d82de8117022c14940178116005a03fc08b1a2901a60458d328027004c6fa400b839a096a003d0030ade001c1d9806f1f0a0d4c005806907e9001e84f90f11f123e341e7857b000e0fa41f68f7f1d1e0d2c20f80f11ff1001e003800b213e43c47c48f8d1bf6190c2b786230b4e35ec32c807f0ec20244333884480ff37542c883eb1d1e0f3c00585a71e920ba40038f8d01e2091479d838b071e3e3c32c83bd076e0eec6fd856f00fe00642e9808704e23d947ad80b304923afc86386f080ff3e3c32c8dfb0c8615bc3118d7b00fe3d944e587e1010e1c740a991a280ff1d042ed400b800e15bc32185ad0f9a19bc12683b7213e43c46ea83e907d615bc2d68dfb0c4619641fc838f0e4a03d435c811917ad001e003917d01fd001e003856f01860d4c1d98f85001601a60378e8f1f1a01a47c484510ce901a6078844300d20f3c2c892690e361c7c8989157200e01fc39b82ad0606024c7ad8f7903363c2203fcdfb0572041435c809100fe3afa082c2e9020a046408e8ef50d663c22003c11f01fe16fc84f83bb076e169c7a48f8d03620f3c2bd82e91f1e0fa41f68f7f1d1e105401f80f11f1205841a5841f0c9e0dd43d187150d821a048488693000e179a07fc56f0f9a06c47c783e9203503ee1b7822903e617ec2fe8583217a1272079cd0307ed033622b921c8197121c16a40b58abe1b5a032c19711b901165e48baf17521d0c5dd401b949a304c6e689828027005466f40059c26004c06680e301fe3e34032801b02e2055c78b8ef51f1e154c75f81bf1072413c00280450d923dfc5ac869f096a04f200dc01300ca03fc78b8e13016a3bd400d8180816b3e340b28f8f0aa61e3c3e88f7f07ba09d2032cf8500263e3422180ff1e2e038c70980651f1e154c1eb80b502ae3bd425b81bf075a42c205acf170aa63afc76c8e7f0d361afc05a4065802603fc78b81651dea006e0df80ca802702140278ed924663dfc0c88f3b0042006c00f80f300ca004c7c28791098e12f41978d73043e3bd40c08f8f0b22460c03581070d9e07dc7a4876d05162c2410386ad04523a6a032c08b010a013c76c92331efe064479d80370042006c00f80f300263e141e284c7097a0cbc10f8ef51f1e460c0358065020e125c3b688e51e92233c356820706ca19aa079c4531f0a004e7c6808b24663dfc1a48069010a013c76c81911e7600dc7098ebf084a168c1e886991266004c3898f8f06ea059477a8225020e19ca065ce1302e23afc6a88694818f00e445640c39e9e04ea058c1fb0a5e06d40ea90d4814b02b42eb408b8162022c8cf8832811f06c4327408b81161e74061881e8117188c3ce87550116023c28b80a51029030e8458c57105102c63fe80b1105e20548b485050a1a0c6c73d80c30eae1c44405880f10060ddc6e288228187022c04785191f9e2122058c82f0c42029679987be81470ca4572407b809629ea03cd1eb0511016611388c0804b13a43cc800f08fe40dc1c68025132e39645c98caf238201646d88079043e1b1c44f807b198a440407d844c80f70a2405881ab089901e61da83610e720a24051868680b301641de83b9076a11fc1c68799206e21c42748025172632bc8e0812b001e10fc03c91690592177403d80a501860b2c3e240c38cda045410c88ac814b003c5748c3d024e251a03dc4e9004a2f745c9407988fe0e343cc903710e20094007843f00b20ef42748caf2382012c6ce831d15d20b2c4b58dcd1475016623f838d0f3240dc43884e9004a2e4c65791c1001e0fcc0b4816f0d4e02e41a0804b05962c72012d03709d21e64012866d00b245a445a4059a06e227a012c025071611fc1c686250ef618f481b800f071600c645a8115115900962748799001e11fc30586130c2e197432f84ad1cb2452400687c320de40dc01880b103b60092018c65d2292003405c80c6801f003c02a80311b1e13b4229805900f20f0403d865d249624ec92b81db09ce101c3ee8a5a80f7363c1e0864508fe189410a8d831322082410f40799b1e114c3128ead078e197c71d40599b1e114c276814f001e0154018864508fe18943cc826d076a15e4309865d0cbe19f492580790959003e66c9037001e19b403d80591b2e199418a88c880f7003c2769037029e00c4322847f0c4a328c25581330cbe365c43983331ada1e8202cc00f1b1e114c276814f00aa00c423f8779218a3a541a787a1006a0cbc0a5805900a61dcc144869d02fd003e276814f08fe1e640f887850726365c02a80310c8a11fc25384cb069e114c197839d001e197433e924b0e420a0c155893b03b6101a007c47f0c4a380c2ea8751001d015601880551c0601ec0a784ed13a901ee03d803100aa380c2b9847f0c8a32541c584e90fe627040ac91df019e17fa03dc03100aa380c2b9847f08310156276865f225e184c46b81970cba00c423f8625172212ac8a4800d00aa01b417e83c30cfa01e649d8b1b218101b60cf90670109015632f8eac8063186c018901b206e00c416e82db0c2e191423f862503e22ce403680548063185c412807905b60b7403d8031006901ee0678d9911bd01e616d813480630d3c6c740118cf6) (q (ReplayFast.packedGroup 6 0x176472885b7105500ae000802b016e1fac3f787e90b923942015c02b022619c488483468027055c0b18012805700ac00086230c421894019804d058a08c404f802d191609dc6c6803d0aea09ec01c8df912e2358c26f8d6b0f5e0baa04fc04d09ee188c0008231047e00ac738859f037607bc6458e4504ee392c15f8d6a80cb188c11886210ca5013600089a2806718240158773054a412c18a90c280570004015804d0546094400f803309ee188c312802d073e387464587cb07aa38ba015c2a30c02181c1d48101003e00ac0428255059e053c82b87e701450136151800104aa04ac304924d0fb21cb2016c02d00ca349c533402d80ca00b48468a66805b027c02688d3005a019204fc0651cf62c14026c8a1013e01344d280db14ce07d43fa40db8632019204fc04d00ca164454785cd15160e0418b8621160e036c79980f4809b164404f84330b9a0374026867881bb01948658065244a037404f8a8b151e03ac07a835b020a2d9c5b28b630ad211d40f49082820b01948b484cd0b2217345458a8f020a2e245cc84c2820b2a2c2b4875916fe1c5c49940f5960e2bfc3ac8af881d747c403240dd813e2a2c54780650c4228b406d8a250eb23ccc514409f80ca26948f880eb14522a3c06e85c90b2201dc543856501e618c46ef8b0b07fa027c8658a2481d72a3c06e8933047a0a7206ec0650b2226944998077150e03cc8f88a2d170208f41f2835b16e611d422440db95162a3c4d2807104d22a1a067c59103b101960678a8d00ca0454047879d0ed62e6c2488d9e819f01941d78a8c80cb2a244508a8d00ca2694543807114ce317c5458a8f233e1e8c340800b22ed019654388a1151200645458a67151a07ec3b38a8e80af0ad48db888f22ce015c03240c58aaa03143dd40cd89be0412065c25b14e629ac2468a6881931eec7e78bd0818b116c39540bba1122282059c27f030d024e00288bc812332dc28182f706a101ee01c89b080ef47d4011807700f618ec379407b80ee008c81582370de501de18d87a8805b47c42a240298ae20c1410c8035026a163a011c30518be008c01480cf01b603740ed802d0a8642cc006903100f6188c23587730ade0942016cc5f0032151401691f1113d00b600c85450052033c03b8c5f113d00a600c80290ce21532014c023003200a42b78b450a961974065402980460c1462f802d18be01ec18280290046317c25980908053317c0118305005200b631e8d9d0caa0c0425f8cb5005a0c4a014c305060200a462f802301231dcc016d1c5021900a662f80ba8047186c064901b0b1618741828c5f003202440498029005a025c06280cf01a2034c09382df0a961b9c0078a610a520e6c64b8357023e008c17c8e96812303ac06680190a8a217430d858b2036184430b8c5f012203d491980b30342337403b889e816700640c2817d094e02cc8f8850e81eb186c3be8111022e1c8a048c61118be024482987370639024630d901b0c22185c311923301ea0c6481585052066024207ac61b0192317c00c8077063a0be43628a2701e903ae62f903101d60c7439b80de81d740c430d80c92036162c30b830518be00640998027027a0b7c15784c5026e053c6c081410612076c8e280ea828301bc0be82030f8e192209ec2dd00f504ce27b877d004605240888182819b006406685ea824f033c069854c8177340c18e804b1e922ba405d8a1481d748ec07540f58a1e3a2a061c08f140102ee11e895880ef197403b86a308f900260938009028e049c05d80f50012023c3ce918d0f4a14d40388623023a26944d489ab23a2405c4dd812106c61bbc2c780c3045d03d605d8009024e188c047879d231a1e9409d80f514fe2a4454991d1024229a40fa8aa30dde08bc57581a5233a226a07ac08f0f3a1bdc09d822301760024093856f0c864634323814105ce03d4013813281eb023c31187a50e1203d430b8e6515d608ba07ac13d0242023c3ce813b0f4a1c248c680f514ce39940fa8315045e27e402b8dbe81eb188c8ad8369102226ac24c80f5045605744bf413d811e1e8c340813c8283023c3ce80bb0012049c3d18681231a191c2fe802702660b8c24d813d95022acc3828aac82672abc55f915b151502ee0048127011e1e748c68133114622944508369017504ce0048127011e1e9443a8197114a228445387ad045e1bbc45b40bb914a228480c88a6801302ec43a856f035e04cc11580090cbe31a2099c08f0f3a1d548a388111056205c6dd8806801315bc0d7822b0176088c321808f0f3a1bdc35481330c2e1974004808f03621e8c852886504c608e4047879b114e22a425d88b6817714cc3238127027a009c038856f035e08ac047879d0dee088c32187a30d0242940a0814b0d5204cc00480bb056e05441328944817715bc0f590c1050a02ec006922f098104ce2b786230c862d7c099861e82a3023c3d18681056e17a40de800a82972014403810b105a117c15b85e8828314cc42c8281026504f609385f48267187416b8dcb0961049e093800702570c544d14127811e1e742b7918d2406406c1b181b1024e204480b880c824f06c432181410d1a15bc80d836305da03d4901808f0f3a001c311918d0e3a11c418a849914d5047620889a281e319743d6408f811e03c48cf9037116d046626e8a6a820b138455340f5845a) (ReplayFast.packedGroup 6 0x3942010c0010c46188411c802b1ae2322c6ed8e4500423634141825f0aea24ac49389250bc6095a010c0010c46083c010402b991600ac19b804300d2188c4d182310b2244542df8e451c5e01946c68443030e097c01e827b083a0a6c0308764805701a431185a71916391472880630bc6251412f8df91b1a0d7c026829523aa00ac70e8cc11c1601ac68d40439916010c717406b884a071c045404380d216440008e45066e00b41fa804d05123634347803d008638f42e5924280d300046ed404d80be0512021c25f0fad00fe6c680011bb6188c31082891982268c2ba85bb083a03a2019c6211b821ffc33687ce80570004311820f05fe0aa4010c5ab0461000e4bb836f12d500060008003007e0084421803300550086019800100061814300804322b2322c0108ff2808700fc019800100060f2c015ce2f1916384c348802a807f00cc000802d000600fc6458101251a021470e8021079238bc1e992b11c9500fe01980010c0a18042d6911519160404042802100d500ce0018001007e1a5c33080430066356a021c003000200fc34b8073005a188c310862507320f8428785511c7a39142208e1c807f38bc000802d07b23912019d2ad086900ae01686610c4618947228c8b07a238741cc873d051e014c1bd4001847e0002008c6c3156900061e78001020203f464587331981000601580110066019400082c1007e02542ed9114807f004403282c1070600cc01f825508ae445201fc01100ca000401986050c0216bc04a402b8022010c30286010c42019400082d30e9e0a9c1b9804c80230f3c0018661007e0ba41c18df9005605ec0bc817302ce322c6b580110b5100fe019803f00961984290403f800600fc1b183f525620fc201fc0690c4a188c08a86c308de19343ce918d007e050c55c40698c4a188c08a8aa8807f18943118aa7202e2ff2019c3cf000600cc0d88df91c9605e41f683e902ce35ac6458e1d1a3600fc0df80d8806718840198001137100ce229803300ca0b042ed8e510c42017657b8af30b862bba019c62114f500ae0af8e4a80270cec19c8ca88007000c1c18032800701a40158605047e004c623916f0006343c1a382a72425000e3118013046201fc019802b096a1884312805d1b1a15d413e85bb007218a48cf89e10f36025c7ec83cf077a33240eb903f1cba13748cb912506420c8c2228e2b0006321a04bc02d09be392a02ec4f7013a00b2009c02b00ba025c25a860704da13dc009409780ba043c02e8033047e00ac3038cb10dad017604b8033058e0b0411f80690056188404f86d7029a14fc722828d01520f0402e866104e502a601686050c0202a204fc02d0056181430080b4812f00cc11f802b0c0a180404b802d013e1b5c05ac3c3015316bc0c58336813f37e401686250a7e0334725817b013b12f419b4097806602740c3823f00d200e403f8623012e0aa421b8a511206170c482409d806601fc034802b056e18148e692130b7e00e4311915d15bd01fe019807f0072188c5714097806600ac30286010c0e32c405a407f8c422bda034cdf9000200cc166823f058a18140158b4501c205340dd8623046212d433086250c0e0cd419d853f196200b403f80cd1b1a346c7258d6b1c1609f413d81d702da05ec19084590b52322c08380ed00d101fe000806480bb00b401583c30c46189435784bd07c201740bf403382aa00cc021cb510edd00ce3048033054a0a8c3b9403385d200ac25a86230c0e00cc00084f523b608c481682cf17b20d1c071814f05de09b4016807f189a318462e8c551906010c0eb81bf08ba27f404e407f806600048168bd909ea0d1c303802b029e09b403f802d23b60ba433080971aca0f8c6b4817309f621da04bc607005609b401686230462476c25a8625012e361c6508cfb07c60f7c0e48d8b1afe1ad40b9839922ae334420e8850812f181c015826d005a40b41778bd909ea188c30086210c4a15d406684650da604bc0b98e4309960f7c3a68e1880ff00b431182310c4a37c46388d7707be0f646f28de908ca0e641a780a88067040c174802b096a0b4c3fd87bd01c600cc04b802d1ad6391419b8df90b4e0bec17f8e511c16346c222829f00fd025e30380968067181c0198097877a102a019c6230c4a00b47228cc119160f7c1af8e1d04ee1ddc3c0402b805600cc04ac6210866013661e8e50806700ac31184331ca200cc8ec8d8d009a0254114818c812b025c2e485c1187501362198e510c46013405b8c30809b47646c682670c4a10cc7288b03056e198408a808f0f3a1dac845821b1bde1f2460c8363013e0fec150843a806700ac31284331ca22c0c01982b70c46371c0268095186230fc314919f13ee1e7406b8bbf121610dc41e8e24812b188c04a80b7954a30ca04ac62516060454047879d0ed61f2404f80950b6a0454047879d0ed615fc1118def06c6422c2de9136813f2f0c8dd8bc0812b1f7c486404d8c4601342e485c118760454047879d0ed643f44a2404d8c56371c3118097022a1594047879d0ed6027c05b80950a82013205bc11505d2371c1518dab0b12082a04ac0e1012a03f4660409f8a86013204ac29901c2038c3a38d08809b188c04b804d08ea025204bc3ff186d025631581150aca023c3cd867705c23f92026cc1d0b8a306a019c095012e03440698dc71c7a)))) (q (q (ReplayFast.packedGroup 6 0xb2000c65d0a4a000203fd1ff15c501f62f1907e80030004168407b80020d5203cc0011e6501ce0008fe880df0004563406b8002216a034c00115d5016e000821480a722dc88c88ae806300c44be850080631e64663801b23ca01a4029805b0061014e8f288b480634794029803080d30e141b340618a2a454c2ab405b84b60904453405380a61e641c285030a620782029c001070a140c65785311cee0dfc255861d0c321854307824b06ba10d2027c04f00b6014434880531d3a02140348061113d01a6323844d0639018674e8d7c80b700cc1a6802d00c2016c270825a80cb0004331405b8002014c02d80610d1a01940d18fc480cb010c0168b210f8223fa030c4810095016e016805b09fe0f8202dc02d00b613b41f0405b8a8a00b4661835102e6261a029c001009614cc47481eb0cc5013e019813b0a1200cc09d804f00e2010c01680530b660334327879d1352463424c85f7135e41544db40538002012c57581fb0a46182c309801b0b1a0d8c2048053086233e400687311cd60acc05c8b03027e16c2029c4df0d062d1a027c03302761424019802d00a6137c021858f06c6013c327879d231a470c00d805b1166193c3d18681115602ec2e188b680b703c409d4053805a00cc09d8053019a0ad443e4053808623ac019802d0086013c476813b0426118c55382b51351013e09d89111226221415a91ab11f90136293801a808700cc0218647004e21d2021c0330c8e317c06f4033822a00cc539403fa086026a019c07b006600e4484802d007e00cc0214047a016006a021c4e120861e6c7ec80390db639742df8c5b120900fe01f8033007700e447c4033807e00ec0c380330e7240dc09880910a8900ce01f803b0732191c016803307c2030425e850e807700040fa8cf300761a347f4403f818e00fc02081fb008604844fc80b3042e459a021c0c7007e467c3ce86f7008200e45068221219d0106000852f03f602947f480ad12ae0e8405f8233039500fe01c8ae2807b0b24214403b82de013c0b483b1010900ce709802d00960454002816302de05d40bd80330076137c06685d711c900ce002817b02ea05bc0b1804b1c2623a401981b100773b247818ee71e4e01040df86948067384c73c8b390cda014c9468cc4803729bc021803f006645a4266803d115200b400d8d231cf647dc5538bcb063e11742338ace803700ec00d80331cf625ec021803f007a00b414889808077010c01f8033007600f40168a4b1cf60a44522401b803600cc01d8e7b063637140678aba803700fc01e802d06d2124c20e8033115200ec8ad874503ea0c6c3408345056e011c1cc804d0592371411881c50036248479c404d808600fc01e802d1efa117422f8c10808f00fc019803b007a00b403b8dc5038a3d2411e8f47182d010e0198d01115100fe01f8a95006622a401d803d03ea0c6c8fb838701121ec40d38956807f00cc45481f506361fd44d6403d806608ec01991b3006600f43728acf166229ac319803f1676133c0218a3f057a1ed41b1850d0e22077c1f84043806601dc5a18acf0b862d0201fc033115244143059224807b00cc8d9803f007a287c01988a90a1a414c35089530c1e2cfc74181e7089100fe31f8032807b00cc8d98b3c807747d40194037a3fa47e2019ca6f159a2b3c01b90ad15962b340198039135a0f9c4544037806e2b340198039011e1e743b588a90076061c1118d9f183630545db80a101ae2f5201dc9ad159a00cc01c808f0f3a422c3b58acf0c5222a405e8ac8806f2b340198acf115226b45648039011e1e743b58d9f04d20882019cac5135a2b345678033115200dc00081fb15d61d9c47a4037915201c454a825b159a2b3c8cf87a30d0200cc8bc8ac88067317c565402b86da00b2010d09f005900568a48a2e800300846fc81750cc200f4266816f0ac200ac00085ef007a198431086251ca2376c72285a90bc6005425a826a805700846fc802b0c4608c402889fb02de000403c816301f2360c0ba806f0066180430485a1062600fa015cdf9004205ec01b80330056008431186210c4a392c01d83eb1b1a387424b8378807700dc7258015024237e4010866102ea058c0238561184100ce01080010076123c019403ba5420082019c0211c2600846fc816f006600ac33081b90c42221a019cdf902ea0082015cdf9004205d422b80010076042c019802a807700dc090803b007e37e418a80210106058c2df8a5108ae180430485a106260ac407081d524ea232a01fc021010637e40b1817b00021884746875d050d00ee01b802d007600f66fc802102f6392a01dc4d9002900de6fc80210cc205bc2d4402b8cc2180c0c74021804200042f940218002376c01d80370056008401e8c8b1c8a000433f835f0002188c11885ab040a164403e8689218e090c6d5403b804201a4645825d1b5500de000803f0422479c4fd805f006e375c6368cab0076374201bc037007e08444fd805f23ce0084645825d1b4632946cd803b884a0f7c7164037807e479c10889fb00be016c01b8c8b0cc210f43118625008632ec70a8795079e00ea021ce1d033a1a2c8ab85a3198100fe0008ddb007b322c0108dab0056008413b8d8d007a164494d86d5218e455c3448547079e0cdc722803f033a4aba015c021191636ac72280011bb609744a285e30866) (ReplayFast.packedGroup 6 0x1c1452489bc806700cc0088071006a07ec3b389b4806b467c3cd8fd922d6271a019c011003201c44db4031802200644db402f95fa0322012c5250cba31ec008401589c206c4012802c8023004400088ac8023000456e8011000201fc56f4011800229cc0008011008226c2008c03100220f9c01740118c8e00040258015059200d400880330686085c57140358096000401f879b1fb200f40008ae2806300044d8402f800229ca007c001127e2194017800f006a00c426e8936806300ec4a2864f0f363f6401889488077003c32787a50e12399449a403597fe00bc0078647005a013c270808f0f4a1c243ea89350dda39944a24031926200f448c402f80e22462007c93112322194020825a80030454047879d0ed60004007802f0cd9003e018861506b6003a018c115000200ec336800f026200d40078001007619b4018808f0f3a1dac93b83631bde087201dc031011e1e743b5800f044616141b18e69113d00d6047879d0ed616141b1800f1b3e00c46478a1d118900c6047879d0ed6003c0008187044616141b1803124ee04846474031811e1e743b58001030e00be111833e802b000c1ad400f822a023c3ce876b231a003c0178015000229a200ac00f011e1e748c6876b002a00be1f782e5072d005600081870002023c3ce876b04461832007c00f00022a42007c08f0f461a040078aaf002a22945358041154e2acc8bc8aac801f023c3ce876b005e088c6cf800f14ed00be007808f0f3a4634017802d0062006c38c8a6a8063000403c866c805f0004336884f0002003c2bd80ca801f00040c3800f002a0b240cc88a4801f088c000808f0f3a42841b7876b0c190006000802d022a023c3ce802f001e00c455e9037006a2ab41b690a0806322c4007c115011e1e748458567002a1dac6cf82231bde0d8c2de8001005a37cc01788a5001e229a017c115011e1e748c68001005a3dac017876b007604842018aad006a00c41a8403b822a023c3ce918d000200b47b5862d005e422c3b58015191e00d405e900b114900be08a808f0f3a00bc0908c8f0452005401d800f127201140178121022a023c3ce8567191e006c3cd862d08f60142022c115011e1e740178121006a323a017c115011e1e743b5802f045201140178229007606b44a185670452045400a800f127211c408a808f0f3618b4028c2e10ced00be00a8115011e1e7401d83cd0a6202b40288b8f087a00bc1b181cb04464282028c0ad0a621dac0908c8f087a0d8c6f78034808b0d8c6f7894280770454047879d231a0004016801b0e32422c3b58015155a2acc31480bd11490006022803b008a015c0008115011e1e743b58050807700ec02bc001022a023c3d18015080222c2022c1150002023c3ce876b008a015c84088b080af000408a808f0f3a1dac00a857b10de367c21782f280a3367c462404580020454047879d0ed625141148d9f122100ee87b8001802a14d4056800119e606dc19e806480630d8c8504001802a00c408a808f0f3a02b48c6857b0242323c1118001010a01ca000c1f703ea000453691d114d500d61148942802b00d400a403980f2006a01ac9a30072023c3ce876b2502367a00fc07910e900564d18039062a0cac2bd82311e75004e535836f14d1000601a8013000200cc0a78645002a077400f81fd03de014402280590672015c88383db2436046c13691df0d56157c0168a610d6e32b401d4057867207bc009800100660c3c1258303029e19140668057005a034c1e1845704b202041f9820103060e2403d4059829e460406a8f8f08a6015a028c3291c69011627b802d099a0004019801503ba023c3ce900f154e377447c40358066005420d40138026007e00a889e80270114019814f002a0c540fe8035003e0b6c82580131ae20c9c0578288806b00cc18a8045011e1e94384814f002a077401a805900a231d402f88ab099a13dc2ac894f0059016618a866d015612cc144833914ad00d60198315006a0b74923403583de07f4019831500b201140a78645002a00d424482330cda103c25991df14ae13dc051802d077e024a02ccdb5008b0004019808f0f4a1c2400a81dd10fa21fc26e855680770334807887e800300cc0a78645002a13b4007847f039e477c6cc8001046a07043364033802a00cc0ff80588067005401d8033004a00c40d4403b802a089c02c803b03ba23944848629232d00560fa9037008a046400a4057899a033401680f71b5101160fb825a802b0774807400d86d200b2001c0410cba000c0fa806c800701ac0fa8085015a015c0fa865f000606cc0b78341017201ac0fa8085015a184c709858b0cbe000c0d9816f06820c7c8d981711a62055c09080410cba182c30a81ed016637dc8ef8ae11562011407d8086800701ac0fa8085015a0b043098615208e419402b8e1323660aec2c5800d062a35e475180031bcd003632e911d068200340bd8014810b197c0e580bf036901ae32f81f500d607d432e804100db06641a187c3127501ae13f919d0369015e32e91c1113101060fd852f1a02277c5948057008201b42028033062a226c0f680b300d501b602b8b2913be01041cc852f1c3e019202bcb29005a277c0fd852f18f601c48db80b100ae029c709806d0a760e6c2a485c709e61e42036c31500d9000e111818715c208a4001408389a2)) (q (ReplayFast.packedGroup 6 0x13e0058a76809b002c462404980162882023c00b16b901160058b568087002c5014041801629ca01fc00b14f100f60058a748067388400040318a1a0002017c00b1261009e0058a6c804b14140004023a0620002010c00b0659007e11d8000803b00040058cea803347d400040159ae60002008c00b113d003e535800b83ca0002004c043009a0192003cdc50001001602b80490a561442001c65b0003009c0298001008e000402b85108003008c00180070242009c01280410062096c00c800f0042007c0fa8cf3002a016473284c30ebe00bc8c6901721ea0d8c6ea80008007002400381210062009c0128041001e07d4679801500b2000c000804f06de373c66782b70132270c144801d1989000e0188025004e01040038121001e07d46798059002a049409180190016096c00482e3000a004431a84b5004e000c0188033007a00bc2e2823d19261c5c3c5856b0ada1c0c00b4033804e07d4018804b001a015400d81b9013210b437087631cc90016013831504f200141374007801200c42f08027004a0104007825b0032001c00f80331435001e01280310032003c02e803f000203ec00a8269000d00fe00580270082096c001803100e2005402c803f007a012c0068637093e01143a482d70df901760128031004e010400c800b04b6003c001804f00e2005402c8787005e00f4025800d164e127a02cc25b08c20052028c0510e89011602282d480af40dc275802280ab46d426183631baa00ba029c0250082008a028c6e1084d013e1148000805b118c016404b89b600b200dc52900350126292801a808b121c00d40438cba006a01dc639205d00c601d8030807f1e1c017403d81fe32e201dc02718be009201ac45d005900060008ae08067000402e403180022bca017c00115d1009e0008a7a804b00044dc4023800222d2010c001166d007e0008ac08033000457b401580022a82008c0011429003e0008ab08017000441840098002251a003caef000300440008007001615bc00481af00aa105c6c9800f1baa480c3d5868d0989003e00c80010022002c003800900aa023c3cd8fd904b626ec72e85bf22fa00b427086db136d002e00080250022000400580230c8e003c34286ec801f006c00380110002002c2e78019011e1e7412d85330f4a1c243cd8fd90eaa007c64c8021045601c400a800f064a1cbc23d8d2f06d607741d28061039a0fec39d812d032a12a422a40219376397489a89b4803f006c00380110002002c00c808f0f3a1d540c4903902b6003e007805500ce26ca007cabf158647fc55e400b800e023c3cd8fd900a622c2003c0110002013c00380230fb6064a003c0110002480c02740018032096c008801900460004003800b001e007c8cf879b1fb245ac008801900460004003800b003e467c3ce8755231a003c8018c5f004232e484f82ed1baa06c41b180270062006c5fc802e806314a435190750431009e47988ea8043004400c80230002001c005801f18be008403888b2804300b454f919f0f4a1c24185401f98be2bd400f8cb9213e37540d883630c9e1e743d2918d0e123994123401f8c8e00b45bc8463203a3f52007c00f18be298c32587a50e1222c4576825b00e200ca007c1b119724272005c9b51376002c00380190022467c2e187a30d02096c8bc90890042269a005c9bb136e004400c80070002010c00f919f0f363f6472e85bf22fa1512003c0071366001c005801100e222ba003c00b0002008c008800f004e317c03888b3000e22c2005c0010032008c007800b18be26cc013c9b501861e8c37189bb09462672005c0c30f4a1c243d1868104b600d426e80310016009a018c0311425002e3d18681001618bc54e403181861e9438487a30d021b8c013803115da00ce7328a9c8063002c2518af4804f2b9c7328a9a801747fc5978253049d001e8ff8b2f1139000600088b7004e000445991ff116100060118315000206c40088019019a047c01640018032009c04787a30d021b8c3ce918d00460044007800b0036001c01d89a9006626ec8e18049011e1e748c691c308ea1e94384879b1fb21d54000825b0062144c892841f22d6031201dc4330036023c3d2870900e2096c018803d056e00ec55191e903ba0d1201ec08f0f461a0475385e71546171454d40078022001c016801b0032023c3ce918d002200f412d86db156626ec1888071154500f601380190063096c57a8031155d002e00c8027002200f42b78009000e01bc01f800b1f1900fe0088071061900f601e89b7137647fc4da403d811e1e6c7ec807104b600f45768af522322b9a01ec08f08661e94384803b1cca2a8a01dcf910b8a44f201acaaf15662c0c2f291ff155500ce8c689a9093617e42fb89bb136e26cc07285c50bca01f462c40278022008c00c81d318be191c01380790eb6006c12d89b5135226ec60089a680631374047879b1fb21e743aa918d05d240d48d08e5d02123532011c0310022008c4d14031803200444d18a79113e01c4025808f0f461a0412d8a6914fa45e453b40198062006445b8019008229f2018c9bb003300440188019116622c41d5889f0063004400c803300620104427802d14f2010453b919f0f461a043828a68806300d40188b29138d00c68ff8030806b00cc018919f0f363f643d186810c5200b44da91bb19ae) (q (ReplayFast.packedGroup 5 0x1741148d4480270014007802b00ca014c03785eb007216fc2064007800a0104007802b0002001c0368065010a1334029806f007201448e14007800a0104007802b000d003600c80148003006400b801b0002004c0088049047a16440068039109e007c288400d800a003c01c80f307ca01a4039805500ae003402580352369005600a83068037004400988ac8003004c0058001127d005e00980111361004e002800f002600640214013802600c400d89490aca112411e8473002e16043b4802700fa04e200bc44908e611dc23c823d045218e416c856506e212548678d3d191e1bd403186df0e021dd4130803b05e20bd400b8c4b0e6a03bc5ac81c7041a112c046401b8026159400f801b08e6009a00dc01f005a18e416c87930f6628fc013401380460b6403a40118002002e00e803f005200640088093005e096c021800b0af6013c03b8d03007a118411e8f5280170244014803f0032088c021802f0082002c1c8803c80170014017803f012200a400c8021003a006c020873900860c8c0078013004a019c6a3800b01f6020c3cb8f1a804b024c0488025007d006e0028019008600bc0078089012600440f1803d0026013c39c805b0036255a02dc0050082351c033836f1f25013e038804e8037001470680410312003c11187070a3a353402d801b0efd013e002822d0032375404a834f00660e6a014c03f012600a40488011010e09a40274087800a00a4007809100ce0224027809d0f12118412d408384b608a458040298052024a03bc04100ee019a014c011012e024402090030b1610cc02780290b8604a47a082e51dd1001e00380238046009a012c01100ee013c1348040800b00940028cd300fd01d6015856501060a5a016c5c50b7e17ac01f400381ce000a00ac0870005004e00181790109001e2678006800702640014007a07a405a001c0030062026c0098007002a067c03940158006026c003803102e205dc70980750027096c0098f8c800f000c0128007000222cc04d8f8d013e00b44554007800e0054432888b114a009c23988af089222b204fc0310005004e01a8066801b003c015800d00ad002e005801280ef002c08e400180ee000204ec50b0001026e68c80008133337400040978016169204acd210001024e00589a28123002c53e408f89e20002045d205000102262c98000810f1f4c00040858d420002040c507000101fe815800080fb18f4000407b8c76000203cc00b163d01be00588be80db002c5a5406b8016230a033c00b14d101960058b1280c3002c58c405f801622ea02ec00b129901660058b1680af002c58a405580162d22029c00b1699) (ReplayFast.packedGroup 3 0x88005001e0104003802f0452000403d807f099a000c019802b009a351400440038126000403d8007000601fa000c0010079001e005800d000e00cc009400d800a001c00f80270082003400780010072005400b805900da00dc0224017800a007c013800f010a133480b873f231a1d4c88f8fcf00f20ff40234015800a001c020800f00020dbc0198058801b022c040807f0c160052003c0070082019c002800d001e00ac0478027202e1d1436c8359005d00362668085001a00560348013800201aa003c0050082003c015800b000e004c025803500c2017c002800f0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34730 : (runProg 6 (evenMask 217) (s34730,get4 s34730 0) p34730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h84 h90 h93 h104 h111 h116 h117 h118 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s34730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4374 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z804,(R (R Z5312 u22 22) u127 127),Z804,Z804⟩,⟨Z1888,Z5800,Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z6576,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4931 u14 14) u22 22),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1123 u94 94),(R (R Z5522 u29 29) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z6008,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3335,(R Z6829 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z366 71),(R Z5040 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R Z5591 u32 32),Z1376,Z1376⟩,⟨Z2282,Z6184,Z2282,Z2282⟩,⟨Z3574,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z595 76),(R Z5165 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1744,(R Z5683 u117 117),Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),Z6374,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3806,(R (R Z7749 u28 28) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4402 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5437 u32 32),Z859,Z859⟩,⟨Z1928,Z5841,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6626,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R Z4967 u14 14) u29 29) u93 93),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u71 Z1158 71),(R (R Z5540 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,Z6046,Z2166,Z2166⟩,⟨Z3382,(R (R Z6867 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R Z5065 u22 22) u84 84),Z440,Z440⟩,⟨Z1571,(R Z5608 u32 32),Z1571,Z1571⟩,⟨Z2346,Z6234,Z2346,Z2346⟩,⟨Z3649,Z7473,Z3649,Z3649⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5221 u22 22) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1763,(R Z5707 u127 127),Z1763,Z1763⟩,⟨Z2655,Z6428,Z2655,Z2655⟩,⟨Z3861,(R Z7798 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4512 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,Z5471,Z938,Z938⟩,⟨(R u7 Z1981 7),Z5866,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),Z6672,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4985 u14 14) u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R (R Z5557 u29 29) u93 93),Z1210,Z1210⟩,⟨Z2224,(R (R Z6094 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3445,(R Z7017 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5628 u32 32) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u111 Z2438 111),Z6280,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3708,(R (R Z7566 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5238 u22 22) u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z5744,Z1805,Z1805⟩,⟨Z2826,(R Z6476 u104 104),Z2826,Z2826⟩,⟨(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R Z7838 u52 52) u116 116),(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z88,(R Z4716 u117 117),Z88,Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5503 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨(R u126 Z3205 126),(R (R Z6746 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5012 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5575 u29 29) u93 93),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2259,Z6134,Z2259,Z2259⟩,⟨Z3512,(R (R Z7161 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z579 76),(R Z5138 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1706,(R (R Z5651 u32 32) u127 127),Z1706,Z1706⟩,⟨(R (R Z2506 u104 104) u128 128),Z6324,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3760,(R (R (R Z7680 u52 52) u104 104) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5271 u22 22),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1833,(R Z5773 u127 127),Z1833,Z1833⟩,⟨Z2878,(R Z6534 u28 28),Z2878,Z2878⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4382 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z5423 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z5811 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2953 121),Z6588,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4936 u14 14) u22 22) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5528 u29 29) u93 93) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z6016,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,(R Z6841 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5046 u14 14) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5595 u32 32),Z1388,Z1388⟩,⟨(R u76 Z2286 76),(R Z6196 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3611,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z599,(R Z5175 u84 84),Z599,Z599⟩,⟨Z1751,(R Z5689 u117 117),Z1751,Z1751⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6384 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3827,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z879 26),Z5446,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5847 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z6636 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z291,(R (R (R Z4971 u14 14) u29 29) u93 93),Z291,Z291⟩,⟨(R u71 Z1167 71),(R (R Z5545 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,⟨Z3388,(R (R (R Z6876 u52 52) u104 104) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1584,(R Z5612 u32 32),Z1584,Z1584⟩,⟨(R u126 Z2384 126),Z6242,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3663,(R (R Z7488 u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z687,(R (R (R Z5225 u22 22) u29 29) u93 93),Z687,Z687⟩,⟨Z1770,Z5715,Z1770,Z1770⟩,⟨Z2659,Z6436,Z2659,Z2659⟩,⟨Z3866,Z7804,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4555,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5480 u127 127),Z943,Z943⟩,⟨(R u7 Z1993 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6688 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4989 u14 14) u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1223,Z1223⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨Z3471,(R (R Z7032 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u1 Z1663 1),(R Z5632 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u111 Z2450 111) u127 127),Z6296,(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3715,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5244 u22 22) u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1815,(R Z5752 u127 127),Z1815,Z1815⟩,⟨Z2836,(R (R Z6488 u52 52) u116 116),Z2836,Z2836⟩,⟨(R Z4086 u14 14),(R (R Z7851 u52 52) u116 116),(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4910 u14 14) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5510 u29 29) u32 32) u93 93),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2053,Z5982,Z2053,Z2053⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z6777 u52 52) u116 116),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5017 u14 14) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R (R Z5579 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2270,(R Z6150 u104 104),Z2270,Z2270⟩,⟨Z3522,(R (R Z7172 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z583 76),(R Z5145 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z6334,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,Z7711,Z3775,Z3775⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R Z5278 u22 22),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨Z1846,(R Z5782 u127 127),Z1846,Z1846⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6542 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4236 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4388 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1918 u117 117),Z5820,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2957 121),Z6602,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4956 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5532 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z6028,Z2131,Z2131⟩,⟨Z3357,Z6849,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5051 u14 14) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5599 u32 32),Z1392,Z1392⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3633,(R (R Z7409 u52 52) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5186 u84 84) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1755,Z5696,Z1755,Z1755⟩,⟨Z2613,Z6404,Z2613,Z2613⟩,⟨Z3833,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4416 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5455,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R Z5853 u117 117),Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R (R Z6648 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z295,(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),Z295,Z295⟩,⟨(R u71 Z1174 71),(R (R Z5549 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,(R Z6064 u28 28),Z2187,Z2187⟩,⟨Z3415,(R (R Z6915 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5617 u32 32),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),(R Z6254 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3675,(R (R Z7499 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5229 u22 22) u29 29) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1790,(R Z5724 u127 127),Z1790,Z1790⟩,⟨Z2665,Z6452,Z2665,Z2665⟩,⟨Z3881,(R (R Z7817 u52 52) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z5484 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z5958,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3107,(R (R Z6710 u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z325 71),(R Z4995 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R (R Z5566 u29 29) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2244,Z6114,Z2244,Z2244⟩,⟨Z3477,(R (R Z7080 u52 52) u116 116),Z3477,Z3477⟩⟩,⟨⟨Z535,(R (R Z5118 u32 32) u84 84),Z535,Z535⟩,⟨(R u65 Z1692 65),(R Z5636 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6304,Z2454,Z2454⟩,⟨Z3732,(R (R Z7621 u52 52) u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z742 71),(R Z5248 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z5758,Z1819,Z1819⟩,⟨Z2857,Z6502,Z2857,Z2857⟩,(R (R Z4121 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4919 u14 14) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z5514 u29 29) u32 32) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R Z5990 u28 28),Z2083,Z2083⟩,⟨Z3320,(R Z6796 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z341 7),(R Z5023 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2274,(R (R Z6164 u52 52) u116 116),Z2274,Z2274⟩,⟨Z3546,(R (R Z7236 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z587 76),(R Z5151 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1732,Z5667,Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z6352,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,(R (R Z7721 u52 52) u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5297 u22 22) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5787 u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6550 u28 28) u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4313 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4394 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5431 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),(R Z5831 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6614,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R Z4961 u14 14),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5536 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6038,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,(R (R Z6861 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),(R (R Z5604 u32 32) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6220,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3642,(R (R Z7459 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z646 u93 93),(R Z5190 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1759,(R Z5702 u117 117),Z1759,Z1759⟩,⟨(R Z2635 u52 52),Z6416,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3854,(R (R Z7785 u52 52) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4453 u32 32) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5460 u117 117),Z917,Z917⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5859 u117 117) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),Z6658,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4979 u14 14) u32 32),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5553 u29 29) u93 93),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2210 u47 47),Z6080,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3427,(R Z6993 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z493,(R (R (R Z5106 u29 29) u84 84) u93 93),Z493,Z493⟩,⟨Z1640,(R Z5623 u32 32),Z1640,Z1640⟩,⟨(R u111 Z2428 111),Z6268,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3691,(R Z7523 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5233 u22 22) u29 29) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1796,Z5729,Z1796,Z1796⟩,⟨(R (R Z2740 u54 54) u61 61),Z6462,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3885,(R (R (R Z7825 u52 52) u104 104) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5493 u127 127),Z971,Z971⟩,⟨Z2035,Z5966,Z2035,Z2035⟩,⟨(R Z3121 u116 116),(R Z6726 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5005 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5570 u29 29) u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2250,Z6122,Z2250,Z2250⟩,⟨Z3503,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5125 u32 32) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1700 65),(R (R Z5647 u32 32) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6314,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3738,(R (R Z7641 u52 52) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5258 u22 22),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1825,Z5769,Z1825,Z1825⟩,⟨(R Z2874 u117 117),(R Z6516 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4925 u14 14) u22 22),Z164,Z164⟩,⟨Z1103,(R (R (R Z5518 u29 29) u32 32) u93 93),Z1103,Z1103⟩,⟨(R u57 Z2093 57),Z5998,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3324,Z6811,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z361 71),(R Z5036 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,(R Z5587 u32 32),Z1370,Z1370⟩,⟨(R u76 Z2278 76),Z6176,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3568,(R (R Z7270 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5156 u84 84) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1739,(R Z5671 u127 127),Z1739,Z1739⟩,⟨(R Z2556 u117 117),(R Z6364 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3789,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3789,Z3789⟩⟩,⟨⟨Z798,(R Z5304 u22 22),Z798,Z798⟩,⟨(R (R Z1870 u104 104) u116 116),Z5793,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4375 u29 29) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R (R (R Z5418 u29 29) u32 32) u93 93),Z808,Z808⟩,⟨Z1893,(R Z5803 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2950 121),Z6580,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4932 u14 14) u22 22),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5523 u29 29) u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z6010 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3337,Z6832,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5043 u14 14) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,(R Z5592 u32 32),Z1378,Z1378⟩,⟨(R u76 Z2283 76),Z6188,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3575,(R (R Z7288 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z596 76),(R Z5166 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1746,Z5684,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z6376,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3808,(R Z7750 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4403 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5442 u32 32) u127 127),Z864,Z864⟩,⟨Z1931,(R Z5843 u117 117),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6628,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z287,(R (R (R Z4968 u14 14) u29 29) u93 93),Z287,Z287⟩,⟨(R u71 Z1161 71),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z6048,Z2171,Z2171⟩,⟨Z3384,(R Z6869 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z5066 u22 22) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1572,(R Z5609 u32 32),Z1572,Z1572⟩,⟨(R u126 Z2377 126),Z6236,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3651,(R (R Z7477 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z679,(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),Z679,Z679⟩,⟨Z1764,Z5710,Z1764,Z1764⟩,⟨Z2656,(R Z6430 u104 104),Z2656,Z2656⟩,⟨Z3862,Z7799,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R Z5472 u127 127),Z940,Z940⟩,⟨(R u7 Z1984 7),(R Z5867 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z6674 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4986 u14 14) u32 32),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1212,Z1212⟩,⟨(R u111 Z2226 111),Z6100,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3447,(R (R Z7020 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z519,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),Z519,Z519⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5629 u32 32),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u111 Z2440 111),(R (R Z6288 u52 52) u116 116),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3710,(R Z7578 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5240 u22 22) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1808,(R Z5746 u127 127),Z1808,Z1808⟩,⟨Z2827,Z6478,Z2827,Z2827⟩,⟨(R (R Z4069 u14 14) u32 32),(R (R Z7842 u52 52) u116 116),(R (R Z4069 u14 14) u32 32),(R (R Z4069 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5505 u117 117) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2047,Z5976,Z2047,Z2047⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6757,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z334,(R Z5014 u14 14),Z334,Z334⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R Z2264 u12 12),Z6136,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3517,Z7162,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z580 76),(R Z5141 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨Z2507,Z6328,Z2507,Z2507⟩,⟨Z3761,(R (R Z7683 u52 52) u116 116),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u32 32),(R Z5272 u22 22),(R (R (R Z781 u12 12) u14 14) u32 32),(R (R (R Z781 u12 12) u14 14) u32 32)⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨Z2888,(R Z6536 u28 28),Z2888,Z2888⟩,(R (R (R Z4197 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4383 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5424 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z5814,Z1898,Z1898⟩,⟨(R u121 Z2954 121),(R (R Z6594 u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R Z5529 u29 29) u93 93),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R Z6022 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,(R (R Z6843 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5047 u14 14) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5596 u32 32),Z1389,Z1389⟩,⟨(R u76 Z2287 76),Z6200,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3613,(R Z7378 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5176 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1752,Z5690,Z1752,Z1752⟩,⟨(R (R Z2608 u116 116) u118 118),Z6386,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3828,(R (R Z7759 u28 28) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5447,Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5849 u117 117) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z6638,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,(R (R (R Z4972 u14 14) u29 29) u93 93),Z292,Z292⟩,⟨(R u71 Z1169 71),(R (R Z5546 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2183,Z6058,Z2183,Z2183⟩,⟨Z3390,(R (R Z6879 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5070 u22 22) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1585,(R Z5614 u32 32),Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6244,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3665,(R Z7491 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z689,(R (R (R Z5226 u22 22) u29 29) u93 93),Z689,Z689⟩,⟨Z1773,(R Z5716 u127 127),Z1773,Z1773⟩,⟨(R Z2660 u116 116),(R (R Z6442 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3868,(R Z7808 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4556,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,Z5481,Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z5872 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6694 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4990 u14 14) u32 32) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,(R (R Z5563 u29 29) u93 93),Z1224,Z1224⟩,⟨Z2239,Z6108,Z2239,Z2239⟩,⟨Z3472,(R (R Z7036 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5115 u32 32) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1666 1),(R Z5633 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u111 Z2451 111) u127 127),Z6298,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3716,(R Z7596 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5245 u22 22) u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1816,Z5753,Z1816,Z1816⟩,⟨Z2837,Z6492,Z2837,Z2837⟩,(R Z4094 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4911 u14 14) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u22 22),(R (R (R Z5511 u29 29) u32 32) u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2054,Z5984,Z2054,Z2054⟩,⟨Z3317,Z6786,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R Z5018 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1352,Z1352⟩,⟨Z2271,(R Z6152 u104 104),Z2271,Z2271⟩,⟨Z3524,(R (R Z7213 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z584 76),(R Z5146 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1724,Z5663,Z1724,Z1724⟩,⟨(R u57 Z2521 57),(R (R Z6342 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3776,(R Z7713 u104 104),Z3776,Z3776⟩⟩,⟨⟨(R u76 Z785 76),(R Z5279 u22 22),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1848,(R Z5783 u117 117),Z1848,Z1848⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6544 u28 28),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4390 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5428 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5823,Z1919,Z1919⟩,⟨(R u121 Z2958 121),Z6604,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4957 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5533 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z3359,Z6856,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5601 u32 32),Z1393,Z1393⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6214 u104 104),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3635,Z7419,Z3635,Z3635⟩⟩,⟨⟨Z626,(R (R Z5187 u84 84) u117 117),Z626,Z626⟩,⟨Z1756,(R Z5698 u117 117),Z1756,Z1756⟩,⟨Z2625,Z6408,Z2625,Z2625⟩,⟨Z3835,(R (R Z7774 u52 52) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5456,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1968,Z5854,Z1968,Z1968⟩,⟨(R u57 Z3030 57),Z6652,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z296,(R (R (R Z4976 u14 14) u29 29) u93 93),Z296,Z296⟩,⟨(R u71 Z1175 71),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2188,Z6068,Z2188,Z2188⟩,⟨Z3422,(R (R Z6944 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5618 u32 32),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),(R Z6256 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3677,(R Z7512 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5230 u22 22) u29 29) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1791,Z5725,Z1791,Z1791⟩,⟨Z2731,(R Z6454 u28 28),Z2731,Z2731⟩,⟨Z3882,(R (R Z7821 u52 52) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z5487 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5960,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6712 u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4997 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),(R (R Z5567 u29 29) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2245,Z6116,Z2245,Z2245⟩,⟨Z3498,(R (R Z7116 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z545,(R (R Z5119 u32 32) u84 84),Z545,Z545⟩,⟨(R u65 Z1694 65),(R (R Z5637 u32 32) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6308,Z2472,Z2472⟩,⟨Z3733,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),(R Z5251 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,Z5759,Z1820,Z1820⟩,⟨Z2858,Z6508,Z2858,Z2858⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4920 u14 14) u84 84) u127 127),Z141,Z141⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5515 u29 29) u32 32) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R Z5992 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z6802,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),(R Z5026 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R (R Z5584 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2275 76),Z6168,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3550,(R (R Z7246 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5153 u84 84) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1734,(R Z5668 u117 117),Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z6356,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3784,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u76 Z795 76),(R Z5301 u22 22),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1866 u104 104),(R Z5788 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z6552 u28 28) u104 104),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4396 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5432 u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),(R Z5832 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6616,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4962 u14 14) u117 117),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u7 Z1146 7),(R (R Z5537 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6040,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3376,Z6863,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5061 u22 22) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R Z5605 u32 32),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u111 Z2325 111),(R (R Z6226 u52 52) u116 116),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3644,(R (R Z7466 u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z647,(R (R Z5191 u84 84) u127 127),Z647,Z647⟩,⟨Z1760,(R (R Z5704 u117 117) u127 127),Z1760,Z1760⟩,⟨(R Z2637 u52 52),Z6418,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3858,(R (R (R Z7789 u52 52) u104 104) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4502,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,Z5462,Z919,Z919⟩,⟨(R Z1975 u118 118),(R Z5861 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3046 121),Z6660,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4980 u14 14) u32 32),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1205 u22 22),(R (R Z5554 u29 29) u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2212 u47 47),(R Z6082 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3428,(R Z6995 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5107 u29 29) u84 84) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1649,(R Z5625 u32 32),Z1649,Z1649⟩,⟨(R u111 Z2429 111),Z6272,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3692,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3692,Z3692⟩⟩,⟨⟨Z705,(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),Z705,Z705⟩,⟨Z1797,Z5736,Z1797,Z1797⟩,⟨(R (R Z2741 u54 54) u61 61),Z6464,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z3918 u29 29) u93 93),(R (R Z7828 u52 52) u116 116),(R (R Z3918 u29 29) u93 93),(R (R Z3918 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R Z5498 u127 127),Z973,Z973⟩,⟨Z2038,Z5968,Z2038,Z2038⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6729 u52 52) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5007 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6124,Z2253,Z2253⟩,⟨Z3505,(R (R Z7143 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z576 76),(R Z5127 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1701 65),(R (R Z5648 u32 32) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2481 111),Z6316,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3739,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5264 u22 22) u117 117),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1827,(R Z5770 u117 117),Z1827,Z1827⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z6526 u52 52) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4926 u14 14) u22 22),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1105,(R (R (R Z5519 u29 29) u32 32) u93 93),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6000,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,(R Z6813 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),(R Z5037 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R Z5588 u32 32),Z1372,Z1372⟩,⟨Z2279,Z6178,Z2279,Z2279⟩,⟨Z3569,(R Z7273 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z592 76),(R Z5157 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1740,Z5673,Z1740,Z1740⟩,⟨Z2560,Z6366,Z2560,Z2560⟩,⟨Z3801,(R Z7742 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z800,(R (R Z5306 u22 22) u127 127),Z800,Z800⟩,⟨Z1871,(R Z5795 u127 127),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4370 u29 29) u32 32) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4376 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R Z5420 u29 29) u93 93),Z811,Z811⟩,⟨Z1894,Z5805,Z1894,Z1894⟩,⟨(R u121 Z2951 121),(R Z6584 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4933 u14 14) u22 22) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5525 u29 29) u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z6012 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,Z6835,Z3339,Z3339⟩⟩,⟨⟨Z387,(R Z5044 u14 14),Z387,Z387⟩,⟨Z1381,(R Z5593 u32 32),Z1381,Z1381⟩,⟨(R u76 Z2284 76),Z6192,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3579,(R (R Z7292 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z597 76),(R Z5169 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1749,(R Z5686 u127 127),Z1749,Z1749⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6380,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z5443,Z868,Z868⟩,⟨Z1937,Z5844,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6632,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z289,(R (R (R Z4969 u14 14) u29 29) u93 93),Z289,Z289⟩,⟨(R u71 Z1163 71),(R (R Z5542 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z6050,Z2173,Z2173⟩,⟨Z3385,(R (R Z6872 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5067 u22 22) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5610 u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u126 Z2380 126),Z6238,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3656,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z680,(R (R (R Z5223 u22 22) u29 29) u93 93),Z680,Z680⟩,⟨Z1765,(R Z5713 u117 117),Z1765,Z1765⟩,⟨Z2657,(R Z6432 u104 104),Z2657,Z2657⟩,⟨Z3863,(R (R Z7801 u52 52) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z5473,Z941,Z941⟩,⟨(R u7 Z1987 7),(R Z5868 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),(R (R (R Z6682 u52 52) u104 104) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1217,(R (R Z5560 u29 29) u93 93),Z1217,Z1217⟩,⟨Z2230,Z6102,Z2230,Z2230⟩,⟨Z3469,(R (R Z7025 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5630 u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u111 Z2448 111) u127 127),Z6292,(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3712,Z7584,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5241 u22 22) u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1813,(R (R Z5749 u117 117) u127 127),Z1813,Z1813⟩,⟨Z2830,Z6480,Z2830,Z2830⟩,⟨(R Z4080 u14 14),(R (R (R Z7844 u52 52) u104 104) u116 116),(R Z4080 u14 14),(R Z4080 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5507 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2048,Z5978,Z2048,Z2048⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6762 u52 52) u116 116),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5015 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2267 u12 12),Z6142,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3519,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z581 76),(R Z5142 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1715,Z5655,Z1715,Z1715⟩,⟨(R u57 Z2509 57),(R Z6330 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5275 u22 22),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1842 u52 52),(R Z5779 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6538 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4384 u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z833,(R (R Z5425 u29 29) u93 93),Z833,Z833⟩,⟨Z1899,Z5818,Z1899,Z1899⟩,⟨(R u121 Z2955 121),(R (R Z6596 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4954 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5530 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R (R Z6024 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z6844 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R Z5048 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5597 u32 32) u127 127),Z1390,Z1390⟩,⟨(R u76 Z2288 76),Z6206,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3620,(R (R Z7381 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5183 u84 84) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1753,Z5691,Z1753,Z1753⟩,⟨(R Z2611 u118 118),(R (R Z6394 u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3829,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4412 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R Z5450 u117 117),Z909,Z909⟩,⟨(R (R Z1950 u46 46) u54 54),Z5850,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6640,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z293,(R (R (R Z4973 u14 14) u29 29) u93 93),Z293,Z293⟩,⟨(R u71 Z1171 71),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2185,Z6060,Z2185,Z2185⟩,⟨Z3412,(R (R Z6883 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z473,(R (R Z5071 u22 22) u84 84),Z473,Z473⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5615 u32 32),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),Z6248,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3671,(R Z7496 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z693,(R (R (R Z5227 u22 22) u29 29) u93 93),Z693,Z693⟩,⟨Z1787,Z5719,Z1787,Z1787⟩,⟨(R Z2661 u116 116),(R (R Z6444 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3875,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4562,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,Z5482,Z961,Z961⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6696 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4991 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1228,(R (R Z5564 u29 29) u93 93),Z1228,Z1228⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨Z3473,(R (R Z7051 u52 52) u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5116 u32 32) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u1 Z1672 1),(R (R Z5634 u32 32) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u111 Z2452 111) u127 127),Z6300,(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3719,(R Z7613 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,Z5754,Z1817,Z1817⟩,⟨Z2839,(R Z6496 u28 28),Z2839,Z2839⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4914 u14 14) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z5512 u29 29) u32 32) u93 93),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2055,Z5986,Z2055,Z2055⟩,⟨Z3318,(R Z6788 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5020 u14 14) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1358,Z1358⟩,⟨(R u76 Z2272 76),Z6154,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3525,Z7223,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z585 76),(R Z5148 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨(R u57 Z2522 57),(R (R Z6344 u52 52) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3778,(R (R Z7716 u52 52) u116 116),Z3778,Z3778⟩⟩,⟨⟨Z787,(R Z5292 u22 22),Z787,Z787⟩,⟨Z1853,(R (R Z5785 u117 117) u127 127),Z1853,Z1853⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6546 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4391 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z5429 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R Z5828 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R Z6610 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4958 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5534 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨Z3372,(R Z6858 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5056 u14 14) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1426 76),(R Z5602 u32 32),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6216 u104 104),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3639,(R (R Z7421 u52 52) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z629,(R (R Z5188 u84 84) u117 117),Z629,Z629⟩,⟨Z1757,Z5699,Z1757,Z1757⟩,⟨Z2632,(R Z6410 u28 28),Z2632,Z2632⟩,⟨Z3837,(R Z7777 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4422 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),Z5457,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5856 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),(R Z6654 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1177,(R (R Z5551 u29 29) u93 93),Z1177,Z1177⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨Z3424,(R (R Z6957 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z484,(R (R (R Z5104 u29 29) u84 84) u93 93),Z484,Z484⟩,⟨Z1637,(R Z5619 u32 32),Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z6260,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3689,Z7518,Z3689,Z3689⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1793,Z5727,Z1793,Z1793⟩,⟨Z2732,(R Z6456 u28 28),Z2732,Z2732⟩,⟨Z3883,Z7822,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),Z5491,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z5962,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6716,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4999 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1234 u84 84),(R (R (R Z5568 u29 29) u93 93) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2247,Z6118,Z2247,Z2247⟩,⟨Z3500,(R (R Z7126 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1695 65),(R Z5644 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6310 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3735,(R (R Z7628 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5256 u22 22),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1822,(R Z5764 u117 117),Z1822,Z1822⟩,⟨(R (R Z2872 u117 117) u127 127),Z6512,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5516 u29 29) u32 32) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z5994,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,(R (R Z6804 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z343 7),(R Z5027 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5585 u29 29) u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2276,Z6172,Z2276,Z2276⟩,⟨Z3563,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z589 76),(R Z5154 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1735,Z5669,Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z6360,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3786,(R (R Z7728 u52 52) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5302 u22 22) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5790,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),(R Z6554 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4398 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5434 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R (R Z5834 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R (R Z6622 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4965 u14 14) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1148 7),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6042,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,(R Z6864 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5062 u22 22) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5606 u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u111 Z2334 111),(R (R Z6228 u52 52) u116 116),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3645,Z7467,Z3645,Z3645⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5208 u22 22) u29 29) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1761,Z5705,Z1761,Z1761⟩,⟨Z2651,Z6420,Z2651,Z2651⟩,⟨Z3859,(R (R Z7792 u52 52) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5463 u127 127),Z926,Z926⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5864 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3047 121),(R (R Z6666 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4983 u14 14) u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5555 u29 29) u93 93) u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u111 Z2220 111),(R Z6084 u104 104),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3430,(R (R Z6996 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5108 u29 29) u84 84) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1653 u94 94),(R Z5626 u32 32),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u111 Z2432 111),(R Z6276 u104 104),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3696,(R Z7547 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5236 u22 22) u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1799,Z5741,Z1799,Z1799⟩,⟨(R (R Z2744 u54 54) u61 61),Z6468,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3931,(R (R Z7832 u52 52) u116 116),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4696 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z5499 u117 117),Z976,Z976⟩,⟨Z2041,Z5970,Z2041,Z2041⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6741,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5008 u14 14) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6128,Z2254,Z2254⟩,⟨Z3508,(R (R Z7156 u52 52) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u76 Z577 76),(R Z5128 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1703 65),(R (R (R Z5649 u32 32) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2484 111),Z6318,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3756,(R (R Z7671 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z758,(R (R Z5267 u22 22) u127 127),Z758,Z758⟩,⟨Z1829,Z5771,Z1829,Z1829⟩,⟨(R Z2876 u127 127),(R (R Z6528 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4927 u14 14) u22 22),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1108,(R (R (R (R Z5520 u29 29) u32 32) u93 93) u127 127),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z6002,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3328,Z6814,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5038 u14 14) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z5589 u32 32),Z1373,Z1373⟩,⟨Z2280,Z6180,Z2280,Z2280⟩,⟨Z3570,(R (R Z7276 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z593 76),(R Z5158 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1741,Z5678,Z1741,Z1741⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6368,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R (R Z7743 u28 28) u104 104),Z3803,Z3803⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5307 u22 22) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1879,Z5796,Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z6568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4380 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z5421 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,(R Z5810 u127 127),Z1895,Z1895⟩,⟨(R u121 Z2952 121),Z6586,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z194,(R (R Z4935 u14 14) u22 22),Z194,Z194⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5526 u29 29) u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z6014,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,(R (R Z6837 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),(R Z5045 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z5594 u32 32) u117 117),Z1384,Z1384⟩,⟨Z2285,(R Z6194 u28 28),Z2285,Z2285⟩,⟨Z3610,(R (R Z7341 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z598 76),(R Z5170 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1750,Z5687,Z1750,Z1750⟩,⟨Z2596,(R Z6382 u104 104),Z2596,Z2596⟩,⟨Z3826,(R (R Z7754 u28 28) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z873 26),Z5444,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5846 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,(R Z6634 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z290,(R (R (R Z4970 u14 14) u29 29) u93 93),Z290,Z290⟩,⟨(R u71 Z1165 71),(R (R Z5544 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨Z3386,(R Z6874 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5068 u22 22) u84 84),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1578 u32 32),(R Z5611 u32 32),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2382 126),Z6240,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3658,(R (R Z7484 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z683,(R (R (R Z5224 u22 22) u29 29) u93 93),Z683,Z683⟩,⟨Z1767,Z5714,Z1767,Z1767⟩,⟨Z2658,Z6434,Z2658,Z2658⟩,⟨Z3864,Z7802,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4554,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,Z5475,Z942,Z942⟩,⟨(R u7 Z1990 7),(R Z5869 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R (R (R Z6684 u52 52) u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4988 u14 14) u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R (R Z5561 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u111 Z2233 111),Z6104,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3470,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1659,(R (R Z5631 u32 32) u127 127),Z1659,Z1659⟩,⟨(R u111 Z2449 111),Z6294,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3713,(R (R Z7586 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z5750,Z1814,Z1814⟩,⟨Z2833,(R (R Z6486 u52 52) u116 116),Z2833,Z2833⟩,⟨(R Z4082 u14 14),(R (R (R Z7848 u52 52) u104 104) u116 116),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R (R Z5509 u29 29) u32 32) u93 93),Z1023,Z1023⟩,⟨Z2052,Z5980,Z2052,Z2052⟩,⟨(R (R Z3233 u61 61) u64 64),Z6772,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5016 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5578 u29 29) u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2269,Z6148,Z2269,Z2269⟩,⟨Z3521,(R (R Z7168 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5144 u84 84) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1718,(R Z5659 u117 117),Z1718,Z1718⟩,⟨(R u57 Z2512 57),(R Z6332 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,(R (R Z7710 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5276 u22 22) u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1844 u52 52),Z5780,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6540 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4206 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4387 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z5426 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R Z5819 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6600,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4955 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6026,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5050 u14 14) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5598 u32 32),Z1391,Z1391⟩,⟨Z2289,Z6208,Z2289,Z2289⟩,⟨Z3632,(R (R Z7393 u52 52) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5184 u84 84),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1754,(R Z5692 u127 127),Z1754,Z1754⟩,⟨(R (R Z2612 u116 116) u118 118),Z6400,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3830,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4415 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5452,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1955,(R Z5852 u127 127),Z1955,Z1955⟩,⟨(R u57 Z3022 57),(R (R Z6646 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,(R (R (R Z4974 u14 14) u29 29) u93 93),Z294,Z294⟩,⟨(R u71 Z1172 71),(R (R Z5548 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2186,(R Z6062 u28 28),Z2186,Z2186⟩,⟨Z3413,(R (R Z6899 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5616 u32 32) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z6252,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3672,Z7497,Z3672,Z3672⟩⟩,⟨⟨Z696,(R (R (R Z5228 u22 22) u29 29) u93 93),Z696,Z696⟩,⟨Z1788,Z5723,Z1788,Z1788⟩,⟨(R Z2663 u116 116),Z6448,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3880,(R (R Z7813 u52 52) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z5483,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5956,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6700,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4992 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,Z6112,Z2243,Z2243⟩,⟨Z3475,(R (R Z7066 u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5117 u32 32) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1689 65),(R Z5635 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u111 Z2453 111) u127 127),Z6302,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3722,(R (R Z7616 u52 52) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5247 u22 22),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1818,Z5755,Z1818,Z1818⟩,⟨Z2842,Z6500,Z2842,Z2842⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R (R (R Z5513 u29 29) u32 32) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2056,Z5988,Z2056,Z2056⟩,⟨Z3319,(R (R Z6791 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z5022 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1359,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1359,Z1359⟩,⟨Z2273,(R (R Z6162 u52 52) u116 116),Z2273,Z2273⟩,⟨Z3545,(R (R Z7225 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z586 76),(R Z5150 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6348,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,Z7717,Z3780,Z3780⟩⟩,⟨⟨(R u76 Z790 76),(R Z5296 u22 22),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1859,Z5786,Z1859,Z1859⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6548 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R (R Z4252 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4392 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),Z5829,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6612 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4959 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5535 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨Z3373,Z6859,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5058 u22 22) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R Z5603 u32 32),Z1427,Z1427⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6218,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3641,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z632,(R (R (R Z5189 u84 84) u117 117) u127 127),Z632,Z632⟩,⟨Z1758,(R Z5701 u127 127),Z1758,Z1758⟩,⟨Z2633,(R Z6412 u28 28),Z2633,Z2633⟩,⟨Z3840,(R (R Z7780 u52 52) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z35,(R Z4440 u32 32),Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),Z5459,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5857 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3032 57),(R Z6656 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4978 u14 14) u29 29) u93 93) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R (R Z5552 u29 29) u93 93),Z1182,Z1182⟩,⟨Z2198,Z6076,Z2198,Z2198⟩,⟨Z3425,(R (R Z6969 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5105 u29 29) u84 84) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1638,(R Z5622 u32 32),Z1638,Z1638⟩,⟨Z2396,Z6264,Z2396,Z2396⟩,⟨Z3690,(R (R Z7520 u52 52) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5232 u22 22) u29 29) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1794,(R Z5728 u117 117),Z1794,Z1794⟩,⟨Z2735,Z6460,Z2735,Z2735⟩,⟨Z3884,(R Z7823 u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z5492,Z969,Z969⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5964,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R Z3120 u128 128),Z6724,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5000 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5569 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2248,Z6120,Z2248,Z2248⟩,⟨Z3501,Z7127,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5124 u32 32) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1698 65),(R (R Z5646 u32 32) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6312 u28 28),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3737,(R (R Z7632 u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5257 u22 22) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z5768,Z1823,Z1823⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6514 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4924 u14 14) u22 22) u32 32),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),Z5996,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,(R Z6808 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5032 u14 14) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1369,Z1369⟩,⟨(R u76 Z2277 76),Z6174,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3564,(R (R Z7263 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z590 76),(R Z5155 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1736,Z5670,Z1736,Z1736⟩,⟨(R u121 Z2548 121),(R Z6362 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3787,(R (R Z7732 u52 52) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5303 u22 22) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5792 u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2940 57),(R Z6556 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4399 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5435 u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z5836 u127 127),Z1925,Z1925⟩,⟨(R u121 Z2964 121),(R (R Z6624 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1149 7),(R (R Z5539 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6044,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,Z6865,Z3380,Z3380⟩⟩,⟨⟨Z436,(R (R Z5063 u22 22) u84 84),Z436,Z436⟩,⟨Z1553,(R (R Z5607 u32 32) u127 127),Z1553,Z1553⟩,⟨(R u111 Z2336 111),Z6232,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3647,(R (R Z7472 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z650 u93 93),(R Z5216 u22 22),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1762,(R Z5706 u127 127),Z1762,Z1762⟩,⟨Z2652,Z6424,Z2652,Z2652⟩,⟨Z3860,(R (R Z7796 u52 52) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4510 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z5466,Z928,Z928⟩,⟨Z1977,(R (R Z5865 u117 117) u127 127),Z1977,Z1977⟩,⟨(R u121 Z3048 121),(R (R Z6668 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4984 u14 14) u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u32 32),(R (R Z5556 u29 29) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2222 111),Z6086,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3443,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5627 u32 32),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u111 Z2434 111),Z6278,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3707,(R (R Z7550 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5237 u22 22) u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1802,(R Z5743 u117 117),Z1802,Z1802⟩,⟨Z2825,Z6472,Z2825,Z2825⟩,⟨(R (R (R Z4067 u14 14) u29 29) u93 93),(R (R (R Z7835 u52 52) u104 104) u116 116),(R (R (R Z4067 u14 14) u29 29) u93 93),(R (R (R Z4067 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4700,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R Z5502 u127 127),Z982,Z982⟩,⟨Z2042,Z5972,Z2042,Z2042⟩,⟨(R u126 Z3198 126),(R Z6743 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5009 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5574 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,(R Z6130 u28 28),Z2256,Z2256⟩,⟨Z3509,Z7157,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z578 76),(R Z5132 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1704 65),(R Z5650 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2487 111),Z6322,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3759,(R (R Z7676 u52 52) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R Z5270 u22 22),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1831,Z5772,Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),Z6532,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4930 u14 14) u22 22),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1114,(R (R Z5521 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z6004,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3333,(R (R Z6816 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),(R Z5039 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,(R Z5590 u32 32),Z1375,Z1375⟩,⟨(R u76 Z2281 76),Z6182,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3572,(R (R Z7281 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z594 76),(R Z5163 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1743,Z5680,Z1743,Z1743⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6370,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3805,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1885,Z5799,Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6572,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4372 u29 29) u32 32) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34730 ok34730)
