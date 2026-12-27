import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s37013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309867) (lf 891820490707484740) (lf 155653)) (node (lf 14966841503) (lf 8043555121041219354652) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 17046683700) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832853149) (lf 2007224) (lf 14832853149) (lf 14832853149))) (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 100617059360931) (lf 128653330300956) (lf 100617059360931) (lf 100617059360931)) (node (lf 7969930299079227113608) (lf 8486484168583169130568) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1108016365720846502) (lf 909828288926007304) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14026940553) (lf 327687) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 981902372551442472) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 9371981933915436531796) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 6125039689778361270292) (lf 974947) (lf 974947))) (node (node (lf 14564139157) (lf 14228217940) (lf 14564139157) (lf 14564139157)) (node (lf 12752076954) (lf 8412697176895033917484) (lf 12752076954) (lf 12752076954)) (node (lf 47834326425623) (lf 9372063008604333998182) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271902) (lf 7453232293481722200100) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1335431) (lf 3211583) (lf 7674737351848366751806) (lf 1335431)) (node (lf 2617548835) (lf 1035913683047710748) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 112162400469046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699579599) (lf 16443621486) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884478223274941366282) (lf 918828887084204072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 9150639012831959007304) (lf 120410416439491) (lf 120410416439491)) (node (lf 129207851638955) (lf 108860778528776) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 1144008871808172043) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 1080989262411497512) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579145) (lf 8855464093750886432854) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 7969885233938512265236) (lf 1728691) (lf 1728691))) (node (node (lf 10537361555) (lf 1117012563684425818) (lf 10537361555) (lf 10537361555)) (node (lf 12819292319) (lf 9150666019036560490540) (lf 12819292319) (lf 12819292319)) (node (lf 135804653068439) (lf 1103472078054785036) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 114360215797796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 118760544075846) (lf 4630618117)) (node (lf 1351717) (lf 8043681221830785957916) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 125356540198966) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772459235) (lf 828747002958528520) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187979) (lf 3416479) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 125351036878888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 131955086458956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735787) (lf 84671790792716) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954848892909928580) (lf 1138740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 981879282806980652) (lf 1499191) (lf 1499191)) (node (lf 6107586579) (lf 9150621008329054142554) (lf 6107586579) (lf 6107586579)) (node (lf 17114800375) (lf 108861718052886) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223397517) (lf 17046757502) (lf 88521223397517) (lf 88521223397517)) (node (lf 12752191664) (lf 981894675969933364) (lf 12752191664) (lf 12752191664)) (node (lf 14564384981) (lf 1103490770423824406) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 111061815083046) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 1026915284114751620) (lf 8486457122796149047324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 112163608428616) (lf 48933703852101) (lf 48933703852101)) (node (lf 134155788370084) (lf 828753600028393480) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1140957193) (lf 954848891969896476) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 981896874993221672) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 8486484175180238897236) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9372026984762366017710) (lf 936849886958714892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7896026205551422750854) (lf 1144014369366392843) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 8412634126500250615852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531272257522515988) (lf 136355146301546) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905775325369) (lf 6125057710773940551712) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375612447) (lf 918820090991149084) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 1080980466318344244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12765570287405265141786) (lf 16443015204) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211553) (lf 972878686393663536) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 13154844740) (lf 286731)) (node (lf 1297054836638056464) (lf 8633850931400998748188) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 112713432342661) (lf 1080990361923141684) (lf 112713432342661) (lf 112713432342661)) (node (lf 995415378645057692) (lf 1103503967650562116) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 1035923583015338118) (lf 8634103132980131954716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972891882211803272) (lf 125357748158536) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9076870067985174806694) (lf 12349145096) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7674638256168252833928) (lf 136348770959400) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 14630469672) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 9372026969911710318676) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 90169885884436) (lf 811059) (lf 811059))) (node (node (lf 14564139145) (lf 1117009264881107028) (lf 14564139145) (lf 14564139145)) (node (lf 434205) (lf 125355869110316) (lf 434205) (lf 434205)) (node (lf 119311441748167) (lf 1103458883646619656) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 828759099465662500) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3547567) (lf 118760007204926) (lf 1597579)) (node (lf 6644097059) (lf 1144000075715215388) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 8486457137089800208438) (lf 56629748359235) (lf 56629748359235)) (node (lf 1144036915530088606) (lf 6493884492663606050824) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 112711552835717) (lf 3424627) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 1026915279751708712) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 8486457149184428113996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 114358336749576) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801122323) (lf 109960223064116) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328720) (lf 1080990361923141672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080978823360118984) (lf 9150666042126304673878) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007253) (lf 84672461881366) (lf 2007253) (lf 2007253))) (node (node (lf 120407194820755) (lf 15301640203) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 954863182198259764) (lf 12819292335) (lf 12819292335)) (node (lf 9076798002144061571222) (lf 1103490769752735756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 828759099599880230) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 8781587038866296668234) (lf 10000343173)) (node (lf 29140078370853) (lf 8633977032190565351452) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 136351656640566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007363) (lf 6272613635771236352008) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 3441023) (lf 1695889) (lf 1695889)) (node (lf 3288702989) (lf 139646432870440) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 9150611993433217990732) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058063) (lf 7305631306099873546252) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777044238822162438) (lf 136348770959412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578662) (lf 1053936877918650412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 9372026973210245202010) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 122055857782806) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521223348365) (lf 1117018061242564708) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1080973869248479284) (lf 4765294659) (lf 4765294659)) (node (lf 136903762026697) (lf 1103492969715548186) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 122056931524646) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 9371900838335818137628) (lf 30239321546787) (lf 30239321546787)) (node (lf 12101460473106039095364) (lf 9150503904843137646664) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61029808136231) (lf 7969741112153366380552) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731785) (lf 10469212171) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1053954470104891432) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 125358553464916) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 107761535320076) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14563860629) (lf 13422878792) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 8486457131592242069548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237829) (lf 139654620758136) (lf 121510599237829) (lf 121510599237829)) (node (lf 1121531563521802424) (lf 91270202834976) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112407) (lf 1026906483658653724) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128323) (lf 1035945568885194804) (lf 46734412128323) (lf 46734412128323)) (node (lf 121510733373595) (lf 1103496269055787046) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 7453367408067613327408) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 13289062470) (lf 548899)) (node (lf 10805829789) (lf 819740897712701468) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 1144050653250650164) (lf 125908377247941) (lf 125908377247941)) (node (lf 12913148743045081579550) (lf 1103500669249847366) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 8855473069064303984668) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 136352864600136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 104462731952136) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (node (lf 62125695639569) (lf 1080983764853276712) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418185) (lf 8855419057754612645974) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 828759098391920660) (lf 2007267) (lf 2007267))) (node (node (lf 972878684649324680) (lf 14362435670) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823216672799) (lf 136350985551916) (lf 69823216672799) (lf 69823216672799)) (node (lf 135804250415303) (lf 1103486371437723656) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 882806693040783396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7969930296323065118788) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 8412535038512355262492) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 117659958689846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 76974940848136) (lf 1859683) (lf 1859683))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772016811) (lf 1116987273641295912) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 117661435084876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574827) (lf 6124985642184786214924) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10182981046450943836164) (lf 112159514787892) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 1117024657037197352) (lf 12282388643) (lf 12282388643)) (node (lf 1080978823360086160) (lf 131956025983066) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147479) (lf 93468555034646) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 15435874315) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1026920777309929524) (lf 17114325151) (lf 17114325151)) (node (lf 1777753) (lf 1103472078591655956) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 972878685722574886) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 118761215164496) (lf 11074117765)) (node (lf 55528894341157) (lf 112160655638556) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 9371981917422762115126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8634112179769926238370) (lf 7231844327605877866504) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302663) (lf 1105931) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 1116992771199516712) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 8855491109851092566092) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485287) (lf 8781397853597086302220) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429642899) (lf 954863185621057590) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957927) (lf 7822239236948668891180) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 131956697071716) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7305631313796454940698) (lf 16577781943) (lf 16577781943))) (node (node (lf 990879889489084564) (lf 1117021359777448042) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 963882476215304244) (lf 13624713411) (lf 13624713411)) (node (lf 1117012018962530504) (lf 1103500666699710496) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277079) (lf 909828291207708714) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540153895) (lf 8855401011470265925660) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013063) (lf 8634031099575349706824) (lf 119311039013063) (lf 119311039013063)) (node (lf 13208400238163494748198) (lf 828759097586614280) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5436088337) (lf 1035913685262712860) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 963886874261880872) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 136353669906516) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713584) (lf 114358605185036) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12416376969) (lf 1026932871938015243) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 9371900847131911159852) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 8855491123045232099428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 104464342564896) (lf 2089087) (lf 2089087))) (node (node (lf 10805829783) (lf 1116978477548240924) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1026940568519524404) (lf 55531042054213) (lf 55531042054213)) (node (lf 120410684874907) (lf 16443064362) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 7969903263730184568880) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 999917876880851032) (lf 1204357)) (node (lf 1319069) (lf 963856087936040988) (lf 1319069) (lf 1319069)) (node (lf 8412670172896167502018) (lf 8633977046484216512566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140202699612375) (lf 16443375696) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1333091880732508196) (lf 9371999917527620468764) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129206509478091) (lf 8634112164368642523208) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355938164155175485482) (lf 7969876220142187741192) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161191059) (lf 1053936877918584843) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 16107044904) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716465226540220432) (lf 128657222615126) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023635) (lf 12349243412) (lf 2023635) (lf 2023635))) (node (node (lf 10404098780955983101962) (lf 14630469643) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564847) (lf 9371972904725949218860) (lf 1564847) (lf 1564847)) (node (lf 122609976631447) (lf 1103500665089097736) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 104464611000356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 130855037943876) (lf 2483101701)) (node (lf 15235080355) (lf 9150404801462079504412) (lf 15235080355) (lf 15235080355)) (node (lf 113812943986883) (lf 119858981978166) (lf 113812943986883) (lf 113812943986883)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323))) (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 116553870114856) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8634058123372137234508) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 6125012663782550487052) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10537312389) (lf 119852807651339) (lf 10537312389) (lf 10537312389)) (node (lf 3557187621) (lf 900814488306352172) (lf 3557187621) (lf 3557187621)) (node (lf 6107603027) (lf 8634103167064992415834) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 104463671476246) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 16107233392) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308705) (lf 1144014369366392884) (lf 12819308705) (lf 12819308705)) (node (lf 66526426865737) (lf 1103490770289606676) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 107763280150566) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 130856380121176) (lf 13221798021)) (node (lf 94569074278532) (lf 9150503880653881835548) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 9372026953419035902006) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603336999258325028) (lf 828752500516749320) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695903) (lf 819740903148535836) (lf 1695903) (lf 1695903)) (node (lf 96768634470564) (lf 1026930672914726952) (lf 96768634470564) (lf 96768634470564)) (node (lf 990906280989769924) (lf 9372062994310682837068) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485231) (lf 7674638245168773726220) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 12214255627) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 8043681230626878980140) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369429) (lf 131956831289446) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307161176) (lf 7305793443383040573466) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302559) (lf 774704900767809564) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 14227767348) (lf 14161600707) (lf 14161600707)) (node (lf 1558297154224275530) (lf 1103489671851704356) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 111062083518506) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9731907717) (lf 3391845) (lf 9731907717) (lf 9731907717)) (node (lf 88858040197222780681601030) (lf 8412697168098940895260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 117661166649416) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941351) (lf 7969786148149640167432) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456909) (lf 1144000075715018763) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 1053958868151468072) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 8855464092651374805076) (lf 14027448523) (lf 14027448523)) (node (lf 16175186096) (lf 6125012668180596998164) (lf 16175186096) (lf 16175186096))) (node (node (lf 12416458901) (lf 963886877550231636) (lf 12416458901) (lf 12416458901)) (node (lf 12819194011) (lf 8855401020266358947884) (lf 12819194011) (lf 12819194011)) (node (lf 1761367) (lf 8855491124144743727206) (lf 1761367) (lf 1761367)) (node (lf 1720444884563509310) (lf 118757993938976) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12819095707) (lf 7379472334386467536924) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 15435874356) (lf 112713432342723) (lf 112713432342723)) (node (lf 990912328639266970) (lf 1103500667773452336) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162411) (lf 118759067680816) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 909834889216999492) (lf 286725)) (node (lf 8191210140627843104918) (lf 94568469331996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 1080989262411497524) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832804045) (lf 16443228222) (lf 14832804045) (lf 14832804045))) (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 131951865233436) (lf 127005875298467) (lf 127005875298467)) (node (lf 936859236700815496) (lf 8634058121173113978952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071983720075411622) (lf 936849886690279432) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879587985) (lf 1105960) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 14362001448) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 8855491114249139077204) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 828750302298767380) (lf 974931) (lf 974931))) (node (node (lf 12416458889) (lf 1026937269984591883) (lf 12416458889) (lf 12416458889)) (node (lf 11946770586) (lf 8486484153190006341676) (lf 11946770586) (lf 11946770586)) (node (lf 52232641372183) (lf 9150666053121420951658) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 7969741127546529169444) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597575) (lf 3277119) (lf 108864402407486) (lf 1597575)) (node (lf 2885984291) (lf 1053928081825628188) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 9150503894947532996662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202699579551) (lf 5682227753418909384712) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 954857684640038952) (lf 11745468587) (lf 11745468587)) (node (lf 129206509461699) (lf 9371999941716876279880) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139978) (lf 7969903241739952013320) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161240211) (lf 1144008872681259052) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 1117018059967332392) (lf 16174686381) (lf 16174686381)) (node (lf 114912724066449) (lf 9150611998930776129622) (lf 114912724066449) (lf 114912724066449)) (node (lf 1108019663920054450) (lf 108861583835156) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407060603027) (lf 1144034160575987723) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 9372026947921477763116) (lf 17114325175) (lf 17114325175)) (node (lf 135804116066455) (lf 1103473177566429196) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 118758262374436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 122059079008326) (lf 4630683653)) (node (lf 29139809902627) (lf 109961632350236) (lf 29139809902627) (lf 29139809902627)) (node (lf 127008023060679) (lf 126456051843126) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789635) (lf 7453178234893030866952) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 3020251149) (lf 126450682724392) (lf 3020251149) (lf 3020251149)) (node (lf 1495239061920055308) (lf 136353133035596) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090831) (lf 8781343810401557757964) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 125351036878859) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 11543150636) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430150867) (lf 8855491117547673960538) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 111060741341206) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682651) (lf 17046683659) (lf 121506840682651) (lf 121506840682651)) (node (lf 12752191648) (lf 13422362676) (lf 12752191648) (lf 12752191648)) (node (lf 136903762043081) (lf 16442900502) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326223) (lf 7969930279830390702118) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 125355869642884) (lf 8634031075386093895708) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 8486421118188385828936) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099004218327990436) (lf 7231871349203642138632) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731789) (lf 963856091224653852) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 13690830888) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 8634058127770183745620) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 12349177868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805764245) (lf 954873081225707592) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 7896161321232462676012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531270608053633044) (lf 139653681234026) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437720) (lf 6493992592248802672672) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080595991) (lf 954848888546983964) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1144030862041055284) (lf 1613893) (lf 1613893)) (node (lf 122610379350219) (lf 1103475378334548006) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244321) (lf 12349472816) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 909835988728627270) (lf 548875)) (node (lf 158331889238044) (lf 8855211860285916020764) (lf 158331889238044) (lf 158331889238044)) (node (lf 125908377215173) (lf 1144040757645852724) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826911) (lf 16443277380) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3539303) (lf 1269899) (lf 1269899)) (node (lf 1035927981061849222) (lf 8855464061865049227292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 126457259802696) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7231979435594699227144) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 139646432772107) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1026940568519524392) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 9372062998708729348180) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 91269397528596) (lf 679987) (lf 679987))) (node (node (lf 828750302433935496) (lf 1144030862041055243) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 368669) (lf 126455380754476) (lf 368669) (lf 368669)) (node (lf 119311441748119) (lf 1103469878763061256) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 7231916400593078714404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3195205) (lf 7674737355146901635140) (lf 1335443)) (node (lf 3422904355) (lf 7379517370382741323804) (lf 3422904355) (lf 3422904355)) (node (lf 47834058006599) (lf 9150539923744552026166) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144036915530023070) (lf 828739306377019400) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 112711552966797) (lf 3506547) (lf 112711552966797) (lf 112711552966797)) (node (lf 15772000427) (lf 1035922479140667432) (lf 15772000427) (lf 15772000427)) (node (lf 8634004080183119200394) (lf 8855392030659290234956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 118756383326216) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801187861) (lf 109955995041803) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 1080992560946429992) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 125358956118106) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 87970996813846) (lf 2023543) (lf 2023543))) (node (node (lf 14698143899) (lf 15301959780) (lf 14698143899) (lf 14698143899)) (node (lf 12819292319) (lf 963870381587218484) (lf 12819292319) (lf 12819292319)) (node (lf 9076770979996205891734) (lf 1103492968776024076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 7305703377987562766374) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 118760812511306) (lf 11074084997)) (node (lf 55528357437477) (lf 8855337961075482624028) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 139650191573046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007331) (lf 6493974564656153624584) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 3473791) (lf 1302667) (lf 1302667)) (node (lf 3020201997) (lf 963870381587218472) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 8634112166567665778764) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058031) (lf 7453223273088327909388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044239291965446) (lf 139646432870411) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578646) (lf 1080958476085526572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698602707) (lf 9372063002007264231514) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 130851950936086) (lf 17114783959) (lf 17114783959))) (node (node (lf 121506840682637) (lf 1144039658134208523) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033730115) (lf 1117002666804314164) (lf 5033730115) (lf 5033730115)) (node (lf 14564368585) (lf 16442933274) (lf 14564368585) (lf 14564368585)) (node (lf 3162391) (lf 130853024677926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 117658213859356) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912455614661) (lf 9371864833728054919240) (lf 114912455614661) (lf 114912455614661)) (node (lf 65427854647335) (lf 91268592222216) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288473609) (lf 10470121500) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1080976068271767592) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 126458065109076) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 7674737324360576057356) (lf 1974385) (lf 1974385))) (node (node (lf 10805764233) (lf 13422362635) (lf 10805764233) (lf 10805764233)) (node (lf 9076653868811560468630) (lf 8634031084182186917932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 8634112179761805312100) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905573990584) (lf 8781397864592202580000) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6375596055) (lf 1035913683047612444) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 1117010363385823284) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245066955) (lf 1103500667102363686) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 107763951239216) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 936859785516154954) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 900805692213329948) (lf 10805829789) (lf 10805829789)) (node (lf 117111747289221) (lf 8043681236124437119030) (lf 117111747289221) (lf 117111747289221)) (node (lf 12913288357382309134366) (lf 16443293766) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 9371981903129110954012) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 139651399532616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 7305793433487435923464) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10134659219) (lf 11543085067) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 1117012562409111592) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535388905489) (lf 9150566962934502342742) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007251) (lf 96766955749396) (lf 2007251) (lf 2007251))) (node (node (lf 972878685320429704) (lf 1026938369496236043) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1432179319744348190) (lf 139649520484396) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 119311441649815) (lf 1103489669972656136) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 909828290805055524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3162439) (lf 114362363281476) (lf 1089541)) (node (lf 15235063971) (lf 8486322014807327686684) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 8412679167994082541622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15771984035) (lf 1144008871808172072) (lf 15771984035) (lf 15771984035)) (node (lf 1679437) (lf 8634040108973627719756) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 828743704692031500) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537312403) (lf 116557292929076) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 1144046255204073512) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823225868432) (lf 136354072559706) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147447) (lf 96767089967126) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 15704342535) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 1035927976698888244) (lf 140200551833775) (lf 140200551833775)) (node (lf 48934106603593) (lf 1103478675661520916) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 999900283486847014) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 122059750096976) (lf 13221601413)) (node (lf 55528894275589) (lf 8486421093999130017820) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 9150639002936354357302) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7453205256490795139080) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 774704900767711243) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 918844280247222312) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 9371999943915899535436) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994831) (lf 93467883945996) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12282224791) (lf 963870381587218443) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 136354743648356) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 93468823470106) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489084556) (lf 1144042956669141003) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 13690830900) (lf 14161584323) (lf 14161584323)) (node (lf 1794139) (lf 16442982432) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 12349423658) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605864921497911300) (lf 3342687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724199971) (lf 9150548916650155622428) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455614601) (lf 8855392028460266979400) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526567) (lf 7010555456314998652936) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436219409) (lf 1053928081825431563) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 981901273039798312) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 139652204838996) (lf 6375989319) (lf 6375989319)) (node (lf 202317723467824) (lf 118756651761676) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14563860617) (lf 1053954470104891403) (lf 14563860617) (lf 14563860617)) (node (lf 2039993) (lf 117659287601196) (lf 2039993) (lf 2039993)) (node (lf 9002984002601856041108) (lf 9371999957110039068772) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438225983) (lf 107762877497376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819112095) (lf 1144000075715117084) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1080983764853276724) (lf 55531042086981) (lf 55531042086981)) (node (lf 999920078253867210) (lf 1103489672657010736) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 111062486171696) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 14497022040) (lf 1335429)) (node (lf 10805813393) (lf 981870486713958428) (lf 10805813393) (lf 10805813393)) (node (lf 7822338331541218279556) (lf 8855337975369133785142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122610245099679) (lf 1103503968992739416) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 81000834017453136398098442) (lf 3375473) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1333091880732491784) (lf 9150666010240467468316) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410282221763) (lf 8855473093253559795784) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 107761266884616) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 1053936880133685292) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 16643981352) (lf 11879702701) (lf 11879702701)) (node (lf 114912858317001) (lf 131955757547606) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 104463537258516) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 14630871130) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564831) (lf 8634112148975479734316) (lf 1564831) (lf 1564831)) (node (lf 118211661586583) (lf 1103503963624030216) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 7674737337554715590692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 111063962566726) (lf 4630585349)) (node (lf 12013887651) (lf 9371765730346996776988) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 8412697182392592056374) (lf 118210990497987) (lf 118210990497987)) (node (lf 6913024067) (lf 8191029983444245594120) (lf 6913024067) (lf 6913024067))) (node (node (lf 385055) (lf 3539321) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 117653515960360) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 125358016593996) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 6272586616372495335436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295474325) (lf 425991) (lf 14295474325) (lf 14295474325)) (node (lf 3557187605) (lf 918828887084269612) (lf 3557187605) (lf 3557187605)) (node (lf 5704933395) (lf 8855464095949909688410) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 7305793441184017317910) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 16107044875) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819243169) (lf 918844280247222324) (lf 12819243169) (lf 12819243169)) (node (lf 1549287205854937160) (lf 1103500665894404116) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3211535) (lf 7674737338654227218470) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 125355869642914) (lf 9371864809538799108124) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852103) (lf 9372062982216054931510) (lf 48933703852103) (lf 48933703852103)) (node (lf 195719848296484) (lf 7969732104954111623176) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695919) (lf 900805696441352220) (lf 1695919) (lf 1695919)) (node (lf 96768634470540) (lf 1053952271081603112) (lf 96768634470540) (lf 96768634470540)) (node (lf 936861435992506508) (lf 117661971955796) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452495) (lf 96766418878476) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118208171532435) (lf 1035927979182309430) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642841255) (lf 109962706092076) (lf 105015642841255) (lf 105015642841255)) (node (lf 46734814781461) (lf 136354877866086) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 7674737332057157451802) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214846491) (lf 85765396955164) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1026937269984591924) (lf 15235342531) (lf 15235342531)) (node (lf 1558297154224275482) (lf 1103490771363348516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 114360618450986) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13490069641) (lf 3424613) (lf 13490069641) (lf 13490069641)) (node (lf 88859811084653856798556166) (lf 9371927859933582409756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 9150548940839411433544) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143297191) (lf 96766150443016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 3489988619) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 1080980466318344232) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 9150611997831264501844) (lf 14027448519) (lf 14027448519)) (node (lf 132507124760752) (lf 6493947549655459119124) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14563942549) (lf 14227767303) (lf 14563942549) (lf 14563942549)) (node (lf 12013887643) (lf 9150548925446248644652) (lf 12013887643) (lf 12013887643)) (node (lf 52232775721031) (lf 9150639029324633423974) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388959) (lf 130852622024736) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 7527046286976412385308) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 15704342580) (lf 117111478853827) (lf 117111478853827)) (node (lf 999919527894007962) (lf 16443113520) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 130853695766576) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 936856486981271620) (lf 548869)) (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1117018059967332404) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 1103490773510832196) (lf 14832803997) (lf 14832803997))) (node (node (lf 352267) (lf 3408231) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 136349911810076) (lf 127005875364007) (lf 127005875364007)) (node (lf 972888033719779464) (lf 9150566955237920948296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108012517094375590) (lf 972878683709308936) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14027071633) (lf 126452897726504) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 1053959967663112232) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 9371999948313946046548) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 87970862596116) (lf 974899) (lf 974899))) (node (node (lf 14563942537) (lf 1053958868151468043) (lf 14563942537) (lf 14563942537)) (node (lf 104465551409306) (lf 8634058105779951190060) (lf 104465551409306) (lf 104465551409306)) (node (lf 103367511432038939215151174) (lf 9372063010803357253738) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204243140798) (lf 91270471270436) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204363) (lf 3309887) (lf 111063425695806) (lf 1204363)) (node (lf 2886000675) (lf 1080949679992504348) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 7896161326730020814902) (lf 1630279) (lf 1630279)) (node (lf 1144036915530088654) (lf 5903588682303826657288) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 981879282806915112) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 9372026963314640552008) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 111059801817096) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7748434236364146507923) (lf 100064618266676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1144039658134208552) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 8855491115348650704982) (lf 132505178579089) (lf 132505178579089)) (node (lf 2040053) (lf 114359142055956) (lf 2040053) (lf 2040053))) (node (node (lf 14698127515) (lf 15301640199) (lf 14698127515) (lf 14698127515)) (node (lf 17114325167) (lf 9372062976718496792620) (lf 17114325167) (lf 17114325167)) (node (lf 9076798002144061571270) (lf 1103478675124649996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 130852890460196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 130855172161606) (lf 4630814725)) (node (lf 55528088969251) (lf 8412616103305648078876) (lf 55528088969251) (lf 55528088969251)) (node (lf 127008023044291) (lf 128655075131446) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 6051252706886319079432) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 131948911951912) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 139651667968076) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090799) (lf 6125039685380314759180) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256632915856606773254) (lf 128649974415371) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 1026915279751774252) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 9371999951612480929882) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 114359276273686) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572230805) (lf 1053967664244621323) (lf 121506572230805) (lf 121506572230805)) (node (lf 12752126112) (lf 1026930672914726964) (lf 12752126112) (lf 12752126112)) (node (lf 14564384969) (lf 1103475377529241626) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 114360350015526) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3178841) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 8855392004271011168284) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 8633995070778330677320) (lf 48933166948361) (lf 48933166948361)) (node (lf 134155788124324) (lf 7305658325498614562824) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 3288473613) (lf 10469212167) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1026932871938015272) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 8855419056655101018196) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762365821102) (lf 104463000387596) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10134659209) (lf 981894679258415176) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 8043735273822407524396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531272257522401300) (lf 136355548954736) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708437688) (lf 90170691190816) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228112411) (lf 963856087935942684) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692867) (lf 14362001460) (lf 46734143692867) (lf 46734143692867)) (node (lf 122610379350171) (lf 1103489671985922086) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277089) (lf 7305766433879904206896) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 936857586492899398) (lf 286739)) (node (lf 158331889238032) (lf 9150359765465805717532) (lf 158331889238032) (lf 158331889238032)) (node (lf 117111478853765) (lf 1117024657037197364) (lf 117111478853765) (lf 117111478853765)) (node (lf 69825364451415) (lf 1103512763743715396) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1400971) (lf 3359083) (lf 1400971) (lf 1400971)) (node (lf 1035927981531652230) (lf 9371972895929856196636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 128656283091016) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801067) (lf 7969849198544423469064) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1543675923) (lf 94567060111404) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 1035947767908483112) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 119861129461846) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 8781397857995132813332) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 972865490509791368) (lf 14362402902) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564735) (lf 128654404042796) (lf 1564735) (lf 1564735)) (node (lf 122610110881991) (lf 1103472077786349576) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 7969786163542802956324) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3227973) (lf 7969885260326791331908) (lf 1597587)) (node (lf 11208532131) (lf 7822239228152575868956) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 9371900852629469298742) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144036915261587614) (lf 7231754255613330292744) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452195) (lf 1053936877918584872) (lf 11745452195) (lf 11745452195)) (node (lf 8634058124478226456714) (lf 9150539935839179931724) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 122054918258696) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122309) (lf 109960491499572) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 1117021358502264872) (lf 3691421747) (lf 3691421747)) (node (lf 8855378520966094717072) (lf 126458467762266) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523817079) (lf 90170020102166) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111123) (lf 15435874311) (lf 14698111123) (lf 14698111123)) (node (lf 17114325175) (lf 981884780365135924) (lf 17114325175) (lf 17114325175)) (node (lf 9076798002144061472918) (lf 1103500665357533196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 7969786164642314584102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 122059347443786) (lf 13221568645)) (node (lf 29139809902597) (lf 9150485866255372320796) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486466154191170060422) (lf 8855464076158700388406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772442819) (lf 828750301493461000) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433739) (lf 3506559) (lf 1433739) (lf 1433739)) (node (lf 11068262641749675245580) (lf 12214255656) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 8855473095452583051340) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 90169349013516) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84023517546408279781031942) (lf 900819985864507399) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 1116987273641361452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134467) (lf 126459138850916) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 6125039693076896153626) (lf 17114783927) (lf 17114783927))) (node (node (lf 121506572181645) (lf 1144040758518464614) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 1144024264971190324) (lf 5033746499) (lf 5033746499)) (node (lf 16711885013) (lf 1103472079396962336) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 7305703380186586021930) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 8412679153700431380508) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 116561655005256) (lf 119310502125765) (lf 119310502125765)) (node (lf 13208400242012121219142) (lf 6494019600652427411464) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957257) (lf 1026906486007955484) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1117004865827602472) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 128657088397396) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 108861046964236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416458903) (lf 1117002667811340360) (lf 12416458903) (lf 12416458903)) (node (lf 1515703) (lf 8855392013067104190508) (lf 1515703) (lf 1515703)) (node (lf 121510330671253) (lf 8855473108646722584676) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 96767761055776) (lf 2007261) (lf 2007261))) (node (node (lf 6375858207) (lf 1053928081825529884) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1144031961552699444) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066907) (lf 16443031590) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 7674737344151785357360) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 13557497930) (lf 1106053)) (node (lf 1319071) (lf 918820090991247388) (lf 1319071) (lf 1319071)) (node (lf 125907840311429) (lf 109963377180726) (lf 125907840311429) (lf 125907840311429)) (node (lf 105785658223678075989245982) (lf 16443326538) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 80999653353768227677749252) (lf 3506539) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 8855491083462813499420) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 9150611991234194735176) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545428901930) (lf 7453367386077380771848) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403094675) (lf 11543863340) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 15301640232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396576851988690042896) (lf 125358687682646) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 936849887495585812) (lf 2007219) (lf 2007219))) (node (node (lf 972878685320413320) (lf 1053959969877868630) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11732696719070564040734) (lf 8855464070661142249516) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 135804250415255) (lf 1103490769484300296) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3211591) (lf 118760409858116) (lf 872488965)) (node (lf 11476983971) (lf 8633895967397272535068) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 9150548930943806783542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 7969660047360073564168) (lf 7181475939) (lf 7181475939))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 109955995041832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 119860458373196) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897103) (lf 81373255860236) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295408787) (lf 116553870114827) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 1144050653250650152) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 139652607492186) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 999900282413105174) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 15704580202) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 1080963973643681844) (lf 140200551833759) (lf 140200551833759)) (node (lf 66526426882133) (lf 134702523645972) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 12349390886) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 130855843250256) (lf 11074183301)) (node (lf 125905692565667) (lf 8633995046589074866204) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 9371999931821271629878) (lf 44535120453701) (lf 44535120453701)) (node (lf 195719848542276) (lf 87970057289736) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1695879) (lf 85770967089180) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 954873077803057192) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 9150666036628746534988) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411994799) (lf 828759097855049740) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429708439) (lf 981884780365135883) (lf 14429708439) (lf 14429708439)) (node (lf 101717107859607) (lf 9371765739143089799212) (lf 101717107859607) (lf 101717107859607)) (node (lf 8043744303020015894674) (lf 139653278580836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372063017957162926262) (lf 891813891624452122) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 990878240020267148) (lf 1117024658312331376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 1035940071326974004) (lf 15235326147) (lf 15235326147)) (node (lf 52232909905995) (lf 134702523777060) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326231) (lf 7674737340853250474026) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 56628540137507) (lf 9371909845535072895004) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502125705) (lf 9150539933640156676168) (lf 119310502125705) (lf 119310502125705)) (node (lf 127008828350631) (lf 7231916385199915925512) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9731940489) (lf 1080949679992307723) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 14227767336) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 82473304375316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139159) (lf 1080976068271767563) (lf 14564139159) (lf 14564139159)) (node (lf 12819259563) (lf 8412679162496524402732) (lf 12819259563) (lf 12819259563)) (node (lf 9003002017000365523092) (lf 9372026978707803340900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563640414) (lf 108862389141536) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14966595743) (lf 774704901304713244) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 1117012562409111604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 999920078253867162) (lf 1103490772168654896) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457321) (lf 7969930285327948841008) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 14899675230) (lf 1597573)) (node (lf 1319057) (lf 10469408796) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 9150485880549023481910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699612367) (lf 16443441240) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 9372026939125384740892) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 9371981927318366765128) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962027) (lf 7674737322161552801800) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 1080958476085461003) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 17046683688) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 136353804124246) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 7969876226739257507860) (lf 1859795) (lf 1859795))) (node (node (lf 10671595675) (lf 1026940568519524363) (lf 10671595675) (lf 10671595675)) (node (lf 2089151) (lf 8855473077860397006892) (lf 2089151) (lf 2089151)) (node (lf 135804653068487) (lf 16442785800) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 7969930297422576746566) (lf 1409392645)) (node (lf 15235113123) (lf 7527172387765978988572) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 9150566945342316298294) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913024035) (lf 82472499068936) (lf 6913024035) (lf 6913024035))) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 119852807651368) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 126457528238156) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 828747003226963980) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 1105972) (lf 14295408773) (lf 14295408773)) (node (lf 3557072917) (lf 954857684640104492) (lf 3557072917) (lf 3557072917)) (node (lf 6107619411) (lf 9150612001129799385178) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 107762206408726) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830101) (lf 16644104312) (lf 2214830101) (lf 2214830101)) (node (lf 12416589985) (lf 954873077803057204) (lf 12416589985) (lf 12416589985)) (node (lf 119311441764553) (lf 16442884116) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244303) (lf 108862791794726) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3473749) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 116558702215196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 7822338331533634011208) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909316706469) (lf 90169080578056) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7600842271574581133446) (lf 900805696709787676) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119165653132) (lf 1144024264971190312) (lf 95119165653132) (lf 95119165653132)) (node (lf 990906280989769868) (lf 9150548947436481200212) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 882806691430170636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145171) (lf 1053942375476805643) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 9371846803936382615596) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 139653412798566) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 108861986488346) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846487) (lf 819740897712603164) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 1035944469373550644) (lf 14161633475) (lf 14161633475)) (node (lf 1558297154224209946) (lf 1103500666968145956) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 118758665027626) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900799099506311300) (lf 3457381) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811120682653817520134) (lf 125354795368476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013001) (lf 9371909869724328706120) (lf 119311039013001) (lf 119311039013001)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715081) (lf 112155286634503) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 8634112170965712289876) (lf 14966989007) (lf 14966989007)) (node (lf 132507124760752) (lf 828747003763834900) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12416360585) (lf 14228185172) (lf 12416360585) (lf 12416360585)) (node (lf 12752142506) (lf 9371909854331165917228) (lf 12752142506) (lf 12752142506)) (node (lf 52232775720983) (lf 9371999958209550696550) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310257855) (lf 828753601907441700) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819095703) (lf 7822194192156302082076) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 16107044916) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832853205) (lf 134703463465030) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 999903583229689918) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155659) (lf 3178801) (lf 972885284000301124) (lf 155659)) (node (lf 1297054836638056464) (lf 8486276978811053899804) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907840344261) (lf 1144039658134208564) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832738461) (lf 1103496271069052996) (lf 14832738461) (lf 14832738461))) (node (node (lf 614411) (lf 3424615) (lf 614411) (lf 614411)) (node (lf 819750800901554310) (lf 139648446742556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211819656) (lf 9371927884122838220872) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108016365720617126) (lf 999900281473581064) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14027202705) (lf 128649974317067) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1117010363385823272) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 9150666041026793046100) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 828752501322055700) (lf 811091) (lf 811091))) (node (node (lf 14564139169) (lf 1080980466318344203) (lf 14564139169) (lf 14564139169)) (node (lf 434221) (lf 9150566939844758159404) (lf 434221) (lf 434221)) (node (lf 103367511432038939215151126) (lf 9372063014101892137072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203706269886) (lf 93469494558756) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335435) (lf 3350935) (lf 114361960628286) (lf 1335435)) (node (lf 3422871587) (lf 1116978477548339228) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 116560447045686) (lf 47833655337027) (lf 47833655337027)) (node (lf 1004422578034032798) (lf 6124949611188743929864) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 112710479093893) (lf 3391859) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234467) (lf 11543085096) (lf 11611234467) (lf 11611234467)) (node (lf 129207314768067) (lf 116561923440716) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 7969930263337716285448) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1220629) (lf 100059182432267) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 1053968763756265512) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 9150639020528540401750) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007269) (lf 118757188632596) (lf 2007269) (lf 2007269))) (node (node (lf 10671579283) (lf 15301927012) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 900819985864507444) (lf 17114325151) (lf 17114325151)) (node (lf 8191327264458147414166) (lf 1103489670241091596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 93469628776486) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 114362765934666) (lf 9463472261)) (node (lf 55528894275619) (lf 8486403079600620503068) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 131953610063926) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772475619) (lf 6125039683181291503624) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 3408255) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 136347495333928) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 8855464088253328293964) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203907735783) (lf 828750301761896460) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256777031044682629126) (lf 131948911951883) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437260579116744491030) (lf 1035922479140732972) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916739) (lf 9150666044325327929434) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 118757322850326) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 1080989262411497483) (lf 121506572230797) (lf 121506572230797)) (node (lf 12349472928) (lf 1035937872303685684) (lf 12349472928) (lf 12349472928)) (node (lf 16711885015) (lf 1103490770692259866) (lf 16711885015) (lf 16711885015)) (node (lf 3195157) (lf 118758396592166) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 25841275035683) (lf 9150539909450900865052) (lf 25841275035683) (lf 25841275035683)) (node (lf 48933703852041) (lf 8855355999663247949896) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 7453232278088559411208) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 10470088732) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1035940071326973992) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 9150566961834990714964) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 7305793435686459179020) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416376981) (lf 13422362631) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 116559775957036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330785989) (lf 139654083887216) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121531563521802424) (lf 6494001599448057430048) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375596059) (lf 10469310492) (lf 6375596059) (lf 6375596059)) (node (lf 55530236715075) (lf 1026938369496236084) (lf 55530236715075) (lf 55530236715075)) (node (lf 121510733439131) (lf 1103492970520854566) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326241) (lf 104465416306736) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 972886383511928902) (lf 548883)) (node (lf 158331889221648) (lf 9371720694350722990108) (lf 158331889221648) (lf 158331889221648)) (node (lf 125907571875973) (lf 1144046255204073524) (lf 125907571875973) (lf 125907571875973)) (node (lf 69825364418639) (lf 1103496271203270726) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1663115) (lf 3391851) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 8634112140179386712092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 131954818023496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 8191210127429340741640) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 94561490010123) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 1053962166686400552) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 8412697199984778100822) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 93468420816916) (lf 2023669) (lf 2023669))) (node (node (lf 972878685320429716) (lf 14362001419) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823216672815) (lf 131952938975276) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610110881943) (lf 1103478674856214536) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 96768029491236) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3293509) (lf 108864805060676) (lf 1597603)) (node (lf 11476967587) (lf 100066027552796) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8043744286519220420662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9371950412022486253726) (lf 7674476113383164837896) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204361715875) (lf 1080958476085461032) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 9371900864724097204300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 130851011411976) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182836931262867980292) (lf 112155286732811) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499315) (lf 1144042956669141032) (lf 1499315) (lf 1499315)) (node (lf 1080978823360118928) (lf 128657491050586) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147495) (lf 91269531746326) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043492070650799079562) (lf 15436144742) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 12214255668) (lf 17114325167) (lf 17114325167)) (node (lf 9076798001593970114710) (lf 16442818572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 96768163708966) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 130855440597066) (lf 10000375941)) (node (lf 55528894308389) (lf 9371846795140289593372) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093574) (lf 9371972910223507357750) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772442787) (lf 7010483398720960593928) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695883) (lf 85770966892555) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 1035927976698888232) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 9371981929517390020684) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 91268860657676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159251) (lf 900819985864507403) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503480342) (lf 1144008871808237612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430134419) (lf 128658162139236) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 828750302701420570) (lf 16577781975) (lf 16577781975))) (node (node (lf 720662262378037388) (lf 1080992560946429963) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 954875276826345524) (lf 13356277955) (lf 13356277955)) (node (lf 16711885001) (lf 1103489671583268896) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 96768432144426) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740061023700435124228) (lf 3490139) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003282983) (lf 8634040082585348653084) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514274869385) (lf 8486457146985404858440) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208400242012121219110) (lf 7453250292487068925960) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288604689) (lf 1026906483658555403) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1144026463994478632) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 131955623329876) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713616) (lf 111060070252556) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14563942551) (lf 13691314252) (lf 14563942551) (lf 14563942551)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 9371981942711529554020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1999068) (lf 12349341728) (lf 1999068) (lf 1999068))) (node (node (lf 10805829787) (lf 1080949679992406044) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 14630469684) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245001371) (lf 1103489672254357546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 108863462883376) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 13960151120) (lf 1138821)) (node (lf 10805813393) (lf 954848888547082268) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182341) (lf 8486403093894271664182) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610245099727) (lf 1103500669920936016) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 9150638988642703196188) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 9371972920119112007752) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630361895557480490) (lf 7674728314962298044424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013707411) (lf 1035922481624170540) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 15704342568) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 126458199326806) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 972878684514615316) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 14630838362) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 9150611975841031946284) (lf 1564855) (lf 1564855)) (node (lf 122609976631495) (lf 1103492968507588616) (lf 122609976631495) (lf 122609976631495)) (node (lf 3449251) (lf 12349374500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 122058944790596) (lf 1409359877)) (node (lf 12013854883) (lf 8855256896282189807644) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 9371909859828724056118) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778806339) (lf 81372987424776) (lf 6778806339) (lf 6778806339))) (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 112155286732840) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8412697194487219961932) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 82472767504396) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670547) (lf 117653515960331) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 819749693805723692) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 8486529214475047567450) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 12349259798) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214830107) (lf 15704342539) (lf 2214830107) (lf 2214830107)) (node (lf 12819308721) (lf 1116992771199516724) (lf 12819308721) (lf 12819308721)) (node (lf 66526426882121) (lf 1103489670777962516) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 104464745218086) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 122060286967896) (lf 13221666949)) (node (lf 125905692565637) (lf 8855355975473992138780) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 9150666024534118629430) (lf 48933166964805) (lf 48933166964805)) (node (lf 195719848542244) (lf 6493992579054663139336) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1433759) (lf 85765396856843) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 13422362664) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 9372026965513663807564) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485263) (lf 7231916387398939181068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14429905047) (lf 12214919222) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 7896107278036934131756) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 128658296356966) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 12349292570) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489035404) (lf 1144050654123114616) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 1080976068271767604) (lf 13624729795) (lf 13624729795)) (node (lf 52232909840411) (lf 1103486373316771876) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 108863060230186) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205152083120300038) (lf 3375461) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 56628540203047) (lf 119857237147676) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013061) (lf 9371900862525073948744) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805726941383) (lf 7453277314084833198088) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715085) (lf 1116978478555529244) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 1026937269984591912) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 8634103163766457532500) (lf 7449862223) (lf 7449862223)) (node (lf 16175186128) (lf 6051225691885624573972) (lf 16175186128) (lf 16175186128))) (node (node (lf 10805747849) (lf 1117004867103031372) (lf 10805747849) (lf 10805747849)) (node (lf 12819259547) (lf 8486466138791496826924) (lf 12819259547) (lf 12819259547)) (node (lf 9003002018649834291348) (lf 9372063007504822370404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884563640382) (lf 114359947362336) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10671579287) (lf 6715389547731715719196) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 15301640244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 999920078253801626) (lf 1103496269726875696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522857) (lf 114361021104176) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204359) (lf 3162431) (lf 15973417070) (lf 1204359)) (node (lf 1335331) (lf 1026906483658752028) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 9371846809433940754486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140202699612319) (lf 16443490398) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 94561490010152) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314784459) (lf 8855491107652069310536) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411765419) (lf 7969885227341442498568) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 1053967664244621352) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 139652339056726) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 107762072190996) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 1053962166686400523) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 8855491092258906521644) (lf 12819292335) (lf 12819292335)) (node (lf 122609976533143) (lf 1103466580496564236) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 111061680865316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 114362497499206) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 7822320292945868685340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 9371927874227233570870) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504023779) (lf 5903651732698609958920) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3020251173) (lf 426024) (lf 3020251173) (lf 3020251173)) (node (lf 1495239061920104460) (lf 128656551526476) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090855) (lf 7305604284502109274124) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670533) (lf 425995) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 963864884029063212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586627) (lf 8855473103149164445786) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 7674737329858134196246) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329101) (lf 16643981323) (lf 1946329101) (lf 1946329101)) (node (lf 104465954111648) (lf 963880277192015924) (lf 104465954111648) (lf 104465954111648)) (node (lf 136903762043093) (lf 1103489670912180246) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260687) (lf 7969903258232626429990) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (node (lf 125355399856260) (lf 8412670146501176623132) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 7896125307828606435400) (lf 48933166964745) (lf 48933166964745)) (node (lf 134155788370116) (lf 6494001586253917896712) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1187857) (lf 918820095219302428) (lf 1187857) (lf 1187857)) (node (lf 96768634421388) (lf 954875276826345512) (lf 96768634421388) (lf 96768634421388)) (node (lf 990904631520952460) (lf 119860995244116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017742) (lf 909828289194442764) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118209782210711) (lf 1116992772475125814) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 112161729380396) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522516036) (lf 131957099724906) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 25233924184) (lf 118757591285786) (lf 25233924184) (lf 25233924184))) (node (node (lf 4228128799) (lf 900805692213231644) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1053958868151468084) (lf 15235375299) (lf 15235375299)) (node (lf 1558295504352788506) (lf 1103503965503078436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 936849889374634032) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1138699) (lf 3506533) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 126454307012636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 119860189937736) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1108016365720846534) (lf 891813890416492552) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456905) (lf 112155286634507) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1144030862041055272) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 8855473099850629562452) (lf 16040730831) (lf 16040730831)) (node (lf 16174940336) (lf 84672327663636) (lf 16174940336) (lf 16174940336))) (node (node (lf 14563844233) (lf 14227767307) (lf 14563844233) (lf 14563844233)) (node (lf 12752142490) (lf 119858310889516) (lf 12752142490) (lf 12752142490)) (node (lf 48934106488855) (lf 9150666050922397696102) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773386943) (lf 7305658340891777351716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579351) (lf 7895981168451274506268) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 16643981364) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832853197) (lf 134704671424600) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 12752191550) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p37013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac227444980d611228dac7432199426e1eb909aa367012c843506180d241828d8c309229946be8b3806ea35b0adc12c51438106043c0d9819890131934018476381d6450a2e1c5c30e8a1d8a3fdc8090ff5457e0f28061068a457a228c06b08a146ae315862d2353152c2fc48718d821e1a412c8711049469e3d687d7917a1f5a8d2c10d0289468e04581fb232146861279072a33f07c406e519d845a097a8cdc1550b55466622185aaa32f0c0c374519580ca012c03e47bf8a0e1a2205fc7bf017d464e08384fb01b94646083918f89fa037241dc83b0131463610c83c6a3170d143c9518990661e82885c2eb2215461e41a8843917e210a8c2c08d05ee0372256c08f095944b619280dc8c2b1dcc30a4b33817e44b40a344b1811e12c2594cb2916561ae4599518380d20be406e518188c61452006c345001945fe01a8098a2fb1e943fe517b89ca01741e6845d08611ef63de80be909f213c28b517981f21bfa8bbc3030d0a1ba23dec7bd0f4a01ca3e1c7c3017d45d602e8146a26f1e9442947b98f7202fa453c8c1114e1c3288bc05d052600e403747f18f4a202a006c05d226e21c43f88279001a000c88b513780ba1ea43e99136a2e71dcc1ca48239132208a3edc7cf0fb5447600980bf223a1e32400c871100145c617e86e8905b22b4416516f845e0b6a41ec827107920ee41d80bea2db0144169916b845e09623ddc7bb017d447e05f911f033145a617e86f6a2cf451c1035165845a1f728b1c05d01c2025403891618f4a1ec28afc111028944160349104a2bb14e42af429f810a0a7a8add15105321fd445b515980ba03a40ee8207028a1f3c3f1515790aa209c3db47b5900221c43da513d811203e416a913ca2ab0be414347f591461fd28a9c16307851e6e3cd885ea20b0be488251518e5a1d6a8a7c8c710d3230443448b3916a22ca3e0c7c1017d216646088589187231446190e88f8f1f1c45f87a2a29b13fc06e514b8a1618aa3f4c0f50fd1452611682588ff322f43fc47ed915a1fb28a3c7e30f4b22b43d2514380c20a548a1514580be02fc896814ca28700dc03747af917e1eba8a0d06b10ed44fe32b910f8e1a443c43b513d80a202b289dc7eb225722fc3fd483b8f7222f43d6431581ca0b1c18a47e98112011c05647958d622a4a3c5c7e90fe21e2c3ca87a1107644aa89cc7bd017d44ae8958072906f22b441b513780de00040a24317862e02fa89ac095062644ce3d78809917e2022898c08f225f13e406e47938f2602fa3e7c8ad0f9d44b63e788ad0f791e4e3c987be862f1f0418b880d8f2a2032895c005086144a635c8b468f9722f43e5512780de442605f91090f411f76182806906a60a1a3e8c8990fb91e4e3c987d10289444e88987e8a24b078c0a25123860a0d9a890c8bd0fd11f6645f87d8906722f4419511f8fb2447645f87baa2371f7c1045119817e44243ef47ef8fa222643f75117828a01bc88ac7cb222722f43d0412f840e04bc3f09111917e1f1a887c8c5114942660479098a21b1e543f8488f918e098e460888e84b7096c00d8262a217089413c4807862602fc4039109917a1ee2883c069060a441611682869143232c37887998f322282881c72d0f3e1dda880c01d21ff00bc12c5083809a420a87ec0ff065141b6396906ca1f716c43ae50f98d8e1e0a87bc75306da055c1988364903b1ca420286030add1e763ce881ca1eb08dc11c8722a17f181c85f50f38e4a17243b150f190be1d743cdc79b11711e7e3cf88c2a1df055c1b350ed81421382875c72f0eb143a63968778a1cf22c4408c8c110211e7e3cf88af0eb943963a3872506de1d9a871c72d0eb9438684e803084bb08bc028825ca1bf1ce43bc4817918a205a86ec13b03a1436e39485430b82181409d8570a1b314e42b050d78bfe1dba86ac7450b8e4332869c32d04e20d22454c8a90e19216e45a885aa1a31d043c150cf90ae219e4628866a19b1c943b147978f2e206c1a550cb8bb61c3443588b5115121864628860a1930dfc1c083350569431e1e290c5864e0c7c06e50c3805600b432850c1847a0c0c15a50bf843602840e950bd8e2241da85dc2ff056914ce301841109b114a629480c90a65197e393865ea17316cc85bc5370abd42d600c802d083542ce118822f070542c61bf8383011a08bc18082b4a15f0e741bf45ad87ae16b2856c08f0a020f5c25850ab8a0e07fc2cf8626903f22f440f50a988b63a82850d08d214216aa853c06b08961d3c22450a59072428e44c87d0a14307d4846874b0c55427e06780d50061427611882330e45426e03585010891426628184b0a12f1d043a28624a12b1bdc37f82fd2127142c06e50918e2e1c742d4508f89fa42360fa86268ed31d0c3b4476b8e4a1daa845c7250e821d9a844c4fd0a61421e03280ff00f9421617e86e68b5b023c28084a88b4f16b438c85a6a0fb023c1e8907c8c5313ec035846b079e112a312c62901b21892841c065020211e403e508189fa18aa83fc06509f611cc225507d898a13e4254507b89f611cc22450798e2641de303876ea0eb123434a50738eb6195c838c8b110f3230443c506f891a177a836c75b0eee22bc835c8c5118541a609181aea0cf33bc2da8d1aa0cb1ccc3ae50638a8e15240185061846a0bfc147505f986216dc60a505d84e20a6282dc5111985) (ReplayFast.packedGroup 6 0x21b444686b10d221c043ba52e781f202c2972c397065e0df2971c6070156075a970c50b21094b7e8358774a5bb0dcc2e6876aa5b718cc32b52d98cde4b5e4398876a27f18cc89f52d58a9617d2969c6b10eed4b4632f83e30abd4b3e39283daa59b1c7432f52cb8c024722964c5450add4b1e07d852ea58b0f5c22552c38caa4a56424889088474a5426044198832007421152c181f602c295fc053099a4af61e8841aa5771d1486652b98bfa15142b852b790b221e432a87070abd4ad630685e0a56714dc42c855ea56315142ba52af8ea616ba956c75306c94aae20592a98a8615ca1e9c71d0cc2197c02c83d308354a9e2a18570a54b104433152a38ea6055c1b252a185560e0a94fc6b10d294a7632086a2a5371c543b752998bfe127c2f952978c86197a94ac883108d4a4e3a981570b8216a2948c40b0cbd4a3e322803090a30fdc4158850a51b22c43ae528b8bfe4a26393876ea50f1804942c1a50be94a0e322864300614a062a285f2a4ff021c0428694a25b0c74896527d8d9e037293dc13b0ae149e63c292778e1e1dba93ac7130edd49ce19183c4a4e30aac352526f873a1e12936c3230dfd49ae0c081d0a4d31904330526785560df2932c84b10d9498e19186faa4c308bc15a525f810e0214928525d873a1e143c1837d0606142c371525b8d2e1d6492cc8b31121495e3be837ea4ab22cc3ae5253873a1e0a928c6350d2d493e29c85de801344e4004827aa49b021c27887b8a497022407b80dca493006412c52478bfe17e2922c3cf08da1122921c053015d490602a825ea47f1ebc41a4ed981da03840758ed8a47b10c491dd18900e5463e0fa8105231d48e601e805f01c648d445292378f961eb291ac1bb012948ce393825ea463191c351522f8f8220941c9522d808e02ba915c2fd0dea13fc37152298c2e152c2f952278bda41a2912c74b0f05488e04a91e3041148860f483450289487e1e7859f23b91ed617582250f69487607380410976026290dc32901b614b290cc03900e520263278808a42f194439152158c061ca43b743db8c0a1dba1ecc3db07b21c8a88fc08505da447a909c345021a442c3f78144a4230f5420d520f89f6112a906c471089d482e43585d8a4131b343c052078a721762902c2b704b5480e8898278a403019c0fe80dca2371f2c88d51ff8c82197a8fec6c10d4d467e033919ea3f7036c29551f9865e0e0a8fbc39b01b947d617d8201232147ce1009092a3e31b9c37291ef8c8e1aa28f6c5bd0a8620728f5c3c9085d47a636180dca3cf016420d51b183fa019c8d851e58412025c8f1c7af0fc1471e28591c6a1270c2484951e18c821aa28efc7c90f6147762838448a38f1dfc8e348c5858223128ebc0ef037600f48eb51db8976025a8ecc6030ae1475e15e87b4a3ab00d403751d389f611228e8c1470027428c00951cf89f614aa0e6c0fb039a135405751cd879e106a8e5c02f08394726392876e909f1ee442751c786121b9a8e2c55d0261470e8598258a3830f3c22848bf8fda22fa8dfc6030edd46f6889910aa3771e9403951b98a1246961e7844aa32713ec22851818e961e028bfc5210dfd45d608881db22c71eb43eb8198a26b076c0d98037235d44ae07d84d3016142a61e7841e918b00fc11187b5812a1ed415048c183961dba1eac3d507a61c8a45fc1e709d244e2456c0e5007e0b1c45648bd820a14aa45ac53910430fb42af4369a25620821b0c3610e360da23ffc7ff10460e4a456c081226920ee040883a8f17018c3c548ab81da460230ac4f70c2922a60409162914b07748d248a380d6464a44cc1dd22e9224e040917e910f119c854407380ba01ca037c05d00dd01d602e807480e30174038407780ba01da0ccc083033109e603082788133020404c42a1810a0a820cdc083033510ce03184328863018c218409581020252248c087092110be031842e886f018c21b443580c610d213ec06104f909fe030827e84f7018413d414d80be05320a3c05f028d052602f81488297017c0a5414580be0512247c087091d025e04080968137020404d4493810e124a2e1c7250b8521ee45a88a890eb22d44434863916a218a40dc8b51035212645a887a908323044244805918220123c7c8ad0f1d1f2645687c88f7322f43dc4789917a1e22414c8bd10811fde41487f690df21d4437485f90ea217a426c875109920fe43a883e911b228c449488991462222425c8a3109521f6451887c8f2323143c84883918a2232439c8c51105209e413887290ab209c42a4831904e20c23f2c8990fc91e3645f878c905722fc415470d91561c323c8c8a50e19004e3c880128f1f1e3c009478d8f1a004a3c4c789002546be074805d235d442e030910aa36f0444892c05f2249450e0ed9142a2ab01a48aa50f38e8643ca860c08d218142ee04690ba8ed31c943b4507b80d641ea844c105211112a604784a88167022405940b1811202c2330c7270cc10a1e03482868957023c25544af811e12ba147c069051d0a2e034828a851301a4144428d80d20a3215ac08d056915c63948570889701ac225416180ce0582057c089015d02b604480ac8ccb1c9c33246638e4e198a2bbc7290aed15ce39485728adf1ca42b745758e5215d203ec06500f91d9639287648ecf1c943b35069811641a20d7c08b035d1136035844c889f)) (q (ReplayFast.packedGroup 6 0x8a409d944591ce0e2449e5421a07e119c82042298d0e114c06a80c32842117422c94471e4a511478f42278452089c3c854558eb2514e3c888ae800f20e441b90a32272001c0a3545180ca3aaaa27c63f0cc1513600f80150c06181c0a054058e3a1c5c2d548b9a80a39aa41fc83f1171512e890827a886f114c06a80c308b2117c81a905120ae14c429584b3098a10dc825542b8ada1dba21bc3cd09da03540688667280218b431585790ba650ac21b468780d63c8a341c6870e2e1a0aa24c603254d511e01180150e521c9c20f8db6a88b4ffc295544388be4042a20d00908b24042a1fc459200950f60359010a87715e42e851df810200d404b87b10f5a1e943e787b900de09b40a24f518376477a764d43b1ea206e4764543b837606cc75f543980d64102a1bc75f0f3642e2a1ac74f27e950ce3968774a863127c351542f81561382a16cd9d0edd50063a49400a857461c2475429879a123a99dc1e32675509e068801f284b41dc0d751438a72157c42b88672286176aa07c74b281d38fe2fe876e9c47388c71281b91c7d388e0dd81b31c45477e04b91df0261508ea0a8e7ea843019471b523d8022000c91e541f80ce019471e4e5580ca3952a0ec7410ec9501e1b98765280e4072a0dc03b00e250661fb882b0f45505e319865492c70c8c1e348db92c604ac46d541588ba118c800523fa47e025aa09c74706de1d92887c06b00ca410c22e8eac9f571d0c9fa4f7f865a443a732ce651efe0a5c7d5541192d216cc4c64e7985220a4c73c540981aa034403580670c5a5024315510f8c664b6c39e910ea81f01ac03385430b55501e06a80d10e8a501aa06c957135e09c4481540b8e824332a04c54b0b55501e3a0862c9d1f035406190d70a5538ee03380651c760d147475405852239eaa01c601034a0742a00c06b00d21b1c34353ff89a21dba7b4cf691ca94ff61ce83c4a7f718043b753f980d2019c1d693f7865e0daa7c4c29505263e229fac06b00d24fce31f8684a7e3008412f53ef8bd212a29f6c01b050d1a8634f86a10cfd4fae3a983d88f171e2c13d51a7865e0dfa0cdc0e703ce06e42eb91db234e066a9f4c60103ad4f9e1e48457085d46ee179827a90a714548dd8852a7cb00740118029005e418c2b953e38a12112a9f0c6470d553da67b682951ed14f7e36986470cfd4f7626693db87a212a20cdc10f0372066a9ecc74d0f054f5e87a8286a2e707b417a9172a7ab078c088814ca7a70bac13f53d180ae1074210856b090d4f3e2ff849724514f3607a807c8d37141434d83df09554f2e446886ca7930db41e153c780d20a2401380dca78b22c443c8654a7871b1c9e0c7490f014efe2a193bd8ea61c8a8c9c485232612229ddc709067d4ee61f893b78c6a1952873c74d07461e12409c3ef0ca91c16382887d0cae1c04384875b21ce0cfa382c813116e0cfc382875aa76b1a444478774902b093c19f8813102a21f442f86570e0e15829d9c3f1256d1966383855b0cb14ec631f865ea75f213443f53ad8cc2197c02c92bca757190415286a4a5871ac431a92c30d214ea635786390d214e9e05582daa74b0ff42078030a747014c05951ef811e02348f753a187824e7e18586f0913f212444f539d84e23ed29cdc127067d4e663189072a72f02240458219039d4e567e98ee3057a3f8a87cc74921f14e4e125865aa7231444377538f811e022c30085f6a71b1d0c3b2538b819e032c047808b0e321d0431685faa71341ac3bb538787e64e16386938390be157a781c60709b93bf635687769df717142d44eb39e063bf40da8eb29def3bec1488ef6a7031ab43c1537f8112005c046802704be0b729bec089011a0b6a9bdc73320e54de6044808d06460b6a9bbc74f23314dd631a8656a6e712343485371891a17622dfc5bf25754db6047808b0bfa4db29b7c48d0d2d4db62a285f8a6d7005c9b4c02704b14d9e0448017011a009c3b7923305b94d9600b9363804e097a45dc8bb0eb54d86047808d23f91e5e3cb88c891771e7445d535fa3660f1a9aec53109b946a6047808b23514d6e01a807122c2224a9acc21907854d5e43d88c8a6ab03340608328a6a71b0437d53518e8a171c3b3534f85fe08d4144534d85f24d0a9a5c05301614d2657b8adf07de2b529a3c23b047a1c8a9a2c723047a0e0a3e0c08505c61f029a1c22d05114d0627683cd086e461c249533f820e14ba99ec06104421e2299dc11116654ce625584b10bfe4b5299bc0e501de389299ac04f01f20b4405853338e6a1dda998c103265f07cc06e532d82064cae0fa80dca6531424227532785ee1a8c15a53259dc600f478c48c3918622ba991c63520e54c8629c85daa63f196c98ed0710eb54c36033930ca637152c94253198c6a196298bd30301ba022c1c15315a4b21a4a989c6f126231e6445b530fa29e176a986c06b0b4d0d3e2848780868f0d1c382834ea61700d4984c4b7012d4c1e0f1811103314c162728b32a38b010c8e25303811a0c0406e5301852a3b3a97fc305050d1f1e232855d00e21f1c09852fd8f1a1e8a599c05f16651f6e0f181990fb6051a8bed17d053d4bee112829ea5f3016401852f78c924bd63a88722a5e70c8405182da8ff70b8c18987fb053d4bc60fb811b02c14bbe2c692ed8a0e113a962c50125894bae349838d053a0df2974c86f119a) (q (ReplayFast.packedGroup 6 0x114c6cc856912f224944678899280e50ea492c023002a106c2598037124a1f326ccc00d08ba254622c9032924b1ebc8078ef091b3515c703466b8aaa1c8a21bc00d12a2236422980d501862494295845f287a134422e8069004600547e38437135e19aca0749518c16160c986898c924b514400648d9801a514411488d9001a15fc093845301aa030c295898d00d6019c2d394490c16501c4be85b913792366114812700ce01940c6800d28a201946cc80691cd2099c114845301aa030c29583b91d1a1dbc1a2836d0432180c4a888d9025624926e3c7190e420daa133c06504ce3a22139c03d010204340ee900f01c61ec43d687cf0f1e1ee4139814493130354061898884cf003422980d5018601ac22e826701c2510480b8ee31313134c29549798046005426b8f2084cf003422e901700d6510422980d50186099c80a84c50a55099e0068979045201a47da87631fc6019c79b810d006e01bc02d808709da0f3413387cd24423ffc1dd8f6f114a077479d826d2271099e0338f3700d23ed402d878d04d2099c3c981dd03d23dbc1dd8ffe92f3003422e8229006e114c06a80d3018601ac034806700b600843d087a310521ebca208fb51e6e405c086852b0966131426990151dc613b41e6849101324ffc34582b7056a3f4a467c1eb0b06051a006c06b001a40423fcc5690edd0036006806b077a3fbc006822912f2233c086806b00d23ef43b187a10f9648841dc902287cb40bc231903e801b00340358f74801b01ac033800d07ca1fe40ee8f408ff325e411480e900d601a410487e30f4a1fe43b18fbc8ff301ac7f743e59dce0edc4bc94470452233c086800d00d645641a29022803f14dc39889890eb100361f28979045203a4061806b00d2019c00a81b1037606cc00f8fbb1e7e3bac7ad81dd015a0adc006913d05a23e6c7ea911704420bac8be400d80ce01ac79f80691f763fb47648763052a00343d090210ff20de497d8fd4803f08a40d8897908c6371c0dd806b003e3bb2790c5690835383e2ff84dc803f0f944bc8f210186005405780d1003e06bc2ff806b099a383c3b74f218186005405780d1003e06bc2ff84531c6a1362764c06b05ca0bc41758fe506f23f326e3c1b3036201ac06180151b8e3b247ac8f21015d3b9e114812700ce01940c54dc18f5e0252467c06700d63d021f2c979045203a401b845301aa0344061806b003e14ac2599447289a37043b786030c0e17fc26881af1d92233c4708ee707ca518c3d8900f1dd9518e074803700d6019c02d87a500de3d0479dc7cf021a2294134878e9dcf01ac0338ee71e763d648ba900e9b83049c229806b00ce1c9c3b694571b8238146d481d7021a06ec7a883f111d9513606a80c308a614ac03584d528c5511e03580691f79403e0dd900ea7ff0214112878ca5bf00f4807c0e3012d402e3a9836aa00f00f40dc81308337010c0cd5001837647927aac03d01c63d4278fc71d0ae925e6032806b1d411a1e3018411259a15d2114c9790d0e08a278ac6030a8615d2740c06b00ca3a8474d84551d51384698886ee8d0f3c547088e810d0d3846708806b28813c7616380989e2f22dc3af46118c22209c3ea4f1588b238444bc806b2882060478f4e1192f2114c06a80c30046005478a8e11083615ac78b845d0a563c9278bc06508a6008c00a841b0ad638da708ce1112f2060478b84531e393c8626b876e9e3b515c9ff8f249e2f3c54032845d1c6d3c563438e111d0306044bc4e418d6619b23cdc79b0ebd38e603580670e3a1c5c2d7483f88a638e2234c83f08d138e606a80c30a56134471a4e1188a6384471ad4570edd184e3ea88270c253846229945712f24b7c0358023002a15a420d85ff0996509c71c8e11201638d47aa4e3980ca008c00a85690836515c2ff942709963a047208e358bae265a708c453004600544bc85690836181c268801f08ba050478a497988a603540618e111c7225e471a8f1709a214aa78bc06b00ca3c5c73f846520013c5e22f84571cf938d64bc8e391c22114c03580651e2e3a14807944708b2401a4c4c79b0abd25e671c8e1125be182c986845301aa030c29584d10c06262471a837312f138d603580651c6a3c8422c8f1c931338442298e3901aa030ca26852a92f3114ca08898912f138e696f806b1c725146032946528a2116c754545fa05e11948204e1188a601ac3b7945728be51a470884651c0951a622c845f2069383e70784631c09519622f9464a8cf160c4c64e39a842182c986806b00ce019474f8e390afa2632a32c45d20a1518e709876e931316dc2d98988a8c3230c8a8545da8ba3a82a2fc06b00ca36646ca84571b25517622b8e9aa8b7077410654598da21e0aa2bc023002a1ca4393841ea88f008c00a84d10ada106aa1cc1a5234d4fe63a693f8a81f4a2420f52dfa80e26f4a1c92df0b62503c4d7842d0e5e26343ac88b110b2511c22c85b10b82515aa23d2df0453511c11454578aca25f2a07d2df0452503ca23c06503023a22a07d40708a601ac0118015030251042b585d1286a107a96fd44728ad19aea0389bd085a19ac334898d0eb2503c45792df1381515ea0389bd00ca25f42dc8eab280e26f44be85b92872114c011801508ba50f420f841b0e4e4ffc828543d88b240d2a1cd407137a08a4a23897d0b7250e40c0943ca88f) (ReplayFast.packedGroup 6 0xe8c9ec4e8d84c622743784e8b8b8a169a740c24b25b539ee17c828c9cef00ac00c825e9ceb0d441454e73845a0a2a737c4a923c139b637993110ebd399e39083669cc744540384e5f80964522219c3c90865395e28283030d3e1b8a3c5d23d0f15395628582010efe18aa729c22527a539463a5854b0c321692727c0550281392680a901f0d1e3f4a721c3f3263138ee1c4838b16990f9622e83e49c6b38b464e86af194538b635986b1193138a63a8863f0cfd389e1c182cf2161221e7138ea9110e3aaa713d46528412b4e1f983f115a5389644f86f09c47019407a90929b7f03d491649e993f628141f989fc931315142fa497981ce13ac41d49258e460f54482c64b006102e639680b891ef0f3c8e948f18d3e4ce2476c2352175238e28185ef0c552266326849d0d4520fe41f889913ea093c50248998492092c50f483f93b227a412889da8dc308b414746df8dbe036c370480185560b623ecc6b30eee232440d887506921c2433747bb8c664b6c35992d88f3f0be4144478d80a602b221bc72f0c664f143ad427392fa16d44c64267a8a61d6a006c66923750026004800d08a6099c22c845d04e610dc3b780670f1a134479e478d80ce3d1221bc45308ba019c06a80c30a563d12213c60703ad09ce03394571b7d099e004941e8453180c2ba42278e261c3c2d741c1838202ba05cc79f0ee9025601e9000801310dc1148267001a061c00480b9044e109c04a806900ca016c72a8e6b1d4a12dc139442ba6261d6204ac22904ce10dc00480b9084e061c08680950af210ac0ee80f10ab722640a3442b88a6515c0328e2512f21dba04ac095086e099c0c380091ca9025600680090172109c06a80d1131a10b42c189af012a14444dc910f280218b204ac00d0452002405c842711a2043402d8095131210aa04ac229001a099c21b80090172109c4b780f103ba139c0c38127037a239c10492e30fce025442a86eb0a3110ae07881dd124a0832139c03d010204340ee80e304e6403a213c83f00ca3aa2113c01508a602e40118427086e106c2b48226884f02e4265822684e71ec43d787cf0856051c05e842704e5089e2298e35017102ee2f781ae8173002421b8267030e08a4086800d08a60354061806900ca016c05d88010f76089c72a81dd0a5612cc26480b91cc639d471682e501de06ec96f87af085502e622980d5018614ac26484b303ba0434032805b0792010c2ad80bd017210ac3d7900f1c61156e06a80c30a5613240328e3101aa030c29584b300d2019402d82731cd509d62d785d0844f003421b800910021eec05d8267030e08a4086806900ca016c11387d909da0f3413a8e631ca239d474582e503ba03bc8c54275821a01a4032805b008609d47238e4b1c9e0b940f49221068a1e4c3e693370f1a4ffc1108e4922da391213ac043021a01a4032805b03ba09d47398e5f24420d1417887cd0f261e349ff80e3044239b4714916d1cad09d6021845300d2019473580ef03ba043406a80d10186016c17291390f26156c79d878f04ea15e42c18e3b0c5a14c487c89048fb301947524227801a10dc00488010f7602ec133818704520434034806500b6089c7298e671d2a39dc0ee83c9008603bc172842b0fb24ffc73783791c8606cc983455b83ba03bc599442984b2198a113c00d079a13b41338437001220043dd81870452114c06a80c300ca10a429584b309be39ec3b686070bfe180c02194271c4623842ad83f111da395411385c7280e160c471422783ba002421b85b104520434229806900ca016c2e888f70af250d43af814711e222bc3e6872f0f5e1e3480782271c4d39ee034806500b6398c72882731c5910a622980d5018614ac26a84289b3303bc73d498980d2019473d82e51cd51eee3dd808700ca262426a84c91b2e1dba4c4c45301aa030c29547bb81020194718442b8f9a10ac3dd480180123a023e0c29f10021f02492c7e30fbe1f3c3dc842b8856051a05dc009086e099c006822901763a0246cc1bb0faf038c91140bb830e114c06a80c300d601a40328d9d01761bd43418eaf08523a3c29594270c0e135471188f10cd239aa214c065285902ee22980d5018614c204ac0d301860ca2004c0090852003422c843704ce061c41f8f72801310a400684590452043422980d50186016c07481dd012a14ac29884b309a2135426388d90012366476b8fe9037613b48ef40958852003422c822908a61f5c04a89891c161dba04ac45301aa030c29584b30a62016c00480e908b200dc08689251b323b5c04a80bb1f1536660ee80e9021a1bd47749039037613d48ef492588a638d244cc7cf0fc608323ebc429001a1164114843708a603a401b85b1021a035406180690a5612cc44c88d9098a3b3c7e0900f1ea213b41e687b10f5a1f3c3eb8829119e450c24748d980d23ee244cc0d5018614ac03484d31f7110a6006892508a6116422e88d90edd00260ee80e9021a1d8c14a82e50f421e943e59121113210b42158008812b06ec04080e9006e016c00a8021085201bc6cc87cd0f5e46b404a4d9983ba03a401b810d114a22641368269084e10ac88e44298376077407491668177020411080bb222e109c97e40bb84420a4c04080e1222e1e843e59121267a051c21480bb04f524960068267086e11740c38f77001a117421b8229021a)))) (q (q (ReplayFast.packedGroup 6 0xf4424a886b212603744598523294a438aa68c60723923582a67c8db14f6509e1519426a97f14e4a5f54c182ae3a2a92dc63524b5509ea608323284e504401184b0a99b065c92754cb8c0e4722a62c5390156181c047848b1122225442d886f249e065c0ea81270ac60f8c84984f90962008ca6254c98d624b0c37783e30a1a424aa63c7330eb553160e981052987084406e54c18156181c04785050962008c1e890930a4a03743b7819d0e2a074c0f9837ea97f1d74458885910d215849278127032e0752a5ec0d5096152ee3039288a9730f8c84954278156181c047832324c650442628525284e067406e54b78e9e1692133c6390e5e099a9e2c6390e6a4f12a5ac85f10fd52ce1ef949aa96308f41178660a95f16e452154ad87122a12a55c389150552a691e9285a50a2322a53d4a1192552962dc8c8ca94716e464754658e3a1c5c2d252fb8e6a1ae434c9465111a0e3497d54658a7218e439a86991122225443d886f0656519492754a1880e4ec2a4fc365293b07dc08d81aea9370f4432f54918e161582a20c1050a6129ee53d94410916476c14e9490a9330e245325497872e469aa4ac5050dc92a6e1c48a9aa92352444948389150e2a14a478a82a92722c43ad549197f630045ff8bfd291f4a7c3968f3aa91b22c43af51db873a476aa45c38d28cb065c1bf543b8c7e51c253dc7250ede132ca32850509f2236ca20943b14f552260cb838d10f60cac1bf548787122a1aa41c26328f32274377543b8cbe1c5c9e9c3730ec948f639a86b30ee929ee392876f099650ec15382a3215a0a74245947b282651cc9e99483071229a45468a9d152629ec51d8635275214e4196873d247951cea099478a7a72f64a398bc327a62fdaa42c389149d520ea3686950712224453e89e71092520631a8ee8a8ff093c96d547da5b61bc4148866ea8f724a45fd4cfd99fa340aa3cc2870d0551de1d58364a8cb236ca3254718e8619fa67ec6b319f95196258802328ca0c84a389184a8eb1ac435c8c9aa8e7173c23f5471873651be1b98215078551b635886b91ab151ae35886b919fd51a635886b91811519625880230546023ca32839b06e60f02a32c0dd043a0dcc1e3543b8e4a1d043c0850509620f741ef943aa8c716cc5f2545f80620cdca2bc54f0e45514e282851d0ded4f4e31a93d32771433e29c924f219e157aa28c63527a61952a26d2772411511e3068d16a88b0e34a30544191b6507aa1ec5cf219950ee3a0872306ea1e12a1ac71b06fd50be1d89278909f03cc427542d8c6a4682a10c01d04bd507e151808f064650442588023005a0f44a0f9421284e131c37f54278ede138438a852523ee0dfaa10c3232822023c05184cf01ba1dbc1cd871506fd507e1bc81af03de0f12a08c51d279b141437d48dba79a236a728c4431ca1503e1278704a7ff0c8416f53d3a52a1a5a9e6c5ff034a41e42fa53c5a47a1a629dfc6af1a01230e461875ca71710b433646998c721ae434c53398d6202e299bc22f0cc54c361f890b891b7236c98653319c5a327a98dc4070cc54c362ff9307a4ea17d2204c40909c14bf644692fb91961dda96fc41525b3095c33152b58a42101c241528591664542922ca9b0256341a91ec87b112148d63599332a44f0c0c37d51ad83de037246dc5ff06f21dbc387878511b523861c48a5c91b70a9c1bc81ad11b6125c24d808f09660adc913944511c200c406f8107020a040429280332359489e39382a7035a236c2ff849709360a74047848b09c20f8ca2288e10062016416f8325246a24a41c48a7d13ce093c913523597ee2fec60092c317f948b692c90eaa44f18d434b8ee79dce2242911c72d20e5484e0c7847b0315477e18186f8a3b71e1c3c287491cad475e3a08784a3a704540a051bb845e097a8d6d18b1ba6380c70f8daf1bf6367471081e105ce0174499c4f71075236e2ff84970936133426480a90146236a494c3891501238615181ab01b9236e46d808f035a0a9c01888e1071224ca46dc2d1125206b40a085f1011e1dbc38788daa3170c0c37248db86f20f141e081ef030e060c0b685a90546037403580090902236ca088f26a2fb1cb43998bb892530b441bc808f22fa07bc1e082a3125203728bec379078924a60358065030e0024240892890a703b4429511f83ca447a478c50511e1025607180949c831cd4720516781d208228acc1e92425452617191d687cb14341f24e238112388a803c10f200d3c7601f8f1ca28751a4a2f511d8e524efa88bc0e723b5445617d93308fb704443ed510f807a48d2860c53d256942ee176829e8c2b07b430a48a9806a22a27dcc6011f7126262fe89889ceb08dc73a48e383f6238a05dc1fb0175403e01e900ea127181ca1750398e8a4e2a810c6012635229602f88a4912703844495001808e4f327f6c1fb244d073602781cc8d3b1a748604f779eee3f940584fe9895a12ac1ee92849fcb006c00e8fd5856a3f3606d84aa9f7718e434b478b8cd21e2a7dcc1a50bed3e6e0d285f51f171c841c14f77818e032415a802f09553d6e285830301b93d66283858d24893d4638d837c9e7f0e2479f48f3871223ca79fc38711a53cee4488f2191661d6a4c4c1a513113bc61168286923b0e1c48e4eeb865e0d8a774c24f0cad3b9e42486569daf16f42b74ec98e92494a74ac6ad1d1f) (q (ReplayFast.packedGroup 6 0x16945f255398c6a438c458887904c6195c15f9250aa6f092c8395535aa6630025d2c387174954ce1c38b92aa630b241918a59092a12b2a13d427274d1256a778495274d54be1c6832b06f954b62909092aa570a7416e5529805e0ad2a91c29d2a453f961c48fe4aa4f00ac15a55258e1e1c4433f4fe583620b249e694ef1fc9548e0cb832b07054f369e684acaa432cf41c58a16aa3f0e74a76551d853a4b92a8dc32f25ca0e5c3a3836f11da0d8aa8cc24f15650b2e1f982caaa27006c8aa5501871628429e9c74327a553ee3a3836f06c5287e1c58a1ea96f06ac1d885f50e321e129f8c873115d4c1e319872f20e52816196873d0f211a6e1388f848cb31cbc5d942c9a7e20b2434d85ff0cb24c1c502528f8cca198420a928ea2d345a437f5171a2e21bfa92dc71f2161369e197875106cd0b2634d85ff25120b22486c5f10e450b26164890d0d3617fc32c930729fd235692d92e48593243434d86590bfe4c1ca5b85ff092e023c4fa88d50ede1c4c2fa81ab218a1bfc26284c90a42284c1f88da7059237caa5bd4f1143d496e14e925a97b723b4775490d8cb21a6c1c48b4917b618d42ff8497011e122c1c5876f121a1c4c2fa81ab218a52dc348889110924ee48bf8b38a96f023c48690c52a0551c63a784430b4944a68948b4ea8a3152c2d2527998021ae45fc48958e821e0234dd2790d352136397875a8d3721347cd86590d362254502cfd5142d225634d8659112927ee02880b2912b0e24a28469b909a3e6c32c93f10d36540432c9513112927a61c38a0c912b19644268f9b27e21a6ca7989e90d3653cc1c389fb140a283450791c90bd24b9444a8383070227dc463871f071a1ce43bb86ad0d7251c450349e9870e3e6c4fd8a05141e27a43968437140e2254458875d0b6216d4a5b89fe912b21e444a469ba9e6023c2458a2913ea288c34d8727085212ac06d84f90a0a545c51086b92a1e22344659333071a43242f4876e8d37122c5118a15143e0fcc31a94fb0caa0b0c34d4f9b8c023e6aa8bd44f0d061bf47149104a7e30e249f855158b6a3452a89c4292a2312ac9e6c505279910a6017801d0851543e31c86b90d214fc632c8fe587162d0a5edc38b1689213632c884d2a1e3f945ed4fe9870e2daa7f2d4f11fab0e1c4fe4bdb8cb23f549f88fe51eee0a74a79848b179e2f7c50b8bdb0c023fa40d281d30c6a494425084f903aa224421081771092204c0bd84811779543e1c48659109a51461c58b3c909b19647ea93f1053a122ca2894f12a1653c4426947324a222441c3884913f6225641f8e42909b28544fa8a1f07e64944165c891112a21244268e4305961302a85ca232a030e1c50454ff870e280aa39c3871409514632c8fd527e20a74245838928a22d261c58b48a8a30e2c5a2945116753f56015802d1fa94fc67f293f1005e10a61ef83d108514fc625594b1213d4ebe02880ae8cb34fc4a78865906460b6416d8051015e03ec37f4a9786160b6a34dd3af0981196693c8659054e4fc454b94ff059e19841ef869b09564f3627c86f6a2ef023c9d2865f0cca0f7c12b8030952f2a5ca27802d059e29642554a978c7e198432f825707a2427c2554a5ba96612aa52cc4f92799196632c947329e2238232cd27906460a9c15193f10cb247242f4949722ee53fa32cd50b24f251cc191829d27e253cca78848b14b2296c1f99501152e2a643968437151e543c3ae88b110b2159419e8658aa1f16c42da94b714dd19663ae88b110f2216432c855eaa030e24a394a5b8712295252cd2510712224444a8849109a54044598a5922a2296aa86c36d078145dea799176aa1751cca789509871229f293cc39d24f21e142f495078e3642baa39cbf728e62f62a81c6ad0df151ce9f8950317f545de3a1917728e5541627c84aaa96f152ca5b550386460a74245925111222254424884d17a654061f98e430982090404882dea2ef141434d828722ed53fe37f86f909f2465aa7ec3f3216d53ee50a8a1f28a30fcca2854f98b8a1692a7bc74f0cfd53d619792f6a9e70f5c28084aaa9e31804983c1a5260d53be24a93f1282153b67a88784a9d714e429b8d0ea9d316d453554e7a5360e0aa72c53904cd538e2da8d18a8230c8c16d9411099e1dbc2588715005a53861c194df86fa07e40d753f18bfe4a2424a93f0a9bb02a416d53f18bfe125c047876f06464bcc389871505b20b6c2fa837d015206ac1cc93f101b925164798944a9b7020c04089b1269e19a475c48e9871223a2a6cc3df0cbd535e28286f6a94f0314a5354d58e961c8aa67c4f90a6153263a78688a98b18342ec54bf896213e427054a7835e032401684b0a5f74a5498c4a7b912221249db496d801225b246dc2190789125653d88db299e535424a82a3053a122c8ed92fb19de523c67952fb89165324a6b94c525f64a7c9d486970e0252fc2dc94a71ab952fe0558607297d4bee05586071ace1cb497d8d592942528ca5f54d7891634c4a478d34a993122ca6494c524a2354494f8d54a99334c469a929f04c62274a648d2aa9ab535430391c919e1535624a82a30c0e0a7424591db239234cca628d69253e3592a68c32d067d1256a6882a70546476c24a8ceca9a7148c06e44959a5e12546b154bd804652f224ac0ab0c0e023c24589b504324b8c0e981390266065c0ce8031249e) (ReplayFast.packedGroup 6 0x110c3a786850b4a23b47c553c9872e4f22b00c4430d0943c6a5d96012af657f487855bd8bb256f42ef50f1abba2f4c5e18baf17fe2f648788beeac0357f4a5d9600ac0706740e190c6ac035804aff55cb891a572c8375601870e2e445af8b5b16a62dfc2dc90f187da1ccc87855ffaaf657a2878d0f122b957f61b695fca017055c80555fd872e4d62afdc53920dd57e635886eeabef006c017841aabeb4b94476874d2b0957ce24683ed219d57c6af090b10cc14bd6393863f25e957be66283ed192557b630c9020a62b4c543ad4c298e661cbc61455eb861e5602af4c38716cd579e8b582592bcb0cd41be47d98e721f62af1c32d0e660d22af0c71f0c8a5582aefcd330a7233c2aeecbff178616e45ec55db984e16e460a5579819655e2aecc5030c594d76044808f0182033c9ae55d7ab620df2aeac021047e0ab406e55cfabae5754ae755d799b633c42db8c6cabab16d42dc8c78aba7112434155d18116009cab055cf992216cc68e4c518e5a1ccc3978c50ab9b1734a0555a78e820e7493790d10a16189c06595a6ab971764adec1972b79572631c86af0d252eae3998731175538462888e10ab8f2fbc5f28bd317f630045fe9575891a55d2ae2cbef17a641bc5fd55c385ee570607c8328ab7f0dfc1c0808d2b6156f630595acab77022c0468380ab73142c84655b7873a08640eb83c501f24d2aadac1a12ac156ce0648626ab630cd419b8030ab4b0e041bf808d2b4956be06d80c9065156b6a83926eab570e741e154bfa97e137aad4c2f70569569e0fd9578ab4b1c6cad1c39d21920e04ad0c3030f05567e3988733186156763a5926eaac70cbc1d6874d2ac60daaacdc6272b33142c3c1559781b6189a34ec37d0d3a1c8aacac4112b270f4425555918d6250ca5d0c3871741563e39383350c8a1c8aac6c3730ed5562e30285b116914bae31c86b925d64ccaac4c6050276172c2bb558784360f12aa3c13b2a8d56161cb836d1dd5496e32f925b0cc9560e3069432ab034c4c8a8557f8d661bbaabec6850d021424224557b8c0a4a22abcc0d704024322abbc4110cbd556614e9558aaeb14f430692e90bb155ce84e8258aae31ac434887010eed554e19783ad06fd552e19783ad06f92f6e972839717b5547e1e884ae970b0e1c5c253cd90c621aa8edd1db2a3d3156396873318a92d2609d85769447552c5a48a2285930b24aa99215279955be1c38b8aaadb09441278aa6aad70be437c556984a2093c55855678c1a3472ab2cb4f071628a2ab1c8ed06f9550eab0871b0d12550c4768305070155861c1837f06020ad2aafc24f155555761288aa4aab70cbc88e5559871a0e0287dc8b321f5555e3068d14aaab1c7c1be55539fd20b2271dce3b144d27a61c489e8aaa3092c564554fa0e21d62a98c74f0e4553be1248b14a97b092c55f548b865e0ea41be54258b9615c27f4c7291c7d2f7e44888750cdd2d8e2fe854511ab016402a8574892b522c87442c991aa0b245ef95311fd10b26a77954f16c60b24a5e90ad011e12548e484c7284a1bdc8b48505096200bc1ef9552a84b472426386f70a0a1ba4258802d284953beaa78b630e4a53bc3b7554f85924f32a08c6b92a1e223c9995337a66e0ad279dc4ad095e13e4282926308512d8e46a82c916c6553ca088b650592504424a94bd215a023c79d8505096200bc01683df284a555429284c725365542a12c0d707320c0c1be83810e2a5092aaac6e92aa70ad497286ff064e4554aa8871b0d093cee1649411092a2354a5e90ad011e122c37b84f90a4a131c258876f005e0f7c38a870f2aa20e641be88ed1e75554606e9427856a507e1cd837c9e771a2479d5411a84e507ca0854278646509aaa7c8d517b12d8e24a88d5059242b425684af01b613e4282802f07be498c15a8bd916c6498c5b2c38716dd2d8e9728bd9184e1ccc19684f90a0a498c97280db0916553caa1871b0e9e0df41c1838d032e55444348b650bbe0e1c29e8b62aaa320641a482650d052d961c38b64aa9f498c79dc38716e22da43968f3b2a1d0e161978384a8e74c749db522da45a543aa17d50f111e45da46ac8d5092b0b241ce942f0f0e1254a39487f90fe4eda9c1c3f1277221fe9c1887eaa5306bc1c14d138a6e344aa39c505095951361c49472a85f0e743c394ed0a0a1b3ca9484b0a1db181c8764495859252f404794ef092a50bca26912caa9b0e1c5b9554b870e55261c48a08aa8f08640eb55458e36550e143868898cb0fcc1f88c6491ab2354a98952ea66f191499b552f97f653d61c38b8c91ab235416493cd29ea131c8e454f58e4a42b437b91690a0a1ba42588743005e0f741ef94f5050e1a1234cc5390c721ae439a950f0d322244463887b2a5e1ddaa77c60729dd3f9602c841e91ab0b2446a8fe50852514e2589453095d54e61c38a00aa4722c48a846998c7214e44348263114e493ca918698a2ef1ae439a87749fcb235416494bd1fca12bc017802d07be45dc9d64fe5a97653ba46acfe5059254c4a9a953911aa54f61c38b90970f0e1c5c348d5a15a122c396953d2a8214e49e68387140641e4303876f0e1e23542d885b50b4a2dca46ac63511aa2d4ca2ac32d28a955061c38b7eaa7f0fcc95b553d870e2e22a9dc387170154e6a9a8bff215a122c9e68bf7143a2d0c83c86070ede1c3ca9c85b10b6a))) (q (ReplayFast.packedGroup 6 0x2d0ca9b84050e5a562e9a28abeaac718345b955438a7224963068494880b550c2d895372b6a5744ab187290c0a24f460084050e96150c953856f027e0f8c492843717f110163028be52b1616dc09d8405178556de3999344aa872fecaa195630e52150c6178c00aac72e346005543aa6e2d0c5f28731259d54de1658bfe880b1014adb54bd8e5a1d7424ac8b1115e21a483584950bb54d1631a953691871cb44614f179e2e195a810c2e701e6201a5d2cba5182130be1ce874b0d3a48924c4d5d1034a42c4ab0838311da40823bec1a506fe1ca42a289892af21df49a24ac98e621ccc6174ab395920e1c559537b89161762905d07729e6550a85fc32d0e7221ea810c1a5070608f4017837f07361804810854b0c2e17e4aea90bf0955432e29084e09dcf15343249530911f223c3494b8d8586569c905874b2bda593c9bd90f1073a49bc912808b032e067430586212ac63b9c5c68b4316fe2d4c31a85390e66432a773cee72a81432e19690ca9dcf1ab477394bd2c8e0e1c49e537bac9e482c6768b670c6a2f64ab1825126f6309ab28c53928a94f0e36393c30df247d437b562990521eb278bc87d1e2d3b9e773889d10f2098c9ba82bf28d129ee53d9468a0e341c43af47c185c61f02905d20b2bea592cb2785b50a6e58a4b28838716a55946a2a863529e958a6b2595f52c9e16d4acf8bfb16864b3e9679628ac9f0b2cb26cb91070e2ffab25cb672c930e1c5ec54558e665152b14c75920e341c49ba5319ac524c6239fc73f065a1c32b23c6cf218a5916ac380dc98cf0fcc1f88c66a79b14f49e6564387e6590a9e6d3cd0bb5590e1f88c6085970b0c16595a797124e261c38bf691374e2444d42cb859654baaa0c38717f5546e29e860d0bb50b2e86a82caa97b0e1c5fe52cf84a252f2165d2cb2b4e532ca9a95410596482e5b9838717c90b2ea8d86350a7a183490592cf0595482e29e838716be2d4c246964124150b2e5a18bd317b212341f985d9059621ac9288849057e4c62aa0d54117dd17262e48bc2ab6b00acada5639814e109aa7cc601034a126cb1c546da8da53e46b3555d849e5572b20c32d0e7e21eaa9dd53b17e158fe5cc8387180d58f619b9560aaa345049ba5519aa320e1caa85519aa322d3ab1dc37326b13b9e31a86f105760b147739468a5fb4bf4a34c6350d25302ea3486af181558e6b1c95b0a68b4d14ab055798c02069494385f92af25762b1cc139014e0752b1bc6390e7a1abcb1ac2710cdd58ce868850b23ad58c60b3816d03a110162029588a79b4f342c3562f8a06189aa69c51b29a558b692793cba7961a42af0c02f0aa94c86af09320ac570e1c5ac44bd891a12f243fc53710fd58a64338876ac4f0f6422854b587e64574a5a865aac4b0c0c15a56238b5216ac283862aac43144425e561f860e4f5ab0ec65f2c37016412c540b8b9e502a87dc0c90c590b0e16192cb21f558660d290f091670364295486d90d621b4459888d0eb61c04349561781b60c0cb015605833a142c3135603a44a189c3c355f381b214ba34cc54d08760f82161c2c32b8a1a62af8c50309591a6634c82c2abcf0c3c37854cd8a9a1c8aa31c4f909594aee3589580a4b7122c92750cf8916533234cc6992af652ec5e18bd317b22fbc1f690cf0b624aeca3150cf97f61234867819724b55786435885b22b9571e1b9941cab8b173cac6505d861e4172ad2c3e322b9568e9d2865eaae3016487fd0ff0835541e1a9837c8d3343ecabd8699297643c40cb81a52b4e502c2e185b1070e2d7c5c68b6716b657cc5bf526b830e49aa34cc69924b7578492d866100b2470aa7cc6af1ab91a6687d957b034a546ca5d94f52bd20e1c5af8b9316fe2d4c246832d0d324f4c5c552d185ee0df292ac6b10e721dd287dd0c905853c8639695911e422322878c39d2b49432630092889fa3140c2554f8b87da42e2161d25505862fba466c8b7111219ba161d25517fe52ec92a82c321e121be31f96048d2b18fc96842c3aaf61c9c4a08bd3127a2f645fd848d0a720b0c1ce95f52a0e56f40ce886d111a21bc5fe93a917f218fc3a4926f0f061ab428586dd0d2a189c14e844306fa1a1439093d690df0e74ad142c3aaf62f6429c8bfb17a6123460082c32b8e2ff4358886f2bc23e2c1c69411119a2fe472a96049f172fec4a0838121920dfc476830306561c6c340869917f123363968bfb28221ddc5fc88c921f63e2a437cbfb032e5714436886f25d22234466860b2a1e55c494f8bf9071a0a743a7844306fa1c84a7c42c397f62d0c49e8bd312823cecaf881972b8a21b4425888d2a1e2fe49d8944f07c6103c8b584bd0982579c28682c30dfe0edc7e855f1abe2496c19a83372749568e94496152c05541ea8395a2ac2b1b3428f86f6ac031d3cb005255a4aa54f2b09c39d11b55846a7b960f860e0a1ab06c443090d558e0ab9562a4ab4954aa0560b84461e3c3fe829eabff08bcad45255a97643c492a95feac1318fc331560786da4a8a92ac53924aa53d41c38b5f091a56f443588b32bea531c5a95605888653da92ac53929ea0e1c5af8b93091a1cb410c93c916a60cb434c8b8b0c7e5814435886f1036495446685b516e6110c3a7868529ee0994356834d2866050c3058e8aac0b123483785d9032e182c3068b730b8a3e2a34cc5390d320a749e24f8babc2) (q (ReplayFast.packedGroup 6 0x5aa632282550cc15a9eab38d32ad4b46a46898030ad47191433056a180620684adf569f8a9a0f82b4ec5d12b9e406aa66c75329995a6e7d18eab05263f1ab4ccbd922ba2fbab4bc379039d5a567cb8ee305823f4ab49c41109c15a4620185470ae95a3635f86a4a8af1d3ca2b5689811602341c14e719ce21bf2b36c08f2d195876100837eac3344ac9de55d3871a0df2ac5c68329ea426a0d1c1a32b154ef62a593bca78b53d4ae95249a35617da88bc42909553fc617b82fd0d4922ce06288b29f7f39c437c4fb1871a41b279dc6410cc25a3cb36480f8e4e0f6c4074ea38082445a407c7270ede08644074c3f8e3e08c4b0e496d80564922407c6070c025a241208fb10e4e58649bc949b04ae0c8c12a896305b60f1414e838d22ca0e5c1ba8379039e05f40938133030230fcae796512bba203c624896d065a00c4321854d0e461d3c9e2480f8e5a576c196833f2d22203a61fcfb106460b6c1ba83972d12095412b949b26f2181c30082410e4e3a8c6b496610df2030c738803127620f8c1ea872b0eba3004458881110b20cfc1968c3e9d470c8c1c686012936181c79d96931ac2330c58d8d33091a3efc75182951fe15a4e39690e3115e5a4683595030eed586616186410c0e1804b44961922d65a3e02c865ead1b0f44018568b895e190c1e88662ad133ec4aef9687a4d20b0ab42caf504e233aab34c10d028d586632086a50d521b0c21484a8abbf0c8c16f4c3f987e457461653c59ac2577c6618d5b1a6612349e252bf80a6597a7f0c3dd09512d263028b489f634afcb0c949b014a027c05593b10112197c332871f0c86191416982d507060684b344e859d0a3f8414a8fb0ac331c9c16186410cc6014412c961921655a0e0ab90ef255a5a061828288acff57642fc567d86121ba2b3dc507089559e624d84d8acd3427c018852b01a659a2b3bc1510249344e3008d12abeb05440c64d138aa6068c6898fd10bf1344e30095f50bea12ac0d1909e99cf10146898ce6aceb067c2fa52bf8e4e0f6cb3a82c3257e014cb36567580a602ac20d809f0c86198416a9661acc21bfab39c751223f44ac3914f89806e01c27bec10f223d39867308e591f123df2b38c367023e1c8ab37c75328ad59b632086a922d61982895c3312cd91656029912a8b1716542c587229ce3031c06486e89cc33984738566d866600c2b35c4fd0a5559a637486fcaccf38f42c18ea0accb3ccc2c18feeacc70c1c14456618a5613fc37c565f8836190c3304e61852e0a44730565da1061bfab2dce891fc60a547da56598ea6153c1998722acaf18148318031026e15c2b2ac60b250959466b4965119e508461088202a1df1d4c8774f0381563c0ab29c15706c159462dc8c929f53336c3068cde9ce33ea47c48e70ac9f39540ff8360ac33071c3b74117822e046439147378e5a1cdaa61c1f50c59085e10b94c2ac0b181c26f55f58c0217caaeac5d10319047608e85aaab6b2c6c1388d5aab43027c0e9559f8a2212faac5c5530be955e629e85dea50b4a14a19549ba19252eca4d51f7873247daa4dc2ab0c821aa43528505293612a2aacc19d070154be04f832105b5548e38a9076a9f3141c24354f58e9e1a0262cc72d0e663162a04c29d281151e60d285f8a6334c64837540989161a5a9dac3cf08994e2e31a86909a2314e429b8d10a70f0e1c55e4b018a6e2c029c2d15d1619482e905837ca6271ac498990e297170fcc5c5530f8d5e4e2a967c87928f11cde39b8739186949e65628387155d482e14e9468a1d31cdc306853d261e1dd25c6c3b1033a0dfa5c5c3f118d124561f79392911f0ebc36787828efb14dc9c344058a7214f466e42cb875e56841be42c385960b0cad342cbaa5e0b2c3908b8d0c0a43a490584052c9e2e34302863505960cbc390888f070e24445a98b7f1726245439994550eba14f44588b7310f2098c90a8b5f091a204ca87869116b62e2c35685bd0efa15c2447d20b080a223cb27520b880a593c5a192cf18011016b0c8b8d080a0b2a5c6d2792c9e2e34165832f0656482c31a838716ce2d4c5bf8b930e6614e44539522a41749e41c3860105961c840d285f909162e34abc91a90e36482c2d892872812182cb278635065e1c7c5a98b930e664ed4a1794f90d5a2e2ca79867ea4f3593c165832f16862ebc399958aa417593c165832f241649e431a838716ce2d4cb288b7ea4f3482cb278b8d111f0b2c1978721034a180494385f90c16122c1c38b5317261ccc447520bac9e18d4165832f0e2a0cac5d78bd90e66482c5f78539270a0fcc83b8bd2a417593c165832f175e1ccc5c68c010c6a0cd438f87150e42069430092870bf2182c24593b50d5a482c93c50e98b6249ea202c71b21b61012617d0c5078d223e3ae88b1115e098c83592512ab243a23bec337066a1c7c38d813f0062111433f4405873a43c493796050f050b2e20294f5059618d4ada8729080a1df42a18c2f2ada57549118b928efb0b2c31a95b50efa1014acf92e52bea0a7447695850e561d44aea8b7316fe2e4c5c5860d0d72223c3ba55d5870e1012acfc6352b3e5752165c405059654f2b23c74f0e4624163248904ab6b1014a7a86352c9e1014ada872d2bab4684ae8c387154d56d65c69533080926262da8d1e8efb26243be4405880a2feaa9bc1a506fd4b3e39692ce880b) (ReplayFast.packedGroup 6 0x2140418eba8447088c15c87faae2300b420e47b790621edab87c04b0cbe097a840c1ff21015c360788208ae1728bc4f3827114fd5c2611a82ff050d5c1e28083d708a15c161e88fd0ae07017c030834c80270d34b7b805f00255c0624f9246adff0c1c14656fd82ae064ab7cc4e50a2d098602c826087bf1c742fa85f907be3f42b7bc349069a07a40a35357a6ae1de2b79c50309515bbe390871b0b5150ce358943324aa31229d0c6b325b6450443c838d113a4e82b33c51107de5996377889f0ca948be0f684e9245d589e831856ea907296436186a2a04313a40f69020a8fb08541d083be88d311a43ac5467894e17caa12c6b1004150360f6838f11194fe62a785aaa7eb0e041e281ef2db1450691a914125b51ffe33d84848f830db410c83be8cdb1ac4396863922a241b494295eb116222dc0f6826311121e6433680630f810da61b4829e845708ac3ff829e911b03cc2748806804318d443e888d0042195a7d8c6b11f620f141859580a7cf520c348531180b259b2963c4c9258d183e2da860ea56719a480852af90f2216432d833d0ac51e5e39c879721bd49eea91837ea4af463c27d85a4a46f0ac415182c2a25f07bc0458105225d1ef602e87bca41743d4145518b9cea1144b13802f06ae0a2a8bbc1eb0afa59a28b3c4f327cd3eae27683cd085d3e760f091669cc7046c05d47c7806e1f1a71cd00f246e22924e0c47d020259aa4dec69f231526e632086a4936b1b0437c49af8d821a924d3c1df11a1265e0758072931b03a445280371cc525f6323927092df13d421a810d03d220e4851814692d31c6c38c81a524ae4a1a4abc48b0d4524f6302927a92231a7c25549038bca1dba473c60502765092468c0e9040e451c038481d84824b6a06ac6f101a34c443ad40c38e3e1c5c1b3405b8bfa17ca00ac903002a26f400495c512d1008e43c826325b60086a348241053a0b6200ac05b135e1cbca49800912d2016c4d7881d01860054010826301a2008c19180d322fe1ab4360896f136a18e43498691053a123416c82db132e48cc3b78601015d008e40e80d110f200244b4805b135e0354061806b00d20194011801512223a044d38727256a25bc05893f9281a3b3c04988e70ede18044cb84a91f8212344da82738d824a72068c87900b626bc40e89c104e603444d38e811222234430592850d5a034e19186f881a309cc02d89af0e5e1d6c457906b04c600244b4881d00d6019495a896f01a623444e080d501a2182c31592850d5a4a742f1928891a300244b4806b00ce3a2a069c9c1135e0354069806b00d2019c4da86e90c721ae48bb86911f96182c246940d255e152c4cb427380b626bc397875b115e41ac4e08859001225a406a80d300d6019c4c688d1134e09cc32089b50dd21ae48bb8f4b0b064112468c05b135e18cc39796ee84e7263432f83e3081625f413990b680b7016c40e460fa1c64acc458405b8dd62344069806b00d2019c032805b00421a0ca0086ad0d7e27044da9151250a41b4458838d03da098c49e8957071e26e438d874f06fa263415a860f2cce0adc191966501d60c5a4dcc06900d61a0c356868527ea1c7c90589a6927b01ac03480670ea25aac38f836a903b20744dc8e39137a5bcca3e86ad01aa034c38d87490dca270483695eb071a499c488481d9c7226f449e96f300d601a434293f50c62191c4d389b5049e207478b4e39927a5bcc035806900ce005401094070e863eac3058685134e097c71c824f1e5a519c7ce56f3a8fa035406986e72de626f4a03860b073a475ab79d47d01aa034c4d7872f13721b9c3ad88b711121ab49fc940d0cde22bc40b89570e120d241c68799127a1bc41858389078a0864473547d93725bdc4de94070c1622544e0800912d25bcc4d786b300d6019c2e18f4b28ce411243ac633118e2324465887910ea1e64a3e56f7937201a4b7989af2dee2704747940d2df25bf41ce8fb6adfb26e435789b501aa03441c687832c061e1c38787170ede5bee2f186a2adf33a3ca0680691f955bde397875b115e41ac45b8799111222c4131923d0d6648d40f6838d2bd6244402d87c1136a5bd693882ab2aa91f06359872f275218e4349957f2b0213bc33782250f815bce03580690d051f0607987c0ade31d44344481d801225a438e80d5018601ac03380650b625014139898d103a1cc4297947307c61202b77d1a112795bb620593b0add719ecb3147bb8e6a1eeab02c0ab2c0951e630094789c4708047114f1d81ca3c72887c0e3221d068e30081a2a59317f4964479380be1e4a003c05f000d5ba60ee9668adcf118c01d8070adcb01bc001827aa677020c99d56e380964382b70c5c5090d5b7e190831b01b95b7643c865aadb71d2436e8782adb304148a656d785460e02b6ac78306060b2c1c08121035d49f6366927cada75b343c1878507865b461e096cf85fa4cb2b66c3a7074a03728b8d1710ded5296a528cecad970b3c1c056c9859e0edc1c056c7a5ca0e5c16783c4ad8b027c9ff56c381ae036437256c18112023c26f56bf8116023c2fc56bda2863aaab5dc15d0b5659ec2d456b982ba0d9ab37d12b2cdd5ade38c871b02495ad607a80b0ad67190c201865eacbf597c33256a58c025a92b58c6790e455abe29c8562ad5b13e429556ab8ea21a12aedd5db1891447e3a89063223d))))) (q (q (q (ReplayFast.packedGroup 6 0x279609385b12f6a06541b687250ab2222c2ae872717fe2fdc4d3cbaf0e664c7a3cec60b0e4a2ffc30b86192dbe3004a2283c4884b0de416d43478ab216c409397b5031a222c39287292bba2ebc5ff87330e4e2fdc212978900ce050cbbd978302aa10fc22196df17f20f141388633071a19c43ce83468ab3222c2ae85b1024e5ed40c681950eda1c9c394812b025a5eacbc4855903ae5d0c97889e514e64b8c04f80a5134e167c53683cf084129b63938dd91c12373c6c982d504be07846f9822d235e0a546f249a780ce16c4393870f0e2616944d38dd91b9e364c702916d05aa097c0748def078a37cc116845f05c647cc6f295e91c19269e393872908421064017845304be269c1db8a6c94e71c9cbdf49e58b625d0c3b681d7032a1c9c4f283c511761c54168837c93cb09041db89e514db0de416c49e58e4e22eeab694ef17111566bd585592f6a222c4f288bb025629f41279782917704ac53688bb13cd29b63928a84917716c4093818d02aa0cb4bc4812d0256019c0a187270e221c3c38985b90e6622ec1a5834d071a099413883c5134e29fcbdd825b08865324bbf96de93cb5eac2ac888b025615744f28a7314da1ccc127931eaf57049c2d897b506da06522acc88b2f6a1c94093812d02561db439387290ab20f14aed8a2f159a310422981d7049e269c6ebc2d504b5269e6c68dcd134e375a2acc39d0ab157a614a878a8ab315642ae87270e4a310462497ab1895222e2d881272f6a063444595e8af7f096c6f055e980ce050c388870f0e4a1ca4389898119e2336c5ec815502ae1694613832d0e6622ec1a6834b04ca5a141c694c9078a142caf4488b8b62049cbda818d00ce050c39387250e521094bdf815502ae5e246788ce917b2309c399832d1116111c45d834b071a0f14af4d6df2bd1222e67596850c6619c41a6879d8f3a222abdfc72919b55ef60748070af6b16c438787132f6a15746e98e011c1605c48418dc31c325ba40ee87cf0fc65c340d897bb2ef611bc2d557bb8e4a1ca4aee812b150a16e4bd057b5af665ed2bdcc1711c015ed66e98de12f6a5ede393804b04be08bc12d900123660b6a432c83310c95ed622985bb1c0221940b887cb2dd2370abd9c7270e5233a457a97b1849e2f62bd7c1a5292d5eb693182c2ac8b5b7cb2257ab8e5a4abca4957a9a3123eaa296c4c901f613e429657a785564b920afc70f0e26186c0af85a8af4b382c02c9790af47088413dc2e504f55e86636812b14855e7e8c48074af3b13342104825890a121c412979b89a6490ab73c46b1c1548fe3198a0499bb039c7d584b7247d2fae0f4966897cf03b4b734a738e4a29ca536c72714da2f9a539cbeb0e4a1ca466e812b14e5495e310920880d75e34035870f0e26495c06e57998e4a1ca4aee8727172209446a957978b7233a28d4c76d0e4e1c44394808d002e00a4044808f0182033c8d486a9083e52fc29557958dee45a4035870f0e26425406e85090b495e4e02690a8af231c9c39490a8af1f036427e9094af1b1c3c38981f503e216a253ec72714f95e2e3878713087e169427e8486af131c54b44406b8e1e1c4c033806b0b555e1e28f86f70a12121a536c12b14d95e16b6786f6af072afc09589e6af03149c37f577f8a161692bbec6cb2db1209607d80f5090d1f4e3b68713019e5afc31343958fa60d144128394aef71ca45358be50256336abbcc75106d55546aa892d2aeef191c35257758c064722b1ac73d2c695ad636086f72d6a1be2bb9d6ff1cf61be2bb8cfb51e6e0d147ff53158c721abc98a56d183ea07bcad65633873a58cc8eb90d12da256aabb7c6470da21a92bb6c30b00415dae39483da87bb0f742f584b0aed3045c0185767873a0f02bb2c2a707055d8e368867ea397006c8e557618da23a3abafc5110de55d7630184110add59beb378030ad9f142cb674fb9893e3ee2badc74b0c461e12bacc50b0a0648c2b0ec1fb2c393ebe3a486d10d013d262ff85f291733d2445c8e5c9e933d2414a82931f1d3d267c282971f5d079e0f181e71e9122b617388acaeaf08b49205755ae420a5cb91547da8fa0e8c9ec83bf043a49f2ba9c5432ea31d4c0ab85aaad6b22548fa90d0ac4f1814b134047808e5ad2ba7c167254d4a4e2a19292a7734ee42dc954eae9b015c2b757418a7a4dc2486c90d07055cbe155838106fa1c7c09080bb0d515a36285972e9e9f191cb464ebdae823d3c75e574b8fda202c18957498c0a15d276bc5431dad5d1e35f9230ae8b023418196d8ae871db40e8574183763af275cc1bb03663ae27a9c08501063d4ab9fc22d06be4bfa3c5c4f50f155cf62bf96e8a83300ec1e584b928325cee0708072ae73077c07887c2ae6f1b7c371850b0f095cd6b6687849d8f3f0481d8669209d3ac67638eb09e03007403e4ec79df206d47804ebd9d8e06cc75e573388ae157451f4f4f83723d3ab98cb23158e09445584c058492092c60240d181a21bca4e4c04b2ae525264e4891f04a225228f1c0e30376403c8f1820eae4300e4b90572f86121b92b96c28d05120d5c87a572b80521072b94c111028d5c9e3209726855f1b5415786a4ae4f3fc48c857258a064f6ab91c7f106255c8614b806eae3f0bc43dc571d88d623dab8dc3cd09da10c2b8cc03500e15c5e27c9592ae230064b88571580b200c42018260ae27) (ReplayFast.packedGroup 6 0x30c46138537033e5314b02585b92fa0aac356837d071a440aa12d77705b21ab49cf5313a6260c2ca1255d9aed657643a88c150e9e33148a888b110b230c43878c271f1641dc610575996a60e1c5d755d9998a454445888590ea21d3c618871729423084aec9291184d531661c848b2989576629b85b50abe0f8c1f9865f1881067e3a787490e325c0494c819f2bb14196943906528f15766bac862ca0cb5874aec4cc58e921d3c68f90650e32616c458885924ee181c3028cc519e642dc1f183f327623552832c74f0e92347c3a88c4b0e324194c2dc5b10b6a24f46795859840218b2c2bc2ab0d51615624f86a8b0a71c7c38b8362a65f0c249974fcf81f201440589077227922b60dd88ac9f0f3e1c7e782c11f1d3e1e16382bd1f0d6146116934d04b6586c9d850ad89b642b42ff84e0b09f1b7c37385050d51613624c9230899b13349a5584b818e0a1ac24c3cf0891605e01d8463302d60b617b982ca2275c2488282dc84fb09f401c9112b08f43d414447ef82021fbac21c4e703ba116c2bf9843001651bac21c45b3085611628282fd303d610e0ee857f000d610632086628fe7041c3f9583f852a453400182788bc7178c3b7583d896212ac2ff85f4a14b19d433e8722829b05348528faab0770ccc08d835f06fd5ac633996b0b0731e0438b86a2b06f1d441418680b06b13ac17a9138a29b0a544cb47f385fa453203ac7f3224220f43d08431000a01d2003c007085d60ce37a8530ae4303acb9051a783f6469ac18c7d5107a10d2c17c583086960b6167832888a31424228582b83fa0582c14c1e93039467e081919eb04f01a41ae872307aa047c8318554b04b13941e58490b0470c1c28486e2b0430d7c1e14f01879a10c23f7c4731e0241fa13fc27f0fde4f52427c6ed109d444e8898072b03f019407f80dc8f73077c17387b8b03b02141769138b03713fc3bf862ca5f30f5497c5819819201f2c0bc0ed00e5544ea89807c87bb140c1ee5717898a5c5a75ec5ef21593a6675e8e9908ba40c275ec45508b23a9a759cebd1d6560562c885890e45604e3198670a55b44ac95658118ea616a2b3ac6012ce9603e29e93cab01b181c26c580b8e4e46720a5c1dd0afe052abe8c0852fa160262bf8008b00f0164210535b81c24d6abcec0530e4e1ca4bce580580ae0502bcec3d12f395be625a96f8b00707bc0c657fdb0061c94bfe97b2b0071c9c39297b30b6a354c1278b1ab00315f400457ff82aa587477d57fd8b6a2ffa28bd1570a2d5fee9a7934d05b95fe60c48e00afef382cbf6c0532f2151be59980072603003c21750cd9f2e3ed41498e88912b3b6c9808e308b8f2254392946f0ede5fb42e390ccafeb30fc12d56b59e5a3e141a28f988b8f13f4b5a85c70bfe22cc31657f384822002bf8c62b2492037271bcf131c6e0a5478557ef9fe21b1437c57ed8e8a1c6427e90970c5a22cc0fd9700a8df51bc86687450e361bdc36188952fd7587431657e990ba21f432a546f8dee1b0c44a85c70c5a0804a3757e786e20d828b1c11122c55f9622e84551d355f8e07f9725809a01f2b5ac5c70c49501e9d684188997132c2f1972484c3107c0178260912b4d8436096b5112a182ca0357d5802e009cbea57c5802e009cbe29688afc3150ca9857df88d6197ab64c08b2d915f764c085b513215f6e29b85b50ac15f4e29097d2afb3180c20896c0afaf102c76b422381e6088abeac259289d4f2e24693cb0bb15f4e0478089080e136a924c0cf0196023c0459248afa30bb43c957cfa6fa0962a1ec74328795f360448025002e022c0a0817903a54f86047808d27c15f2e38d871f0cfd5f2604984c2af8f47c43534ec583723b12be2c2592f871c7c3304385811a022c1d68384a3f3023404591f8af83039c25b8516af7f023c04686a8af7706d41045739907a5ce2bdac71f2d115d8e3a486472ec55eae2a585faabd71ac4af556418a7a1234b2088910d215e9609a81510b82064278fc60308223c7c952554faa9e4eda961c4e109ba0f8c24592c2af1b086409d92e2af075dfc15395d6aeff00c40d695beaef7190401682ab066e49c48f083830a0a06b42545743811a023c8f052d9882e4b62af4c2ab100255b616e94ef81f202baa64c64504aa4a92a22c37b0e4546a630c91809baf1c9c6eb518387e64eda539cd9d14e63862706c58f031538268b0889294fb11742318a7c9bdf12643514dcf8a0a17ca53ed7a51c2529ce22e8e1280cf08b4b7540099c02019c1de800893cb10fc2d5434781da03ac6fb400980ce060c00483471b3a370c6fd803701d601c43d087cb17d60ee47014009868e019c2d887110e1e1c94394871308a60024ae7978d0b5616a42838e010306367423384651c32382c08291a90a6218a4bbe86f923061a02445c10d029109f6110829304f91e76546824f13e51566281850b0d450d1e033816d1c01019e2ac85b1024e5ed40c6806702ae2f92033c88b0ab2279453987250e525774120855d0b62049cbda818d2f120d1cb7380670e1e1c4c5f281550b4a1e7427e90812dbe0f1416f80fb2d990d1e2d881272f6a0634bc48725111615644f28a730e5257742ae80670eda1c9c53e8d9d068e075cba192e3014a2afc5f281f7052e10fc21d96df084237ca53ec5b12f6a1c942ac8729090e5772539c72714db2afc5fb824b1685)) (q (ReplayFast.packedGroup 6 0x4b1e27c92c6937b14144de51678af6459a955c5bd25554a062fe928083930724a3b52578e96495ab38c0812e25585e07d979aaa2f0ebcb6a54b780ca5b8aa00c3332ce1344e00c8d12a78750049e15423874a585a9e2c5ff2cf1438630f94b68c231844b3448f7a13623dc26e509981ee490a02dc54321b6016c0d741c181ee07022c4c501258a426c2c490a52789337e2f78cdea05b0154870502b81c65eea7e7c1e32e513a76145828906820b843c94e9985aa3f3a0fcc1f926053a5e2f790989ccf1c647334e938a3e1b2422095169193232474c845f08b6115c74b48c991923a4c23284611d393a4e81584671d252326464902ca01b508c80654558e2e1c7ca2a58af860a0a32bf4c6330b6a5fa286ec60521b917b6390871924de17b485758ad878a0c2c06a54dd86f65374ad858ab864e5e02363c6c71d1d482630e9208b153087493958a78e8650ec9f9944f314b0c1c77857e9afd242dac51c4892382121ac50c54511cd627e09e840d0ae56276197837d269e402ac4dc283047d626635988752479625ea4e837eb12b142c372589388861d3c2a185a4b1234b24b8b9280b11f0e5c1e148b58b7222d2c46c6332c694cbe27f932ea9fb0fccbf494fcb0ef49d42f9503d88224ec2464c8c9207935fec3b906106f9098602c82609af735ec6bf86b91b0535ee35886b31af536066c08d870d5e3612c19c4ff30655d2e14882c701ca5d2ac45c74f0b55230e0f081df1185622630d9674980709241258c029c4b0c3c71258878c82203cc42c4070cbd4b3e35892cf276d620e35486a331030c0c373489b91361bba3edc6b30fb55e16bc286feb0ff180c2b7587d92da393aa98c63f2a6161ee146830506f961e61ce86d121a161de182828eb0eb18cc32a5873865e4a8ac38c39d30bf617c937586f8c3249ba3dbc04107ea1edc04b4efd8c621c0477e86a49f43615438e97009f3f614c3404f2d84b645bc12f4f0990121aa2655cf091eca3b347968f9f1f4212dc71c4c6798ce31cc1f78caab0db0774104586b8e3e0ccc19895a2b0d35b34bad927cb0cf1b6c3c05865880e1992c2fc3c307825b3c3c14ae5b0be2b645725863805600bcafb928f083d61865e2934997760fcc5de4ad9a692617c1f68ad8b0bf2b4c9a4585d89c217fc25884dab0b71ac4a3456a786da4d62432c05922d516ee279857b085e21942dd56658e921e128a3c4f909513e762328f9d228e5ef2b25c459247558be02a805103a948ee91d8faaabb3017414a82e5224d5386155977b29365382aa1d1972cfa0df2a62c43b0ea6150c394840d08de44acbd290ef21ea00c2a5ec115035d524e0f781aea8ef03dc057c04f015d51561ec844ca7bb0e245e651998b8a46627b3c6c124493d8e35482dd0a0a4f727b0d6a71ad1392e24f91fc9c8f193cc2a4e459c8a391c72582931ecd391e14b82911c8d39167b18e45052a3d82712c6b31c4a3a029ddc2ab05b94ee643c88112776195a995cfcb1f4a0a4c75753138d821e0a3b3d49725ca0e5c08d934f06d51d1e2e787470ecd4ba60a9832f28ed47a635f897ca19f1b148f4465587e6195278ac1271e293ea61cb87c09f0f1c0c2b04edb88864fca769ca7707122fba74fc8ed2ef1346e27c84c909593436047850326550ae67c38edb1d9a0ae476942ff86ca0bfc11a87510511337e0fd962e99b71c643908364998b598c3524bdfaa1e18e45ef492586460f02464ce9908c63a7a2eec48d25d217723edc6332cc9161e20592cd0ae50d0e29e8924833f067c3029276833f1d3c3a4871b0e3241941a1819f198a1d3c38d858719d254543ed90e28b0f0d0c66280150e9e1d0c38b871b0b0e5aa4330865f07c6183c4c08fa919be14f4a5e95cf274a04cc10c881b83420e0c16981ce8b0f0d0c662871b1036438cb2585370b0e331440d964b06860e1c29b90e3116221a45f7860d0bb202e424586ad253a0b0a40dc3430b6a592a3edcce92a8634aa1a1c74f033e34544c89313002a1d443a1871b06861f6c1c6837f06fa4bc40d097091036218416196a9274a4ec2430c2b3274a47fa40dd5cf0ba23f1c1a28f4686871d3c0cf8d15068633123edc74f0e321c6c3a490651a1a067c68a8cdb262633140d887430e56440c3bb95cf118e2324a508869103632c45f2832d070e0d2c5b987db293657ec68c43438e321c6c3a4874f20ca1d4438b86ad06860b0c94e89b92e121a0cac594a10b590d0e35680d32936346c3588d18833f1caca4987490e9e33140cf94c510d2216443c870f27720d0c5b98d0d0a7241dc65883f30ac6218468c8e43067a2f92430c7170e360aacc2b90cf07050d0e9dc8cc50e3616d429b90e30686161e4928b7e868714dc2da9313198a1c6cc2d83430c1a34bc31a945517dd0d0e2da90e3115e218429b872b0e36230c2c38343114e18d424a8d2eaa5b0f8c2459604a7731d3c3a493b8a98b2d9c9dc8fa90e3651841c6837d0556086467692731e4233ba9dcc71b0e3241920cfc38717b24ee41c38cc50e9e1c6c5f28bd30b6a14dc871819f124a2fba0cfc2b7033e0b0a9dcc8590e9e0e1c5f293b917b14c4e3a893132eb14ee62da94fca6271d44aec8c41198a4544458886910b222dc3a78c310e565dac61385b529fa3084a628c4526264ee4a398c47182a0f8ca9654c58ea2309c0cf94c52b4a30e2a62c7510e9e) (q (ReplayFast.packedGroup 6 0x222c12f87d507fa101c41e8fab208e023cb3698910d4260ec71489b91f9a0a2205bc34108f611bc229822d0096019405b879f269e0a24b409663019a036c12f83fd080e26e49d284ab021605148228fef1fae408c27580f303d25f420a2c317029205142bf81e920510c5e273805f0faa1f3c41e814b0afe3eac7ec8ff3023240920a5c05f1ff23f74814811981e660a205bc0af08f6114c0328667050a0464273814b0faa20f405b97e1086a15fc7bc905701fa34320a5d8f90ce60d0404d847b0096602c1168065236e097c0a5888b0afe076c7af414b83b63bfa08cd8f90ce60a143338341015e026c23d846f08a6012cc05822d00ca3dd48208f2301fa060c12f83fd080e052c0ed8f5d06ae078c8db87d510aa20f481d84e50d5204348208065023215f418b4357811e1414254989100d1046608680650d5240ec08c8317a086142c18b81f524960d5c0738eec862f388cb468eed0dd65f020edc3fd01164e9409196728297101c1fe8751028602344889891274a59cc81d8365024613948f98f5d03ce410c2be81198bae1842057c09b08f611bc84184530096602c03281dd02320c5c1a080af269e199cc7c8673029622943ea87cf107a1f8c0ed970d036206ec77682d30fd1076e333808d09ce02dcbf0843507a21a7c2bf967307ba415a0a5cf271e46139c0a5857f306102be23d82050286026c0579851031e4594c7b40af88a6420c237847b02320c5c0ed93430cce0d0407881dd040a050c04d804b00ca063c8b298fb021a22943ea883d015e0d5e05b8fd7204640ec27297d0816f139c05b41db88a6420c237847b02320c5c1a080f103ba08140a1809b009601941708307060a0be4c7d80af03b6043482590411fba40a427697d0862f03c40ee805f045a5c248828287220e39cc06382e1060e199cc8081db20823f74814905909ce02143769835062e20dc15b82bd016e133477941db81e2077402f97bb1fae411404284eb2232516a08cc1dd013611ec2379083045a3c94828903f021a15fc08c9709220a0a1c7ed8ff705c20c1c04280ef166613d482a4119a106114c237903f08f641442bf809b1e4a5cf43ea883d1f56411c102814300960194057c22d2cda0ccc1e8980b04be063c32e840706ae1a84c1d87231372154ca8f409ba106026c0be90168137026c08a810b31fe64140ee9903068211bc116804b028a1f3c3f181191eba5c340ed81b11dda03d4057840704bd046608581dd01e20454199804b045a139c08c934f1ea63a7204dc065045a4c44c829903068263fc23d846f2106114c02598fd011603349a18667013640fc82384ed22e9026e04d807f011605f4c829903068263fc23d846f01e2641c808409b819a4d0c333808901166414c81834131fe11ec237908308a602f48ba903f01360adc72f5175816e20e4851814b236e3d7a05bc4351e0215fc825409b816e3bb481d8f5d096e06d48ba809ab20f077427397bb0f2604447af5901b2023fba08cc11925ea097ac82c16502fa3cdac81c177220a441c0be83beb2033fdcbdd8ff8b1ff05dc0be8f6eb1fb4e9412f58f9b1f246720a6c57f029963ee78d8f271e4a3c8c78982e72f754676025919cb1f338a423793b0b1ef08b402580652b76575c1be825f005a190c19795a3309563d672798050cc53e1e42c8f86b1e7135c92153158e5e4c52c78d8570a0a49c2c77c05104bd5fce18597f2b1db419c6b242a1844a0bac15058eb85560b6ac74d46d1abd01a6034803105120a1c2a992f4b0771414b3193db0aa65ac2488c50512211a860479709269e1d4489586a1095e60ecc73c1ad0aa60492848d09129e93d6e0468f5ab1cb30043068be4aaaf555c6aa58e3896a1a4292cc39d06f943ae87592592b915ad6b5a8caab16f62dc84858e18b722d6ac6fc1e103d63caac6ec05f00c23cbac25d84b00f95da603280492ed13cf677a855d1e79636e125824f169d636609981ceb1af152c2d458d5a03e4acc7da58d3871227fa427c4eb109d5b3e3c196cf0f0900de01b80e900dd634604282e32271360608385309af735ec6c05187a852461c7d558b5b16a5aa49d258cf855626e2c66c71b0e3e1a023c6c4dd0f1a1362c65c50527b560bebae871d254944ce3a583cf305e112a18acf1d22660c52c64c6d12461631e07e9194b18b4f64b31900aae57005cb9558b181ce62c2c61c3e30cc5630631c9634b17f101cc2058bd8a0a12a2b0bd61705bd62e6c5c818cb177022416b58b5b16a197ac5cc02d003a0502c5bd67b280962d694182570cc9568eb5495a2a24703348959122a55b42d4c0251238ea6448c95651d581c24752c59c4f1228962c625b84e51075627e0718098b1231c7c19995a2b08b11dc3149404b0870e2454a58338d8246a2c17c621069d30de399872d186d60965ad8387178540ae09a813d0061076e0ed902ab04717f4c48532f820a4cba8ccc74f23311d9e19987669f3b00ec7ce581b8402606abf0c4f3305d5eee0789842af371ca4bf04d138056344a9e1d3c321f1508e06b9422a85313b4a145753896a6092b9dc5cb313d515638894548e8f041cc19437186e21d1aae1c2d12b850976169825cae5319ecc11551381fe544ab89c08f30895a363bf968c9f5f191c7d742af8c960abab71c0e12e315b5619182d88fa7032c3e95679806a5ceaa3bc5c12ea5) (ReplayFast.packedGroup 6 0x4a42339c7272b1e517a2c3c5cb0b0d18be322822d0cc10ed61da975a8baf61a4b66922482972dcc2da8b6680d312dc449406580d219ec03295130df1019603485d7088e052c317810100fa005c032828501ba19f4974462f8cfa19ec37e951300ca03fc22382f900fa005c97480dc8baf01a483d867b0ded146645d8a6c846f29dc535860d150d026604591ac80d3052c11b806901fe01f40248099030a623a1add8e517dd02660a5867d013260840c7409982d60eec28c4069846e0a141a09001029619ec032806906be0d6c07e8177030a07cc03e801701ba138c27d8507203e3f8c7718f1920363cdc04c901d05d2020408681eb0afa45122c4c7292b9e38721adc2370506052c33a867d06b638042eb435b846e01a4800814b00160d6c08084fb0a610d6e1af818f0cf60d6c1a086750b123f8c7718f191e6e3dbc16392388b1337842c48caa8133026477080f31da9026607280e71fbd01a6005862f0892032403e803309c641ec03490010cf6052c8048f97203e3f8c771901701e61bb416380988c5f052cc3982368c233b8c0dd8f6e8baf0124bb480c100f914661978364846f052ca8983c10296544c1828287003601f407e83c68297060c0a5801b0fba0db411b441d948a0e245e2435db1c22e4204cc4bb01310b5ea518cee846f544c1e2414b831205c40be867d0cf6019403e80c1018a0324224814b0056153cc2587dd0b5244ac09293d9046b06b4315414b831205f403e80c9089215e407f80c5018240040058065006208dc0a590a51b7a002470e414b846a0b5c11b84490cea19ec2a586a5058641a41c140698016013423783cf00d201f4064817d0312112c0a5844880d311bc02683cf00160194034835d20c24ed4b3d844b258a033c06d80d9051e00ac11b986300b7016c1c1435d88de01a4a89804d00160194c0c83cf028a19f433d97910892150c2e0814b026a43d4018966d011a02249f082d70572392448d414b828a5124a27841c828b513c20f4069809a11bc03e83cf08de0134bc8806501820324895844b08920a0c33a82e280170194025822d301601a403e984b0182031c0649343001619d40a583cf22560b8c22440afa06a410422a9050801701a4025822d3096504c032804b045a602c034984b00fa03040639343001619cc12f814b06ba1d44057832f242102be032804b045a602c034984b00fa03040639343001619cc12f814b06ba1d4405798c7080244ac01897692ce60b8c09181450ba2063a1aec403223d026604c8518815f0d740ab81db304d002e116804b00d2612c03e80c7015e4d0a003d46f0016001a0a4c7530b56501439082e280d301a40a444cd9ae2348469d9741198d10d66b88d3b19f257ec66343718e6230da1abc4e5096e145404cd15701310c5e831857485c75334b3742bd8d5e2cba102d4052e1d079e815857283b71c8c0a6c5530aa200c2034c069045a052e025825f0c7e5c3a0a4c22d2d024d3c02598f704b105168b2837e823316d458140af845a38a412f409b83c60532034d083015e01a47a2908302e2405a034c04b045a097c0a583071de208b4b3186730cce19e40a2814908a611bc04d80af0232139c025980b00ca0ff420381e7011a62449d2965900d2076cc138ef51e863ccc7948f0101e620d43d782051d6e0b4c0234205807a06e498441e788160ff4116814b2cc6199c0a2814908a611bc04d80af0232139c0f3808b0112081477a8f431e663cc47948eb71e0203cc01e82bd0372370441a4205809600941838ef1045a598c333980b02d65cfc0b8815706ba5ac42aa85d31fa60b8c7b68ff31fce03c4176820485c703cc1719015040b022403f808b09ce018c7808835106e210c89c9429096e3b940f28ec083cf0ff40a583071de208b4b318673028a052423780af0232012cc05806531224e940f3811f2ce5079e9d283fd2cc619cc333830709ce018c2298f431e663cc4b2c806903b6021c78080f305c63ca441b913903b2079c0f2850b0c5e1dfc79c414b828a0524057847b2106012cc05822d00ca1bf40a598f9269e0a24066825f06e2197420589b9274a59640a78f471e863ccc7a58f310d1e1bb46c18d250b6a340a0a5c1450292114c23780af023208b4739814b08f61da423790830dfa012c12f865d081653dc7f1901f20361bb4c76414b9ce6199c116828705c2441c2738063030605c47958f431e72021cb9c8f00829308b40258149040a5c2414380db04be0f440a5420587a208b402598f9269e0a2406d825f0297101c4dc84aa82930f440258065045a59b4047980b060e3bc4895983b080e46720a2c22d009601949a6910505f2097cc7c83fd080e0d5c025847b015e05240a59105013608b412f840b080e0ff4c28934d31f219cc1b882d508de602c0328145077a0eec0b58cdb1d6e3d0cb39988b096e5f744bb414b9ef205ac7a34149813608140a2d10506da484cb9f83c282333d040b89010816f139405f40af813611ec237908308a608b405780b72e12441414391071ce60c1c08c8f750306404208cc66700be05142738149029615fc21a8837062e3c3c78981191e350c5e5f58f7103063ffa0a5cf790306406a0a4c4e70faa1f3c41e814b0afe10d20a2cf2520a2409c82a857f12dd02de04d847b08de420c229804b301608b40328341016e3c94828903f0afe)))) (q (q (ReplayFast.packedGroup 6 0x150c981501384824e62801c1b911513e667ad87829ecb06748c84f5faed60d72770c62101b92f16124824b17893b7e1dd93e09dbb3b8476f84b7096a3b7276fd00309763b7a770cee1202612e48024f298e961884c334ecd8f0a56e43c147b59dc600d407087b4993310dcaa78c9886bb0e741ae95bb1d3b0dcc9b04e5d871228aa5c5c38914850d761ae8c6c943f495cace975b0bae3dd41e28105073a56ec996435d86ba287c1ce8b8b042a49cc1e2825b1cba58740fd871b262643c272ec0c501ae0e74add926f10e21e1cad694ed05921c3c3a3876f03560ad4304801b261202b426d4b8b873a56ec5c5832706463dd48ba87830f0e1c6c38b861d0a060df485781af00564c9a5c5c3c5043a28f68ba86f8943f0e74add88d1064e0c8c2eb82c326263ca4438871b19be42ba468c39d2b76561c46885d7a4ae175a468c39d2b760f14ac388d1042625a48ba878291a30e74add83c52b0e084c8ba8c5f2c061e1c38b84fd29065eb21aec39d2b7628f4ae7874b2b3a4894bad86210faa1864356836d06ba545c06e821d078a0c2c50f8c9086bb28f4ae795dd2b3a18841ce975b244a3224add81b104320f1417e9191303e0b0c1ae825b1d3a09447b28e5d1d9a3e640ef803511a128f61ce95bb147a2e2c7af874b2b3a5d6c31086192a2e037410e83c52322517a7afca3d17162f2c2e88a3d1716387486b839d264249bc62f81f503f6290c1e28f7907023d7cae181b51de54c86395875911622164a264c5f873a566c9374b8b873a41dc10c93590e2a0f141be95c3084e060470e4a3d873a56ec5c58c5f0e965674bad86190c42545c6448a3d01ba08741e2919128cd317e5c58c9118be10725c5c52908320e74add81b104324d64b5383c5061652342e881812b3a4894bad95ed0c161884356919105863a740e781971912287c5c593211909287e6478a1f18295236814903520a23de407881df040e1f8c3f087a50f5e2f9c7518eab20023bcaa3ec78328df1c6c92c545fa8be519e1c4838b1671517e509838713f11a767f681af066e1a72a2cc32d1029317e51e8c5f28b2007a74ed5c301f24964194871b1d3951661c49860947b29347918a3ca89b2f0c63f97a121b15126a0b92db049e618218bd643282e322a00ac015062d3d6e00a8f5a8133005404c4149802a05229fac0152da5076e00a81da829b00540a647d5802a1f52171c01505c5079e00a81e68ce70054339502d802a40b29f0c0152d9d40ae00a902aa74b0054c5a5123802a448a9d1c0152b454d8600a9632a65f005499741f9802a07e29a6c01530bd4cb600a9784a62f0054a6e4f09802a3c22988c0152989218600a8860a61f0054c354d0d802a3432984c01530c5241600a8904a6070054b2350c7802a431a867c015219d175e00a85d6a263005489852f9802a4be297dc01526211fce00a87f2a5d30054b2252b1802a5e0a947c0152ce54a3600a977ea5070054941527d802a5fc2925c01528bd48e600a978ea3fb0054a3e51f7802a5cd28fac0152e4d47ce00a9714a36f0054b1351ad802a5df28d1c0152e89467600a95d6a3230054b6f518f802a5b328c2c0152db144be00a912ea2eb005493e5157802a4fd28a2c0152d4944b600a96a0842f005410b512b802a59b288fc0152c31446600a91f6a22b0054b2b50f5802a44aa862c01529a530be00a8c2ea12b0054ad85069802a56fa831c015251d411600a93a4a07700548c25027802a4cb2812c0152605408e00a93169fe7005488a4fe7802a44b27efc01524953f6e00a918e9faf00548f94fcd802a47d27cdc01523453dfe00a91909eeb00548624f71802a425206ec01501b900c600a80309edb00548314e698d820aac7344bcb949a0e245e54885910a58d27aec263110939a673487809e574edc9ba83e304823caa63dc80924e1317e63d8f2318bd3d4e5e38389148d3d161f997e883ab005405592e32126581489781d49e871c1c32a4f41aa7e4a3279cc24f1efd3cce05582dc9e631e64bb686f09e57424cb028a6d020e533a734d1fd1cd226ba794c0150d821bdc4da936130721a8c8fa871726253c9601595e09e4754fca464f1b8e925162787c0152e0206b494c849f06f23c2435391f30a4a02747074f0185565554c2b40b381664e8c02898409deb3bd41bc97009dff142c8d54ef5893e61543538647238d325694c871d0bfe127cc2a83790bed31d663a8b8b19293bb600a814d28ce00c2772c723101300544044ed58b824ae2760c6d112f93ade66f86a29d3b0ebc36c87829cd31934b794c5d977631740958a3c9cbf0e8c9ac4e238c3216a2708c1a131b1370600a8f9b250e0a9c0a64d258da24f02690c3ff30fd331e7088758995718e49874c378d5a03523ecc799111a1bba107d28904b5082e13887d8816b083c05a820a97d70e749394b458bca53b2599c6090edd2cbe2fe92b0912b3da40dd8894959f1cbc5674b038d5e2fea567c6af01a929b605582de948b02d4038401f8b6a007a50fc73301a9233631988cc94170a5c734496f843656824a8c2b3070522ee94d92a0914b090497d4893a89a287c5a2488b8a8a41a23f4d58525e11f76505838916951f561ce95bb30e10f961f28ea912a240fa350c72f0e662b3a347c71f0e361c84342961f2f950f961f297e51d4119f630285768cf3638c37746758e2e) (q (ReplayFast.packedGroup 6 0x1c840aa961d1d1548062468ec69e9b1d2c06e92010c4616a2762c46d0b5d3ae632f871d0b5d3ac67588eb91d8a3d32b23d75b22ea489289ec52130ca101cc42917f227a190cc2e5515aa2a33a232cc7330cb1511ea238d2cac8b411432f53718a724dc24ecc389070e2762b1ec1ad2c79590e19b98e6ac6758cc4ec838713b558ce1c4961eac4f276cb0fc38b153d39c60288e70ac3305548cc5617840207f42d3519b8e9e110c8cd55ed8b964b2276dc74f1db554061c3950091a30c8c46855e1a91a0b62aebd18f2cf956feaab9558ab1703dc16d556bab16598234ec1fb0d394c8639493208fbb1f74ab5838b144956e637b971d0d0556c60828098ab470f041e182151ee9565e06b95968acf159c94455a18802197aa62d34f29894c0e98193f28aab25b488082590aaa4272acdc74d06da0d8aac7c63f27e60f3cabe558b81f60b6aa66c03125065332abcc71f0c8a63129ecc38915212b0e2a78ac287670ecc36793d8aad70e1c3ee5559968e0e2c1618a20aaaf0e1c1c482c3140d2f5e5eb8bfb091a2fcaaaac38716d952463ae88b110b22044a48833eaa9f102c332553f81ae031419454c5a98a0a22a95c0c701b614ba08cc11915e9547eb0b86648dfb611437e54e98e4e1904b2c4cb18b6a32c2662d34f198953762059588a9a71b0c9ed54cf8512598cab549e58b8a2792a62c2f905b10e861b683a102a60d82a5cc7510d960a1434054a388de002c9f94191822e0642a4fd4e914b939c6056913d1ce14ad695a80512e0e136a561c7532d7527ae561838913d552369d782daa9071c9c59943658e3e0d9261fc71f187d4b3620892cd2eb90d9638b8364a8cf61749f0d4d709b530fe61f8660a65f034c936932f12490d961b393e106c9516632198b6a89b0be4b9654498a4a147406e53e18c5e5a029efd26d09a24a22981c00b0909305e2e592b9182e4b2288ac3fb22294ade0a685faa45f4d3c9a182d8a45b13fc37a852701320f128f8d5571a5543ee0b18360a163152cc444abdaaba2af27cfc0c5019218aa74fc32f072e0b0c74f4f67818a43ea7a9c32f072e3a7ea4b92e5293a3a7a445d0b10586222a795c7290a8a1c8a791c7291eda4a3a72fc51f0a4e037256dc5f30eda1c8a1d4c3a915b538b67e686f687ff180c71685710ade0ffc8154e2d8c06151c7b6902b082615da64fc62d03f617e264dc2d931de0b6a33fc71d0b2e19fa64cd74d0ae131ce38e859b2d5531be10080dc98cf439c2858e8e98cb0cbc1cb949f292d318e1b68e5e829305740a44c1bb12e0daa60bc3fb20552d763a882fb05fa3e7a5acc2832d552d5e28592e88dbb1b7456ec6db01b9277e1d189de95b70e8406e4ad58a9a4c0a525c2c328bd0c5e18b9824929f2d641a18b56862f0c5c5258add19120d747b388b7062e253c9048a4994922b4e1c48bfa929f322418b835d15ba3d9c45b8799129e2b4c7a982ab25e625f48f786ad0da61b548f886f122321274185837d262e0e02569c35d15ba3d9c45b879915a62b74644835d1ece0c5c4a78f5295a70aac4be94250d5a1bc4836830b071a63ac1c083c500a207024a7c8b70f3222c443c86b325b62536bf986f0862f5dac1ae8add1ece22c4644831718e6528c639826310f24adc1f18c672c0a02ac245894d19362d7464f937524a20904a95494da60e48b412093bb193d0c5e1ae8add1ece22c443c8c89129a0864aee894f062e2d747d894a4929f02ac97181270e0a3cac12093bb29490c5e18b8ad5289231ba4a6cadd19120d747b388b1116e1e644a68879129e2d7410c8c1715a63cac9718bfb15b6049ca2c4c17977a2b54a408c7095a721e495b8ad318ca5204c304b5da3de2d724a7c8790e5a306c185894f1c5a326437783e30a1a424c60b944915c9306e39686f101a21acc2868c16929f0aac40093a704824c1c4a74c1798de253ca5c92b6929f31bc7918c62929b306c4a6894f182e1bc48369285193b1bbc17380f3245d321e88c919c96bb0aac4be952f16b931f64be8b5d8da61b5488c955901b92b761ae8c97179a307c7b388b110f22b7464e88690e660e2452793e118ee18149ef838716ba1c1498f9375024e0f8c65185750e42151463e8c86a7c32b7464e93df070e2d743829073263e4dd4093863107c60fcc651927118d61b540eac60703a92b763198ee915b931f64be82ab0c8e4a8436986d523e25e6c0cb848b2af231f260bc6ad0d661ac460b897d18314f7e1278adca6c331fc3068c78a65b5c24ac5523184824cb2904c6b11e613d9e3ad91510e66307a75bc6d30daa03725e5c6d327be1404918441d873a4c4c9378c5f211a07ec93990f086bb1074ae6835c91bb1b047b3931310e21c6c38b8eb706fd107620e835d2ed62f2a20ec8dd073a43e420e8c8b17864c1c8fec24f15ad3d7e3a690e706da482430f8f7523f92f2607b83c4956b1b0437b4a2b8e9618643c248dd86ba573446e49f994560e245d348dd883a3d7c5e58a4b11ba0e24a33892d073a277c5d387330eb622dc4448ab513f22f1c3a48ec10f062fec3568f3093f318ccb1b963517f61ab4b97878693bf1d341b6934c91bb23745098387073a27e49b08a470e923b049a68a4906da18d44ef8a2b0e664682525ca4b07122f229ccd7370f05220e43b888328d14d86319872f2342277a20ecf5f08394cb61f1931ea643) (ReplayFast.packedGroup 6 0xaac4d78e68adb7114435352e78802199290bd09d242d2be636c86d701b921fe6788d531ac23474c30887e95e73b848fb4af180a24b9a56fcaf115f22b7cba08af2a75314e44534f45874a5b6a692c3b727310c762468f5c8603031c18e83012bc20b6c26a86fa963f1d2436898c91a4a1e0c28183a70c4d2b2e3988aca960b2be458f8ae9164e3d145824f5da7523d74b1b4b01a98e4fc4b1b48858a722c02011c63500462212b7dc6c1262621c438b96fa802b5f0400a416182c2187c2fd54e3a9c633b2c34c62f0515619e08c8b1aac8b4a0cb225863861e0352c30ccf107e6330ac2fc4150cc553e6a7c98a298eb332463a50c38a222942656c54f2185299e5b78cad0126299a98cc3f3263126be38b89aeb0bb5bcc3c05851894619ae36b86a2809f57a402793ba87ab0f54335584b8ef65bcc351583fa19e1a92c1ec029011e0304b60878d0a42107abcbd7972f7d5f6e01884a71e11343ebed8d0eb077142cc4157978e3a5afaab6c72f0e66310aa13c0d7284d31a66508c69091a3212111c2230de151ae2d98a669a0b06a40924551834a18042a884a70bf133f6682946b19f9535e38c871707c151d63909474a77f031c06486e6a067002c22e502f99125e5c6a94d059a124efc68240af815e535c819845b205d535e2308457207d33eeab682d89993535c67d83ed07e23322a6bc3ef07e232b282dd05b19213ece2fa85fb1f66535cc1e4e79af7e433c73c50fba1f60efac1cc49d0d5135be3578d6eacff59fc2fa4fa7a28e16b423f42bb85763e9a69dccf921b234eac1bc6f119f160c6a238d5cafb331443ad43d987b216aab72c49d23c15af6222868ead5b12dc8c35691879e429aaffc887239a3a6a8a1d1432d7953263238ad4912b225471b5457b02a1a1256ad45715aa00c28aac6472f353a6e8aa8e9b08ca11847544e9b9d36119c819532d805a107a90dcb190a222b8a56ed6db15ba1e0a8aad03520a2118c75551498d7e5d1c9968f4e9c7b191433143459c7a0d147354ffd8d622bba7d6c22522913c7e90d901a92c73ff44b14ca5994a3c7a7c6d017201212ec77144c78dee131c3514f83b09e1a9273cc6a50d4e023c4044e5ba2aa4bfc1e24a0b941639e472d82951f19282e7d68a0b1f0552fe02b841ea65f10644644ffda6f24cba263c4c72d593ece26395049e6b38d47fe8f35068a3eca2f3c5e70e452de685b8b78a8bb03ac172831310161e943f696e4a887221c9ad5361859e57fa6c0c4fb1b0138d69b08c92994b38d4652543f81d208328a1d14328b9486ea218e88a01b041c90d4e83a02e3a24231900891371ac444d4e7da01a39f4a1f8e8288bb3a2480b845d202151d638f83e0a82b2bb42468b12994b51d465247958d5e1e5273ed41508aa39f2998c1050a5d4bde17e86e29e3f4cc46514533a50643d488e40159e3e5f6420886032d2252fc0288015299202b406480fb096214ca482d2f7120a4a3ac14c35d1799609e14b9126b04b5f6478f92a516d704d409e9282941328240958b6a9c47152c3a58e22b043400416f52af8cc61c742b943df8c0206941ef4f439e864abac0cc08d01120b72bf8c5c10a8661fabf4c6390d7258d2bebc5fd2fad5f9601a87d6ac17497c9c5925105de582ab66d6cd17b15f8614e90eaafa304ecb4497ad20555f2e3589390af83104459757bb8bfa4a22bd6c335054e0e0ca0f94bcaf434114331579187c6049c33e578fa25a5e16153919ca78b10049e257838c7e5e6a09bc13f026e4a0abbfd09322563c0abbecbd91e822f4a810d0210ddd430e86194d4900720f44014ee18c463b82a2cc4591d114e3e1ae8c7695a71ae43494a8995a62a220d3c025034d469e31f945896bb0be45ae43ab8756469a18bc757062d19fe3a7867e9b834e3c6e05133a2664ed2bb4c73531314c26013930894fb114c53e5063ab42418a60bd36d182d5d563259836a473032491c4d13805a344a64bc35d192d568632195a0ae970b94ba54f639ec61a92893c05d224d455eadd9156abb303acaec4bdf8d722f7a427c2e9109d458e0f29162aa2f035ca8b564b8076592a430c08d10c1206e19b881a95b312cc56c530980364c22b38c2e5307d1ee607787b884fb0a4c13e528dab764a323c5c0eb2ea90bb6179878a80d70414035422b85da08aab02d7691721536ea6d9670a56356ec9585239819e48e28fad74323e94676add919c99571cec65554099e665024b025323a6462feabb6d0092022115480b5769b1c22d9a821d03720861164756575d80ae1082ba6d151241222da811c3b1075e408aba2c3b12c3a5992b9fc2191c215cf60cb81a52bf62c32b9cd2250c42463ab9ac39d2731343e86c8d0eae5b3b6cb07886eab830becae05727939e497c4e352e785aa4b9ab8ac5bd31252b2e3998acaae030e74b324c319862309ab6fcb432db30e2c50e56d38712278a7eac3891fa953fe1c494fead9f0e2c5a356cd8b6a2f92a80c3892a0227dab5dc389146d3446688855ead632ec41c48a3098671cc43998c329adf1ac46b7561188865aa431f96111db55a9627f86e4ad4316f4954568d8e421c6c9eb98cc986316d46184989931233cab39c487091210f4210566f835659b42fb87212c3959b60d585f8a91b5234b6a41a7805a00648ce90690546069c06e468f8e2a1a3ab2bd709283d466e22185c52336))) (q (ReplayFast.packedGroup 6 0x23044ee86710e661d64458832d13c60f8c33186310e3e1c5c31f88a724ba1ccc3ac88b711122aec29c8a711a112aee6a48d432fd234fa4f1c7330eb222c442c89e319de0e74add8d112b3a5d6c10c862123224ff24f1c7330eb222c442c89e3116e2224538915d1a865fa4a278d3e94e31ccc3ac88b71112340cbf4944f19fd285e099818c9417073c16883c493c735248ae8d0893bb432400f49d997c22f5c5f985392b792306934867117f6513c77b470ba12a5d92338d44f003e49a439381c92bbe5b5428988c117d5144e069926d09fe465a0e4d687003d06de5ec8bd317860fb4b4c401f8392144c5d481b713ba144c0e496d3003e1c2caef89d91b7e0c8c33881b713ba144ca2781c92d460a2c39387571cc2278cb289151116e0e244448a632fd229824f1c5b10ede2fac0b695cf1c4618224eec01f03921d5c38595df13b257720dbc01f0392144cb518671036e1c2caef8dbf1416513c6148759115e205c45b888913c6298c53097e913b9282e1c481b693bb0c8c1458a0b1cc2061c939838d073a578c49bc2711a011c2e0e485131fa906de00f81c90a265a8c55c8a17036e3f52338c1c90a266104c4c8fd48a27007c2898671126e16e438595df1cba2766c5592430cc924de93486710a26007ca2796a305161c2c19195df2daa36fc14e8389146a277451986391cc2282c39781870eb249cc458839d04c62b4c51d470b8ce2144ca8046718a262eba0dbd5df1b7e06da289d26913b2287453881c9003e513cb51828b13b22aec28995df1b7e2afc0dbd6d50646513c1458e61141606040c38e4524e60de40db4513ac3e2fecb678bbf0e661d644578817116e22244588859108209c431c96350ce21ab403189370d5a42dc2af870b06920e349128513167d2efe5fd87330eb222dc444838b2ab25fa45a74a7193b22fec39981c9003e513cb51828b15761d64457906b116e222445888590cc262ac332871f0e2e490c1f195df216e29c45df8a2113b65fa45144a71873a56ec3c196470d5a29c25dfcbfb04c60e2caac92eb169d2aeea2787572bba28745e98abf17f262ac33282712486577c7678093168524de1f186630e2e494a289d0b70abe2f445df89370e1614ecbe4834d06925bdc28981e90f9e60d2538cbe931822aea4ecd2690e66007ca2796a3051627645388759116221641c48bd513ce53fc19195df20023984505818727f92f5633098ab0cca1c5c1f1924322ba577ca9c839d2b761e0c3c2861f22e929c600f85b90b6a2e2cc5586652486577c1ce95bb2c8e55324ecc1c90e66007cb51944f0e4e1d5c5388759116e22bc444906b13b2521cc73828b17aa0c8caef96d52002398450581870ba249cc3b7838d06f2182486f860b05925eaa5eaca232fd2555a4ecc7330eb20e2445b8889289e62ac33292432bbe0e1c51189d92aae5fa45074a718b722e2cc5586652486577ca7f401f803e4abc0e4801f14e252645f04a71803e29c45e3c38917f929c6399801f24d22a5451289ef0eb60cb445b88af1112205ca278a9104e26304bf4826706921ab454e8537071a48945384ba9945a2ea200fcbc7003e0e245d74bc7803e28ba0dfc539114e18c4330401fb1ce007c399875b071222dc4449269150258dca278a7e803f28749348bfb0e662f74c738b01037e007c1f1960917f1007e00f8bfb2dbe3bdcb088be4837f1d6c0e4838b31ce1d5caee8bc70c7e630c4588859108215940df8bd331c2130a5e3cbc717aa39b45a34bdd839249a45fd8ab91602513c5ee52afad762ed2516c3891459286e5a0838b14352ece5da8bb3159e2fea77bcbfd16022fe2732c38913d90726aa798d91cca3bdca2795df064652ac2d881c9078a0e3477c87330eb622bc40b8fbb2bc5072684c81c9255d52aec6c8ef72daa5c24aef900131ce0c8c7308e651416061c1e28ef90ebe22bc40b838d2bc6513c7ddc3892e153bde7328ef71df30e245174ef79cca3bdc528c38914a13bde7328b8b31b23994a55873331ce39b6c7c830b0a220342732cbaf31ce6364399875b1162098c73285b117a65354736944f2bbe4de4b6a8fe917f2400414e8bef25123bdc5fd848d1f753bde320984105524b6420190990ada57d40184e6d97a62ff4c7098fb01a106de0db81bd1dee3be2732d8e731b22f0c736944f2bbe5b541918bf920025c241388a0b251217042b48be50cc610b4a2a8e649cdb2f4c5fe98e11cda63ee18598f985be0b6480098f7ae1222e2c73cabf0712279ac71c6c1137123761ce88dcb1c314445e1552197c243645f94fd59faa5482c6cd8c5319b280c1c38a1cb18b0e2c1c48b42b0df1d2cc3758b5842a0874ad951d5893e615a7b1c2ab1ec5382670491d4823b153c08e5899abd2014c9dd54d597ca16dc5e1411d8e960474a6a589783f60372c49c74f2495624624f943131064efc27f878c84eb05d413a4b5596022d52a83d34f2a0d623ead483b706f962269758ae68d7f16e48ae46838d7e3d3cba397090b5a1a0aaf9c0c52be561fe1f2848306b961ce86284e0847308e494180cd0511194601380290ca161c620c80af06b956ceba18af8a2770314ad9510ba21644ec150586b8b824aa2765c4ff09fa1e1a748c4bb096a3b2a1a2c3451d215f0666f91daae8336fc0e0818cae0f126406e56dbae0e5b6a734c30f0599220e4419374935f) (q (ReplayFast.packedGroup 6 0x22dc3cc88b115422fec55c8bd310f22fec9db863504c62a8c5fe4ab9a2a222dc010c3232a060082550caa1156f200418582ab22a222dc3cc872d17fa0354a1286b317f12a8e358867895430c8c4004a9f86da258a500c3231f5127fe1b68e00929f004c5fb46718ce254cc3388c00922b0e1c1c48a0e8ce32a8c48a8a9f15420e1c5af8387154e27fc1c39151116221e412793b90cb6049c1f183ef165e5d2439085430ce2253a4ffd633049e0e1c8a888b110f21cb483993b90cb618c41c4832f2ab6049c1f189ff165e0d0c5004aa1953e1ca45a183db2db119c62e58670953f45444588aa300262a841c38a9f070e45444588879049e196c5b383f316bd2a868a888b110f22cec5a78ab715422ae25a7d151116221e49c98b3d97b20fcc5e94b3ba2a222c443c8b3b15422cf2551c0132c7e245400993891126454419783972f5e54ec1a1960716e928563599390922b2a8c6708aa30e52245450a838707160f6c5144a15969e0e24bb58a0e922b004c551872916a60e1c48a838b07b6285248acd0922a222c443c939307c60e1c48a8bc32b125b625a9cb5f00262a8c5a98d089a23093c5a54b53a2a222c440888790a322d0c5a9865b29a263141f183ef024e280c33e8b2f2e922d6c2de8b7f0e420d0c5b94d09aed6224a551d5350026569c551838717a60e1c8a888b110f22a845ec4aa380264544458887916ce2d7c550c3f30a32196a54fc87915422a7c5518d0387e63d0a680c3f3263d33fe1f983ef271d33961f9865a99c35dacb194ca9b1b63e5a614c5190cb64b6c5fc8d5d22a222c41c393b90aba2da24eec75713b92fae080966097c306241e34bdf8a323e5a5eeca8d0712301a5ebc61b1d152f56146830507812f466f08ded052636725dfc30907892ea625282c896573dd488c83c096230f940c4976c95f738043b74af3835605d41014abb8116023c2fb4a7197f6093c59349e38b7250da4eed5dd070e58124c3d13b1eb50d5e073835692af4e44b1086ad12ad1d9e2e0876683cf150c2e081e68743190435494d3137107261d6989c82830e2453f41378e3a04dcba4401380260e5c00996a700260e5c0e4954f028106569729497269e27720a0d44f0282004c1b692e5269e0d840b783c28283513c00981c906da261c934814113c5053e3598a9882830db48fc92e5269e0e84c298361029e050415397a082830bdcad795a9303e467c00d81410329278ea868012930f1984b5194cf30a514ce20b84030a651d9e949947702ae59ec8d384030cc519c61b6813b0432179c02381948a7f14fc64945e78c0a551a261c36d30a5072600995fd0392004c2f3863f0ce20c84331924309860b74046863f0cc64b644c344c38bce18fc00987510e4e1dbc26186088ce3179c31f926900261c9c33845e78392004c2f389e30642199492184170cc20b7438b808d0ece4a0a4f1c01324d2179c1b6839725ca525c7f488ed13bb52741b045e78392004c4ee85e72ff6198438b958493bb0724934801325ca56a4afb8e3c930f100c1538f2291830cc4c4d47e995aa00c439084450b5d19c63a8832f072e4b94a4b8f5311da4ef43f49778839307242b280128bcf4afc3324565872e0f021b2c3650cc1150630c90e68a7f16dc68f428185023e0a261c32f0bce525a133c3a30e9a4d320e4c36d0025007e86d94d48027007c93486710392004c393876f073a099c18d8243289e4e62121c7170cc1004e00992690ce207246238c4b289e1cb462186b301aa0c2c16c8c45053a4c520dfc40f07fa44b2009c01f2ed6007c00981c9037e277439987270486130c3b7839d04ce0c2c06a86ad0f061c5cc61853e84cf099c16f453f8eb622c4434885901aa2c5c35686af0f0e48943c1860b02321d249c28ade8987090c00f8013039206fc4ee87330cca1bac3ad88af20d622dc3cc88b104c621041f1853f0122022405284c324362b5c1fe944f212a1504574988915dd15062608b17091a2c22261c6ef09863ff4574453f8dd61d6c45b879905ba0b7c04682a706161bcc90d8ad72e7e4112121c733003e004c0e481bf13ba1d6c458886904862344289cafb16562bac58885392b95090e00981c9037e090c58c426783964ff2121d44f0a265b520dfc01f29360722009c01f2ed623041968733003e07244ee92692d8a004c3ad88b1037e198c318871f0e2e18fc133824324b20e745c68f9924dd099e39993a913c506fe00f81c90e66004c0df8a71048719c493489dd0392004ca2787330eb622c41318cfd01aa0c2c67682d916020a74654907519c106fea2792691182277439980130eb622c419681bf13c5004e2b289dd24d25a2c33888c1065a1ccc3938af30cc61c7438b863f2416330483385791576261c6818ce519fe12343ad82670a7e150413888af1f02205c126824300252bce934867113ba15940e4801f11820cb43998cc105ae513c55d8d0319ca33fc246827117be2bcc6b34abb9abe34c4a728d588acb159433249e39a5e2c04696456593c6007c0e4873315761594538caf314e2329a579c40f07fa0e74add978e95a73ca45794565a89e23041f189dd03925aa4145856495770f8c4f189dd24d2072446087330ce2513cb5486df0516159467e80d51f4a0a447e545658e661d6445888590aca457419e8f8504e234b2538ce6d18d9278e00f92690392) (ReplayFast.packedGroup 6 0x269cc14825b180219647608bfb0c6a4dd4838907310ee16c438187331756219c72895cb1759269e1f789a68cb31964839839d0c6a2bac5fd468393fa071412086830e5a0e2499146838e5a27f40e28241071245449839073116221e432d83e307e60fbc5ec8683062e2fe45eb8a2104b5291e356897c944345444578241116221e432d83e320d618c45f292710d5a560c5ca46839fd21a0c5fc49fd838a0904517873314a607141208a2113fa298451793070e661d6c45893b92dba049c1f183ef165e291cb508a87163e29fa530c1c50482298451787330eb641cc458863516a529860e28241145e1ccc9838a690eb622c45af8b7514c129a66808a68944327f45148a110e6607141209323038a09049838b75144127f639681c5048227f4529ca5320e527f60e28241260e1cb43b8915120e622c445b88af0c621c1c3848879102221a43cc906b0cb60f8c1f983ef143a0e1c19f812713fa2cbc52396a114cb280c53b823726f6615a523d45f148e47a418b49fd870e18c44fe8a61055649c48f48efd0d5a29941c686f106fa0c2c1188c9a97af4554b50823124812ed6306980e8ac70fcc2b14bb38c8e4a3a5cec6b331192e565ec95ed17dd10de8a888b70f32222431984372afe11547204915922a559259fcdbf2486120250ccb3f071628625bac39d1e352c16075972295cf194c67f4adf82aa2f5a561c02d1585230632588c095971934c2849d98c9a60e24a7c5471a41222e390888a902b4c44a3b46ab8e524292350c2c30fb919e6191948c8ce30e8cacd45ed95763bb22edcf0f1dea32522c4c7250b11144e0459316886b375c74c41c58ce219e46318671073a19c4009867916ea1a8446d832106361aac28985db0d5a0c2cadd81c50e92599436d8edf1dc2189c5c6819d06560e0486e8a0b053a049c21a87310e662eac6198c31184a2054565443581aa1d6c83388b110b2098c69d94691abd071633880130cf22dd435088db06420c6c35585130bb61ab418596ff0dc65cdc91585050a161c3c395874b2b5a53b406a819725e20a741688d5f16325dac3b781c3038a21b4b5a89d9049e10d22edc6010bda069494390e11eb60e02289c671002619e435088db0636253c3c3860b0f061d24395871b244a1aac5ba837d215e0a74bb5875b116221a42ed8513160a2b7c98a973d15cd176e3388b750f061d2433c88db1cf61aac3c386a10636253caf895bb0e362e347bf837d05a2489485792f10e1e1dbc0e181c52d6a1cacbb5875b116221a442c81970c160c2c5ca824f002610d4a8a80d119d253ac68785db0abe0cf47488cb6972b19c43c18b750cf2236c3a486ab06162fec77b8bb2929f1e0c38c87870c02187c30e96bf25d11aae3508ab90cf11a8633c82c30ce20e7435586710da22dd4356867911b60c2c4a786a101aa49e24a7c0130ce219e45ba86ab11b60c2c36886ad129e0e1cab680d5172a2e7431991a0929f1aacb7f8b7500261ab45a1865930c6253a355c6710cf22dd43558bb5073a19c25dac8db244a1e1ca9f95af0c4d1aae33c82c30ce20e7433880130cf22dd446d95af267e1e0c3a487170f0e46a410c93590d5605f409d818129f24bb4c3846ab8c024fa40e895c319be1aaa5bac6710cf22dd419193792d8a236c1d3917501a52dd633c82c311ba19c233cc671143e639c33898d9073a2bac5ba8679071228bc1c487332342294e31a8a808cf3294c33898d9073a2bac5ba8bfb17fa2ebc399947317a6531c45b87991162098c31a839d0cf21ab43c187491ded2dd60098b4baa122fda575c2ab2e5e53b2529c67131b25b54aef839d054649ccb688fdf0d9a3b2c9314a1fa3f2277a4a7cb4b176a3024601869a91ff0e74add8a1e91fb44640d583808ce323fcbb5867111fa253c5298ae1963a093c6b186351e2e41cc4c4873318962a8e1cb832f2c0d294e47e80131aa919c63388ab911ff23f4a43894e91fb294c47f894f0ce2004c55c8ae115d645444588879056e086409d90dd2806065c47e9151116e1e6445882630e5a2dd431a947323422a8c58c4b75a1b6454445888691a32546c6974aeba2a222c443482190276436ca0191f1250a13343588d4e95c3294c33888ff1572253c15b8ae114ab4544458887914aa23f647e824f15d34dd465f4a55a2a222c443c8b5f14a92b8610c80131572353c7d88d50957320049dd96c50112029459d911931e21c7c40481a12541295e65c948115c12956676948115e9294e47f8ab90ce1278615595e93132013c00c801d165e298c38f94df254123fe47f9151116e1e644588879129e19c45748a550712278452b824f29024c1c5294a55929e19c447f8ae922a222c452a887915d6639c1c49151116221e4a408a8095d7004cbd395e93132013c00e8b2f14c61c74318973b10260c5a531d85731e212a252ad151116e1e6445888790712279c1279375260e196c53183f314ae294e52a8aeb14a5298e5318a6514c22bae155942495d3004ca8448ff8ce2577c6df96d50646253c54f838931ee279a47ed151115e41ac45b87990e5a2bac57488ff11fa4b4c95d8f210d6240824f7c72d13de50b454a4b5f90f2340a5a9ca6313da0fcc5a7c24f2db9253e4a78c0096770aac78083812dea14147b24aa1855649c4a0f8eb71f05253e3388aa1129d2ae619188db071a540c8364aa1a2a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4641bc8885274d046605e813b02120c5c97180ab0c0e074c08a808b024e194c0ce84f10b6215dc41f81190a760efc185831b05ae61cc86283f92f0a5dfa08cc119281e5b322bbcb3b31d50b5e3ab82d72ca24aeca52453b8156181c0e992e302ce14ec190831b20f249dc2d585a903f6141c93e453ba74e29b4117924089e302ac97182b7036213c480d8f6f1ffe3b8c0bf81df0fae00d474444f182fa06047bc90291de63aac0ef97e4862f02ac30381d3064649cc1bc93a6821302f416180bd043204ec05e8607108a5efc05e813b0a7613c4303883f0aee0c5c4ee86bd1252031c050852300f63844c3984dd021218dc1fc869f233a22161db8afa8d7b194c628931d185115de41f860701ae03641cd819d112e0dfcb18926b20d2084439088990c4a1b9c222988a862f02f409d883f0a76194c12d84f1036215dc18b89290142109c70881270c6e1ab435e830b110a0efc1c6906d19522aca442c16703023d1c7bc8fa320ae3bcc0f5803f058e1f5a31bc8990c6e1a9218bc65304b62f7c05e813b09e220fc18b80c701424efc7c18e11113218de1598030862f13c43af88af017a04ec41f853b0c6e1ab4b7f8317110a56bc84248858ca6096c44288b903123e8c7e382911ff12216329825b15664a1457a8acd110a171428c8fa2910b511c1ad8885247d0c5e278865304b604ec05e8607062e01f44b98bd10edd25ce45b88891162216457a8acd134e2942494ceb70c6d225ea9f839b077d2116388876e907f04e4b1c479d893e51e235ec75f116222dc42c87990de2548432cc387171d18de35286a3246e5c1a2bbc62b229637ba29dc607093e50c47dc81a52cde3bfa278c13b017a086485e97bf09e20e641cd94490a7603240508327021230bc0be84268a770e6cbdf9119219e37ba278c6070ede1c5446d837f064e067485e97bf219e37bc8634269a19e1bda09dc0bd0ca6071421b813b073a236cadd832106360b3c92c94ed07021c6c0fd8ee1034a317a09dc1c5048202f409d85b109e209a429d80bd20e6436c1b8453b8e021d6c45893b92f225b72134c4f10ca610dc15b82690c6e071412085770c6a14ea31bc4f1038a0904329834b086e02f410c8705024e500c53186310c8e31448394577a44627f2278c13b0b62071412080bd22fa1d6c45888790cb60f8c5a481c5048245f43ad88b110f22cf432d413b8ca607141a58241086e09a405e875f116221e49ba813b2772049c78b865b0c620f8c2788605165e15d4390854314c615dc6698a57068632ca2bbc3e3017a194c1f79589062d13c613481c50482194c21b875f116204ec78b86312772049c43c937506960adc05e84f10a7729546b144f18432500c531434b805e5082136d52f223104ee0e2824104d21d7c458887926ea194c21b80bd17f63c5c32d863107c609b4302813b0bce56242bb8b2f05a614a418b8b110b5a1aa2136d17d2ef9091e123912c84d302f4329826911a210da134c0bd2ed61bac05e84f1064614ec0e288db04820e341348ae1180109a6396915120da518445888af09ee21e4408881726ea2c5c5fd8c45065a578ca68930720e6196cb81834b04da09a4021810d0c6e1af444b87cf0f1e45dc4c28f4112e514ee32980bd09e24dfc19188db0a76598432c86c3223119669bf92630a3e446229dc2ab2a5d13c6329843784b607121f5caf91bdd0a7ebb797091f5d094e15593bb0152028c4ec8089212a4674a0f902315f21264353424785664672114c3890f3902f621b8929107e08a405e8635145a1ccc8d096d2817b0adc31a865909663be4399832d0eb641cca3988b1115e094c12383eb04c6229c40b925f0a7214ecb81878f2c161ff4422848f017a13c414f8692845320fc1148929175e1ccc1ce875b116e00845fe8f310d5a1abc3c1874917f120fea7f98c5125228444fa95b713b508a6494883f04520e2451d86350e66194c3ce907292536364510892913de08a4a434a25871228ea510d8d917f620fc4f7c39d15d520fe1148c00886f485432c4229a2a222dc21b883f004208a49048bc6845320fc8a88437116e4824114802113de289250ec2a301b920fe1148bfb071208a45404437b18a08a48a888b110f2194c41f93752a1508a632c98d914d208a41c4872d17fa2adc4a09013055627645299271212a1ab40548a972b0108a61148a6931b20adc5109151116e2224458886910f21dc432c8a1d13ce28bc54188eb05562e7477492f314fe18c4383897d14ca466c75b422994d2636451086590ca60c5c530860326ba29dc1c4872922a222c443c8bfd156e10dc155824117f2276432d864707c6294c390871b066e40b41144a778ca60c5c53082b70cb24544458886910f21dc450e89e71dd2093c31887070cb61c1453283e31e2929868a888b10eae29841c495dd27662f62530c85914c129a6c6c8a210cb24de490a8a690a42498c356906d071a49cc10a821d219d29a68a888b110b229a41c48a6194c229da534d151116221643ab95dd2d322f0c1f88bd894c329744d38a429443288432c45db893e615c780871d0bb5286e50d83892a72286a529c2ab24ce63c4979911894a334b4c468b089443435c389871128624a6435696548cb3194c32c49fda0e61ccc62549a787e21afa341c02d035d1966341865914a11a0e5e9865993fa0e2434181c50482) (ReplayFast.packedGroup 6 0xcbc60297a7032a096c1589689292e0e5ca0986a30d8635040d58f7501ba0f140828fdf1c1e35220cac36d03292cae6628660832b3014944864125ca0ac4159832f2d125e9ca4b839707820f0c19381ef0386433c59593271a1a2ea40ca4d7384b63784591cb232e61301697282b12f4e0db41cb8d7296472c8c6029569169935ce1e083291acf08749e44d49838a27a26a0c3971a770db40ca4d05917258ca591cb23180a2e5a4f4c9e91c75294e7078f9e936b4b9c009402980525af456a401f8eae007caee48718e4e5332265c64125be0aacb72909514a51276320949b055661047b1985531310d6631f87432afa3bc406d8307089250ea133c36f04cd09a612081c48423526c5754203873a26d437f86f9078a43c476586cf2b6107de1b9896283e30aac19196d531d6326c73b834b00a208cc19a90b31e1263c452993ee82a7095c9584113811e044ca598153095e12a406480d904d1056612b82550061054e6a081590cc205640a941a9a93e2a120acd4b30e3a19047e88fb282a752cc6b3865e822721c48ff926909f24f6c2658641011e34ec10881530ea207c497d815902260454bf78e5f040605e4a67836082b31c64320930f02b2397c7f881a882b3056468241a98a4e06a4b5b8159219e1be20d4c5270c8247fc93480590352397c867983f275645aa0f8c21110e213e48ff93db1a7649a42658527093a054c38c808f0c824a4423b8479005608b411789b9307e1bd4b3a980503e2600c43891ff1a7613e49ed8211286a054a0f8c35903ee07c4759965b13cd054e8ff926900b21c9c0478641261e149c39181db045a08bc6e38153307d084643891ff1a7611dc23584f927b6132c6a4945110e247fc1e8821125e247fc9348d6780b241a2108cd3b10e247fc6a49269099613e49ed85270c824a441088d672c864bea6b3d2690c82023c393909d045e17c4c1f82150405084602c83d10c82023c3938117006240b4c02822f0be20844c1f449d80b24d2c9d782550939352643891ff09f24f6ca1a8d418bd24a2269dc87109f247fc9ed86412f76501a68fcfef1d420a547de4871aa0a5c5ca6c44cba3fe132c94446c19a3e21c4360850323fe1bdc37c93db0c3e47d268fd4b31a3d34865c792729a3f12ac7e885050f0d03de07b93ae9a33344432f86430c8254142414d11a3fe53ca428c4b52df20f2c4284d0f80c6021c27691389a135d14b614d0384425d2c148827a9a03528c9d84cff9ec202f48f84ce19a8230f41388b1299b7147c1344cc584b60b0c117961b23fd28e69f1920f0ded15de1ce857715d516861c48a388b3b17fc8ea98908b3316642d0909c8b2f16742cb909c996f0b3c12d4281a69e0a0466248ab89ca12d44554c978f9620cc2c184f32602233a635c1f303ea475a573c35d192e2b9c6354cb380324cb2658d427035e5582654c0c723f532567b6857298cb62bcb7f90d0986301740318e7e985f13fc3734c2991461a223dfc50b0f7d30969da8e829813023472489d091830a9c4604bab881e0ff45d590449807189c3c04bdfad02598c8684bd7818e57825e7d34f2d020df22b7c56f080640aa5d6d6a90062095c8314bab82ba29448918288973b191412a8662972b1c7496c8f6c971f562caf04b6b8bfe47225abd477087640aa528c75314a12d4e27f98829693127c79d40ad815a00640289062968f1c9c29094a1080e6194c4295a112da1c7438b9283296e4ad22c3d29116d6161a5a0c2c312292cf63208f828d0f1a1c32295768d0f56848158686967760940094b118a8a1ca45b1957295f744042264ae1a8aa4ed432f4ac5845a331255ec65f0cc201641714ab3a1ca2acc1e14ab785123c94c234ab382de5f9a556c401082a43d254bc6b31ae529fe89584dc94ef1b7c6bd8ffa94db454c1b04a69872e06560ca875118c928365b7812b14192996967952d27cd2986aaf8b4694ab2fec1278a548497092c6888aae8497092c1288ac494af2af4aae824b168129565fd825115592286450933294a30cccb5c479d98ce189c873413f8f3a04fc206974894770fc45e74a2d8a6e16cc9c1483f843220fa4fec529083217444fe48f7a13623dc26f4a218c9a62da4fecc752b9e40c44fad05b1ac927be19783ad24cd27766588ca693b7055c74783a321ee594c66d96eb2ea1269e3ab95dd23322fe24b9d00100fa01342704929a002465408084e08cff055c22191992982152c66d8e550cfd239e15395e491335624c5088e707f61c745314897802e00a420f96c0910b035c06c86e8908b0234c5d479da22a46da204c647229104263038108814f181c05384088d7b00fc07191e48d3360ec3514637a13a00c22f6c18703024b8a291c60724ea1e72084c83f021218da24ec601034617b21fcc49d07f2193434c42d78a4643b209dc60724ee1f52084c1a10266074205ec0bd02121ca483b813a821302f409d860702121af416b48098c0e1af69b392770ede1c5429dc39d171a0b2c9378b570f050b5e05e821905ad13c628385090f0d0b5e084839d05ad0c5e30e86db27810b5e08480bd02760f1416b80a10586181c85e92771fe24c4c19442d7817a04ec08483c3107e0f14303842703a65f3409982c30ede202493b87151fe21e143c18f9b09ba1a7c92c4109817a08640844119869640b2084c0bd02760424055860703a6)) (q (ReplayFast.packedGroup 6 0x35ec08e80f12449047693485c330ca004c0488d7b0e961ab407788b90f060e8cc574091a4d203bc04888b9023a5bfcb9483070dc6142ca604091a4d2024407795af25ee4cac47692e51cf504767fd8eaf052e3e92078c2fb1d1e0edc14690cc8123170cc32801301e249a407796a90cca19841f1840f208a18c438b863f1ab6531408e809102860b6467d80f91a260a9415c86ad0ab635ea15cd0cd26561b7c17e8d24854b2cb45988aed282a1abc211869082870b4445c8b1a823b5aa4330863f298a004c38b863124d20b7c16e830b053a0bdc08e8b31165a356c3578e8d0d25047608e97351af5047699597350dbd03c6046808905ba022404693550572247a077c0ef0cca1984237840f08f650140788151250503c6077866508f61984237940530ca004c2e1808d01120b7448f81712d2903be02580f101de4de49b440ef823a03c4077800b1db6012c393845325064e8cb22865f310a4a44117847908de11ecc5586ff0bae050c1528e7915be0e82152c5d7008e15e444297130ede0b0c30485d3202e405480896ad1dc5050e37f8171076e169c089850b1e1245c208ec0f101de012c08e92830cbe11e437b411d81e21bdc84197b50cbd03c60058edb0096171403d80f108de047406580cd019e5d0c9b48e5126fa5b240a1975102ae399a0a1c2a52d1256ec390832b0e360e342d585a50286182cc6a895b0f2e2732152c0cd0e965cd208ec0f10cba0ff4077800b1db641140ac811d0549156eb9c9180854b08bc35285c500f611bc00595bf054a169c0b898d4854b08bc02582a50c2e321a152c22f04620b0c11ad4df2165047607880ef208a08bc118865d00163b6c08e830924b2613a08ec0f101de4114117823106f903c608e80f08383142427f847e823b009cbda970e81e303bc0258b4c81df1c9c07780f10cba102c203800b1db6170c08e4149804a00ac0a4411d88f611bc08e80250016054403d8e8b27f21c6c0e0817d02ee0454099987d054a1b7cc6a82351ab50a9634c850327b6186c8c880dd054a578211ac60b1c4e0efc1c694611ab90706237847b02a24fe438d8e8b0a9e0474016804b001604945e786990382060c4b682350c2e206c599423583f608d2275cfc520aa19a481f41c1805a05442378e8b0a9e11ec9fc871b024a2f3c23c84532426070436f85791f6a13ac6ad901b202e405499290111dc6269c1c48cdc89d74acc80f40f181de11e4936896c81df01ec0a8802d005600940f385c5001603bc8ff854f1db615e44b6970f12c61c5ca0289e508e64fd436f8fb5203e406c80b8f3720120bcc67e84eb0aba3c640bb81151ede3d5c078933a88631acc3588b2681df17140774205a402352a077c02d004a002c0258205087e03bc3a9815d21ea0dac03d83a881df0544102843f0306153c0128eff0b5203bc311896d232201ec8c783c481df0814239843f23fe002c76d91710a9e3bfc2d4860b040a11cc21f818323fe042c01680250056002c76d804b0b8615e422986df12da5c3c0f3807b02fa10c477e80dd1d2e46441708a7731ba3c3c0778cfd250a3f2c57f8937185903be2ad8f3d01de3fac2ae8f128ab73dcc2ae8f0481df03bc0ee855a9e1f41647a3904b206a3de47fc905103ba021c25a884e94ef35ec36f8a77209e3d2c7bd905501de021c0ee93049dff00ac38b970e840b00ac0a882049dfb032c0fd843100612916285877f2cf9010e02191eb107220f485187ab148a59a2778c7a51a1d3af625c8094993f017423280e922123bc23e4cc9f0c491ede1eb85012136429c3db80bb31ae06ba3dbc3d70a02429c962909b011e00ac00c8123024216a4a648ebc801f3a8c3d887c901ce15748e2800f0f6d3be62cf909a919f03bc1034613821a160c30988ce9def04344674ef58dfe46cc33048ab97ce44dc4554ef180765ef2776d6cd17fd08363ef820c9d6f142c06e4ea790661f2c217800f028d3a8637b85c7283a142c9c691709d330b1c7044e91af525b8a08cd3650231145e0738517012d1ede25d87b69cff458490e4e6d8f425b8a730c1bb22365ba26dec62f2c1d29966de876e815718d405592c30a1a299272ed4491c1d395636f901e9177069445d45238a460b0a728c6e72b661b8a722cff12bc132662a285fd129e32649584e41b10e0e848ff4e3b873a0c8c93680d309fe4464b3e80fb31d527660d380dd035e5b5a289d26705565bd4780972f13b21c6c1c092f30a0a47dc84285129c470aacb7a8f012e5e476c28293bf210a5782053d0c5014e5dfa708d82d11b5226e93382ab0e3e3e0a111d2d311961e6497e95510446226a6f7c1ad2fb5375e72f926c9b8f0b0c9398d4983861dba056c521080e44f405693e094b7528452d4a418712290269dd32f06b931be7e18ff5052a3a9a1abd017264a40541ab8ee2979f17bcb794ba9ac52025a466c4fd18dd10c638e871f024901d639788cd1099003627a866900ea003400880032f3e10c25a6d2830cbd28362e986248d870ac416141b5836a3b8a261c4b71dc512665068b4c8563525c97282b1072e3014261869f09321b0c193809927911b0e37d912f0789126624c84c3072e129469d4499a5ca130cbd38c05032a096c158832f2d12525c1cb9413033a1b0c24c81c52c991b0e863821b01b9130e1cb96a725ca0acc1978c052e8e2f3c1cb84c325ca) (q (ReplayFast.packedGroup 6 0x274529423d802e4db4c1e423b8862127c11d85ef059108ee0518431093e11e4156823b011a0b2411e861f28921bdc3bf837e847b028c218849f0bfe126c16483dd08f208f411d88ed092e162c37f91710b365804b0e967e8b3708f411d801b0bfe587481d862d01f25e6c0a284e08b17028c218849f059211e4156823b011a5874a244479856a56a48ef44318bfe1dbc2ff87132cda17cc21884791c1d10c638985ff0be659b421884798a3a149481d8f5b0df110c63899479248e028c1bc85ff0f1a03e45e440a38bfe11e4218966f25124dfc191858b05be0b6405182a31eb6512437d458b886217fc3b7928926fe59bc23c858b05460b4c72e458b86461c549bf82db06fa028c7eb86fb0a3a4462218c4790bfe17bc24b858b0ede1c54191961d06fe0e0c81280a30a4a10c22c5c4790936125c2f7808f0056006419b928d2c3a0e0c8128fe701460b7c2ff92891ced11e62ff8abb0bb60b242ff987688630b6c16f84e1054e4bea055c6b10c0e02aa111c6b1044508461ce8210884762fc00943678c82615c12a82572ef6129c018436585460e641c0435f8a964bd2198d47317f50bfe15880bc859728dc3598a32857310c459442a5814a0b6a102c3bf21f6058c17f4111857259245b38205184e0b2cb42811106460a9416c970904710c96bb98f8482232bd46138bd9059633ac1928ce90c6608140888ee90e8221dc439839d27026232192cc2705965a14b248b67040a0dcc7da96a905150bde9d8944f314e01648e642dd88da629a165d3d304090a9615282b9a8260812152cc272d0a39cc102823986e63ed2102c205054a33a2102d64916ce33c415c801315ea09546538205184e2f6411c8cf30e6626043ad88b7115e0e24444879920d62974a4d8ced2fd233ac1658cef0d624e449698c6d071a06fc9d842cb8646203c46d98ab1d26446215ccbd92976238211ccbd92c922d9c11c82a519d2526c47042a5840a02f46784291864649cc10e8215147908e66788ced17b259245b382390e361d2492c8ceb053a4c5467788d111c108e61028cf1073a59245b380bd19d24a244c0926f0f06142c11c861f0bca46441c083c5043a3d6a11cc239040a33c41ce87830d5a49bc2858c270e66107484698ad19dd08e61ce878324de142cb248b6713025d6c8c883c5047233ac1028cf119da309c57a88ff160233ba11cc21d0db9081667881e3ac922d9cbd3964916ce33b40f18397292e2f641c48a5d1b8e1c9cbd98ce911a218d49118cf283c733b41a0897b12fe33bc0f18cf322a24aec35888b7250a41b43cc8c9c83c759245b389811d1e0e8c633874d17b20e2452e832f05965cd468492e882b73f9c37f411b8c0222ea088cceb19e625ec4bf8cef0d66046c0888cf1260e41b4a5491512b0201d40f688b705ca0a443ec411b9c4a2bd2088caf52f6233ac9d087bb06de5a1461340c3851a1d249eb4091a5ee236a008c09102363ed41a080ef08a63a2406180111dc608147e9409181de046c048811114a21d4c393805125064e8c880825921ea42741b3858b0b36121c2ca84848023030c0778e8902363b6c04881111f6a0d043298453045e45b45d58ee323fe402401a967926c250643d087a31fc64054890882b05ca09e400883f709663462061c157023603bcb2d8091022229443a980c306ce0d849d1833104b20eec02a818a8223046c7da834101de15e4045808d00fe02240478ee31d123f4c80a8f5701c20bac0ab815b1e6e407c0f18111316508168de967882b75d0c06780cd02363b6c1c286e882370244077857908a608b408d866708865cb41a08c3102b6022c0468089011e3b8c7448fd3202a40447ab80e12e3613b441c883721464f5479b835f1ffe0794c0e415b8e4e046c31f8091045a5cb4b2c90452761046e0488e7326864d3ca45409181de1994330944f081e046c1528091219a0d940ae823881230a9408d80910cc21914a27866501de056c45c966306aa1bf20adc20502b6046c2e198650026513c6ad86610e3a49a40778727289a0ae406680cf13a21ba435c932a8573513c330871d0e4e51341528665081e1c5c38f928302ba0edc1b542a58236024433086450e3e513c93480ef0516433445c8323311d081604880ef24d26194332944f081e0ff40ad80130b86046c330864513ae33649418205051622e415284ab063e0ae438b871d02a23bea15cc28b1b0a356c37482b908d645c215cc9d71d8e12346a5861b1cbe5b82152c51f087e5b82102c665081e1984c3280130b86056c4eb928319b249a46c2944f1ab6191438b871d02ba0a9406d843f051216bcb82850b0c2e0812152c0910cca513c330840f30ca004c2e1815b13ae4a0c0ae984524d245c20adc0910cc21c7cc5596890bad046e04886610e2e1c74332840f289e619400985c312124a0c1528ab102362cd40ad81513089056e92b91690dfe0c947f396471dc2056c7628f4c8237619400985c3054a2ac40488665023611dc936411b8b866194009809101de49a4332944f081e0ff43b882a51562198448492830c8a0ae431497170a4e611428f946502b6046c8408fe723564514c7982de85731dc4243843f22e10a96c3280130b860e1c56340918b8661940098b1b289e02420a1c2c313d104767838f11052e38ca078d28f27ad0246c32801324d203bc2e180910d5a) (ReplayFast.packedGroup 6 0x2ebc39c801f016e2fec11c8bf906b247243238253119625f415598570d5a1ddc3ba838d070217a486a835a847308e45fb8267003e02dc5fd91c912820a043a082ab24de0e742bb972f038e0e02140c2390cce094c465801f016e2fec3758c010d664ccc1c682ab24ce226c19a831b1935099e5ff828b017908e63338253119602dc5fd86eb128219042e18bff04720dbc1338c0105021acc999838d156508e62e18bff157e199c5d798690471170e12988b71099094e1298bff06b22fe414580bd17ee2ebc3998889016e2fec375801f1282633ca4d86ad157e09c44269635115e1c2440b8349071a144e2898e2286b302dc5fd8bff051602f45fb8641003e25044be8325893a615c265836731964ec2145c0b717f65e9c00f42538f320a2c12994cb064a2fe405b8bfb0c8e007c8e4897d30ae1ab426786f1061663aa192c6eb180202dc5fd801f1282199c359851309960e345fb894d2281094e05b8bfb003e094c1088bf684a7007c05b8bfb05165dd40888b6b239221f419283f117860d645fc92db0482094a1acc5c3163d0c9600f89410cb6505c1208bf9163e1b44c64855b099e4ffa145cbd305162fdcae28bc3016e2fec32087991096255c1f183ed276204445fc8a150d350a2e5e9801f016e2fec43e828b17860c9432b865504820444bb589e0864b18cca1e8bf885171e64425887d10260fbc3188956816f0a2c36180b717ee0a2c00f89412e9a277c60040b785160d0449d893f0e4e0c9431f875128262afc5ff92e5292e0a741ac89cd21ce300435892bb20da4a148a88311061a07b445888b70726098c3cc8823253e02dc377435985164b9400f82a7065e525c192941317fe1d4431f8727128252ec29d81a5002630045f782570d624a1417198e4864b0a2c3618bf90516547498a428b957e2ebc1458bff298e22dc3cc832517ee2c045fc863f003e1c9c4a096a906b25bb481e8b9517862f4c9c897cb0d5a30047a287492d1a1c8a1acc32517ee0a2c5ff8baf16022fe431f801f0cbe0f8c2c596a9298e22c442c872712820d64b08874f2bba5a642e481db2b4242522e4c02908350d660888be52d9a42da145c01f064a2fdcb548abf175e1a2c37593d317f20a2c35782711f96571c36f4325975e02f45ff832517ca0d642e4869bab9a30022e4c725237e2f4c31a801f056e24ec49f86b12cce2ed45e18bef21e617245fc86a70fb50d665f2811106b228b45e98bc316d60dcca1e85cf21162afc5fc8c0106b65da21acc1110c6a460ca7e88770b6221cc8da8a3d157d0c9605e90d517fd0aeea2795a106b1007e1928baf13a22fe415d830f0c821c5c38e801f17fe1c9455f920b0a32096c34d4325864a27445fc82bb061e19045fb864f0e3e2d0c5fe801f17fe2afc7128c0117be0e8ca7d430f861e2afa361d41317fd0c3e15d86c3061e49a428c46c393a22fe415d801f17fe2b143618fb504e2504c5d7430f864a2ff45a1830f1f1e007c5ff941313a22fe45d78e7b0d350c9615d832524d2007c5ff86412fde2744a0986e1175e2fe455f823984e208e2192c01f17fe504c55f89d117f22ebc138851904b60c924e8c6c3003e4e345ff46c3803e0dcc5ff460fa83a395200fd6df003e2ff430782bb0d86638c6628865a976004a00fc01f0c1f183c5fb401f857652ec0098241003e2fe4397875b116e1fd45a182b1175e417455f46c3803e2fe43978b4318021b0c5fe86b314ed1b0eb6f87570c1e2fdc4eb82ba8c1f1b0c05e401f803e2fdc05e89d1003e2afc5a18bf70eae3004396934514a62fea00fc60f003e4ec2307cb750575007e00f82bb85865b7a00fd6df07c6300439682bb17a6101c208801f0eb222c442c85232d310aee600872d0eae12cc30789b90d5a0aec5e1880f003e331c5fe42bb89663cec30789b93196004c02c864107c61c9c600840b02225fd415d93bd15bd183e4328012857709045a18baf157e09648b5822d0c1e2f94b008bf904e20aec8ad4adf8c1e2f92558c3fd276129dec318abe8dbb561c1e281f50db929765b1825e94a72ffc17f8bf68b930f8c1f785c9259128f6b1b8bf89467563c32f49d78e4e190459593fb1c8127461ce95bb0e921e0cb8086d121e207ec6b386dc939b3fb4a2242bd86ce127215ccb2905720af24d3d5a117592606185838d11b525fe1a6881710ed1f6ea0b8879113a21dc83586b3246a1f6c91e940d0de125ee1ac944e92b70c8cab5926c926f09c47da891f9cf62f5247fc6b32b01238660586f09177367445cce1308b2382a442cb0318191f6657c8c7a8f774a940094797896607123c6c09d28a51bf620591fe869f141c1a746c58d9a45d430f91f68d4f623496b94168d235c2488382d88aab18fca27858b0aa918b6650842d1a4d16be01380172f9d166e1388c528b175a3c33041b59eae06d47b744dd865e306a24dc0cd019e1ba223cd3dd149d0b26880916b1cdd083e1cd83c4814700acb1e409d814617fc107809c847b1c9ca98423b845e11e204ec5ff251217fc11d809d047a126c1648e9729cd10c6a8c8b2517320924603423d814608ec04e82c3086217fc11e44318bfe4a6c11d84310a4a147488c837c892f2c8c7cb44318bfe137411d80a3013a0b0c8bc878c87bb1dbc156c71506f902762ff849f2f2e3e847238e4b0d521a9c6f781ab0e3a1b1486794490be6)))) (q (q (ReplayFast.packedGroup 6 0x8f2139c019004a00ac0ad41c9839209cc393865d2cb109ce015801904be07262e2836d039105160168019028a2b0a11ec23d2d050726199815d005a0064015802520561d4c9fc9683088605120adc727155a197417141498a8205240608385039209cc467815b020e03ec1b583ad00b244044b6853308350dae39382df04aa19741978abc82b70e141da925702b60e14060814903920dac13983ada7861d9c161948286d70ed492b872700b2197437f96591fce14cc87f4273a4ae60cc9ed8272839319941d9838527860dac1da9257075a07247f397f5201507261c283b327860dac0e486fe90e3190cb4f436b85124d0c71e41c990e2402c0ab80c1070a07241b598e30e9a4f0c4738a451d71239e1c288cf020e1be2438c71f0cbd0dae46780fb020e4f0c1d9934f23fe4cdc3a682df173a095c19783ad1dd621c41b58175158507261c293c324ae03048999297089505261c283b3076a512492b8f750dfd03061c28149018258240e440c1875a030431f95788183239c2e2815701821d349fb801b2cc61e0a473c8e7087615342e2975081eb027c07a86090b7a1202473c7272cb243d4018822d201519e647382c286a7103c1fe90f50e4e110c31f864b15a9052620783fd21ea0eb4b0340c18ea61c9c22186791db618fca50886f02920ff4207864b01de004484f90452c1a0d441a983550182032c9de85a70a5e43e48a546d99cbe4d4a2adc93f0e9647dc2ad86d91dc128b610983c4944307d475b4a19845a63ba11ac231045e08d250bc579046d285688c837e93230a3406d918a92f75c2473d82d88ac719543838562929f107c02982de8493093c1248b60927b0184b8f466fa0c239d4c3d434d910e4ed474d400784e20cb439e8633049e3ba443b8881102e21cc3fb8349069a19bcc09829903d20bd435a8311000d23b61a598072325206e1e082cf06f90f6e5d8812b146108167eb83c4826708141ed95150eae3bb447683870296573cbee881b02664e9240dc2050eae3bb41ed951511da52ec009838702960864ae797dd10364e92476c757040a222c77643db8eae081477683db11170e24a4f43db817a0814a7186350eae3bb463189890e5a4684c3342058e520f6c10280bd1696222c1298205129e0cb42db87310b621d8412083890eb622c4408833f024e4ae44768a4308161522476c2c3127a4e5c476488b840a02f42d882531a2a26441c3838916e629ac476893c8ae728641c398d28a934f942b987210a925a240ac8cb1111608bca0f494f92f6417a476c5490a8e05643b042058b620814972839711da0b0c2f382d10f8123b695c8d40840b0db49728397040a23b45364205929e07141b692e5065e0b3c102494f8b62253c1cb832f19325f424c3c74d2aa60eb4aa590e703f6261c3c149e193c208dc1c5956316fd27865c9838b046d275ebe98b4693a345d406e878305f61bea4bdc97b2b8a31224e6c38704a525ee05e8c4129ba0d6451749578c821a9459e93bf1c8925369ba8bfa92833b6407980e51c5d24fe06480cf0dae156a49dc9d70585233e92b83b50766037244fce81113e579a465c87330251d86c1780128e872374161473f8e861d84570845c85bb14dc85b863910be1cfa15dd3b105ba0aea45ed5fd01790af6ba182bc8f1b1e34a88489583be233a0a4c019029121f639998629097023484a48239a02513a409c0e726151fa63238a208fb70ac45ed4777820a59aa325c64b16b11b4e369984c8eeb1d3c3f447098072609a180c30906011ba638b984a87b315341ec46e188a657fa361c3512a0d1a9e14a945c8d370ac47a9468785623a7a33cd3032c11172631f87272d52162cc498ad5065e00a217bd49b19110aee15d93b112f6100c17b45c386460aac2e183351935170e8f48e3b24cd161e73b81ae84cf56d462441f9a6f2034c93682670b0e07e42e185252b422eb42e481a683f3161c191978122fe172446d81f8834f13fc0d345c381a649b427f9379117a38ec9394267a4da4ec484180d31b7a1b2c9bc93c309fe258c133832306e6170c58d867901ba51246eb80fb2512203c54288950ada4ab233cd37924da034c2e1839b24e5099e9bc825304ce4f0c069926d0d5a1b2c2e19273071a41b41cd875726f2375c40794868b8708548d642678646099c1ac89630b0e170c08885c924e6236c0c3970b03f23f1c8bf94ae8b93034c93684ff12c60c8c9bc830923620ee48c786e923fe4f7c841966103f24e9423b8a1683f349b419180d32a3e095c27f96a926f2598433c93a5060600b406e8911042a4a249398609119a07e495b45c3a6f2170a2c3c32326f2161c34396610b8738ecc5443598712094a140c63926e5094e0fb8bff003e02dc5fe894104a60a0405e8bf727864ec460080d324da1ab4364906d071a4f7c93983591179094e00f80b717fa0c8c129917f06b3007c05b8bfd06465e04069926d0d5a13fc1ac927311b6348410a91a286b307dc5ff8941071a463c8368c0084a72fe400f80b717fa0c8c129966112b662a41c681f717fe007c1ce82ab18022fec35c906c84a7007c05b8bfd242a07dcaee8bf9157e25041408baf04ce09c41298e3b24e6061c7e34281803e02dc54f8bfc83ef02dc5fe81f7003d099e73990612da9094e49298af1f6908e6bb98e6a816f02dc5fd823917f20d64c3c8c010516) (q (ReplayFast.packedGroup 6 0x25744d882a92c6a241a1cfd8cf136d0b360fb80bd04c6021c042929f0d2e572493f870713621ab476489cb12961c9c4348083010e177c4d1838927f623e211fc1f7017a22c41318087010a0e7c94f95c924fe26c4356823f1d92272a11fc2cd076a243ca5d823e876b0e2c1c394bb11ad0b360fb80130482098c93f86ad010a57244d88087253e0b347648920859b098c93f8841100a021c0408085059a1bb41c384bf125d0e7e1cf954112310e7e489838703ee02f44588943124e23ec3208869100a07dc041808710fa0e7c35682410d46004c3dd849f075b24d49278938870b22c4131838524be21a40418087075a0ac4bd7899f249e5dac4c243ad91620e14131925f056225121c2c8b1075a0e1415889b6870b098c43481f700fe020c0438085262a0e1493f89b10d5a3a3c4a5838712420cbc9728397054e4bd45ca898b0712493c47c943913450eb613182b1138a0e1493f8e9513950e7e04080851cd10e160fb8087010a523a1b5d375252a497a199c0870102567a154c6b30d5e274a147c4c9258109b6927898284bf4a84155833707020ec43ec4201840249f211fc38911a508f6c7882ab04d907de0fb89bf133201fc74e89c32826256411e90d5131d08f639c958d0b62020c043853d0c1a4304435885b10c6173c2e6858512d6044421690b9261a26c41f193b1135107de4df872503ee4fec4744235834a180403f8083010e0204042876f29e21c546e28dc91b3e140c50a891101f203ec37d42338c4a60c480e41fda6f2033a0f9d833135d07361b689da819f023404780cd019e5f1a09ec13d04bd07262d396910b51058e00b816283271d2cace839d0c32188c31095bb2a2e4644770821d27f905de8ce8683070103d68b782de80b7412c77984b720a1013e2de91ed21b6016c76b96a12bda013c0bb819326fa08cc21d887106960b7c0e680f5167d064e0e48193088610fc21d85432e7647b486d94ef0b7a016cb5095ed009e05dc01691132b1a0c840f981fd038a0b3c6438edd11be0e2449841fda1b600b46ad81fd04675eb40f341fd92124e744af41f38b7a072402d96a102fa12220e4c193088610fc02791ed267e48ac06941938b7a016cb50819302ca12120c9c54323da016c2de96a12bda013c0bb85ab0e36535cbe84177a8c616b4af8848102ca3a2a027c54300b657b4b50973b21b647b409e86fd04be013a09ec02f0279058e0139743039104f6327813c80b71ca43b790db23da016c1fd840b0a865cec2fe9899028b097c119813d8552057202dc5bd2b1a436c8f6813d038a016c1fd840b07c6150cb9d802d0e5256ec834919d212a4ac4a4e829d054e5f449bb8d7f00625d046ad8cad2bbe354c36f8d7b14f63f2c2cd8b2c827b016c1fd840b0a865cec8dd919c826b0c8c690405b873a016a08cc70b0061016e1fd805b023204f4205937f026a15b42de961707f6102c2a1973b21b647b4016902b212a0a9cbd69321028a5d3c0b1816507320f1c0bb8321245244c49e84177a3220f1a0a2d405315e08fa09ec5432e76436c8f6981919f60de41ba82a72cee00c208cc5bd00b6585c1fd85432e761ca408c874f23325c5484e8151182e427c3154125ad1208d401841198816046476a85432e76436c12f8e77046904662de812500b6585c1fd840b0a8647b4394856d026a046438d9365027a05dc03d81650b4e3f440a282fb078d051606e92292fa104f620585430b7a016c09a93650e52046438d812523da121c09e85a7032629147ed80d32a5504f620585432e76097c2de83fb0e521664c1197d0824b016c09285bd0816150cb9d90db23da3b540a28e8b02e2209409e41459f3e490c09ec3b71e59049620585430b7a016cb9d90db02fa059c2439363104a169c7e68f2c80b70fec2de91ed29e611bc09e814508de10fc20591ed0a865ceca7983fb0e524d8c092802b0462165c117805a824b150cb9d90db0b7a47b460b902b006218ac0a897a52dde063409280f7077a10920a2c46f088647b401681c5028a009c0668845051e16fc1db90cd121105168f690db07f6150cb9d9095028a40ac0188151024a0de467d4145a3da150cb9d90db054e33ea09ec1f3040207f494096ef2fa20632029c0e91b3100b6016823d065e014c09e9477088a1d4c2a18729213a4d9473b92f903cd04f694994770a0e1ca49f5844a80a751dc0ab802d047a0cbc0a287530a861ca48cc843b242d00b60a2802d0a86055c02991990e521d4c197823d06660db440a402d805a170486d8157065e1d4c2a18729255204f4c0c8cfb07b24d1c8154053805a4a4ca3b85070b82055c11e832f0a86472cb88972b079e40ac018967b0d56014c026900b05be3fcc0c6402d8b82055c2a191ed2fe24764209802c866719443914273a06e414c2318eac805b606419787530a8615ac2d59811079e59ec2a18729005a241211ec32f223a08f40ab85c1234d08f611e832f223a19142a18753255616f406097d702ce588c0658b56847b0cbc88e86450a8608f20e4c25f30310516197814482bb1a94c5e86a8828b057488e86410c9e1d4c2a1872902ae61ac2e087e9028a103412f98191dc9057688e864d0c9e5a2481541458b8a153c0ae9377028a0e7c015828906da29420a2c3332c0d00b60168025005640ac0e490b5196609cc1b5818102890dae2a783330056) (ReplayFast.packedGroup 6 0x61c85041038e822a6a036c7492b7601b4081839f0a261c5c3a095bb020607041cf835f075a17f41ec87190c3a1e1c28285fb022a174438790d7035a4e8c43f41158e9a1c641ec861d0f0e14142fd92f10e1e036c06184f11d960eb42fe806d02060e7c1af87490e82070404c90d70e2e0fec08a8dbf00b6330a08ac18d23a6045402b98f5090227f21fdc183077a0fec464848119210fee84c82df00b24ac479683fd13ea0d346378ad687b31c3c08190d700da0e7c3a495bb07b20f145c7821d042a28721d6c1c10e1e040c86b806d0e8202643a495bb0e324a241d683d9078a05e40c1818726624ae41f0d8a313f90f6618d83210dc6037430f8786875b18746e78786873f1c3c9fd435f86be1d043878e3f1dd90d7e3a0870f0ede17f418bc3890351070693b85fd0c02070444596cc838349dc081806d0132070438790d7038a095c12a86010bfa1d24add87170e361c641bf926706fa06b40a981ab0bd217948e982a3059e45b43c383c50dc6468c0c1818709e20f84822805b0dc2317479341c180da040c38790d7038a49dc2fe80990e921c6c1a5980706fe499c1be92b10356179415182cf00961e1c1e286e308a2468c0c381c11a75040e03681030e3654dc3ee410382060c5c09983170e921c6cadf896906fa5f8451143178e1e435c0e2831704b505860b08786862f1c3c3b7872b0e360dfc2f4929d0d5a62d4c5641618bc64a72081c74112d227a2036c0992b76040c1e2832702c21e1c8ba8af3020649cc387876f0c021d0403689e882c3187430f8f7480db1c3c86b810324e6071403697bb04b501b608183c50e921c3c04c8719289a0c2c939872b038a090412d896d25121b049fd96fb30fa04cc9b08759116e1fd40b0818d00da0a6c8148fc71e4e3d1c8ac8fdc82c31d3438c92f102c1040ea1a821d042a56ec8ba87870e1e240a04cd5bb0e1e1c641e183c102060b3418b835f063e1dbc2ff86c1073e1e1c2fd86cd01310d7e18b83c30782040c38d835f25a20ca218bc2cd0e921d3448f83c30e1e0c5c3b78fe90bfe1d043a4969d2ee205bc0b5901b11da4334c33439f8c3a409a18bc2cd0e3654dc3a68741062e1d3405e96b0862f16845db42cd8e921d3448f8fb507820c2c3a0872b059a182c3c386ad04ce0c5c492839f01aa311a1cfc39f01aa35621cfd39d01aa2c621b5cd4d162a09c46204317859a0f04305878705fa0f0c08195bb06521b34ad142cd87861d243a6891f059a0c5c1b58fb504e25d621b5c25307861d243a6891f059a574218bc01f0e9255ba166c74d062e02f43a4835f059a35321afc7170e36206c3304325a636004a18bc7410e92356c166c2cd203a13c484642cda03a1decc6a42a99e8a0c5c06e426da5b609c44bf425da4de587462f41d389fa625a0e8c39b033a083c0e881d324f64cd41c04235ab762762108c1af003205da0fbc39d0aee0aaca7696f5013e0e040fd8af881670aac63e4087901e28a2042c2bd29c1020e38f930f146502061278b1880ff07dc03f875b03ee1cbc4d8872d0e621ccc38180810106021c04280b312aa254c4b09701073a182c91285e10d5a1b44436895c816707dc03f875f154607dc1588132810307dc05980810e661cc4396895330de2582059c1f700fe1d7c10880b3109a065419789b106be04ca108c1f705fe07dc03f9151046a08444a542358a8204cc3af42119216274c127836a810301fc04040b383ee01fc8a8808113961cc42a0899281031d6c0fb407f9162098c10880b305520974131807f24be07dc05e97af05fe251203fc07f0106021c0408085128602741c488ef0c0206943b78d9f29e208d438a8dc91b8a140c2a895371eee446416996c484bb22c443481f70106021c166832504ba02f4136899c84bb021c04082b125ca525c1cb825d26c239dc1a583c50f1a07bc6d58d49035d0c96458886904c607dc19283ad073e02f21d6c083010a26744e2921512e241bc383936e873f0b34120826310f2497c4a68387292e246473b96c72ed6524a192d76b056207dc05e8324859b098c43481f70106021c166925f05fe267c0e2924f242a2612166c1f70106021c4ce924f130648540e242a983ee271c17f9726816722c41318841055202cc166423f8736375a059c8b103f221a40fb875706660e7c059809d242a3cfc11f40b38c8207dc3ab83330e4e1dbc0418081010a02cc79d8429075a05742f48eba875b3cec0fb8757066602cc00982b30d3e25b497d93b11a220eb41bc8112875b020c0408ebf29b63b0a1cfc1f7070a0e7c1d6823b00250eb6393876f070a0e7c04380811dde135426b9337063e489a1cfc087010a3f621c2c4290f190cce3a1893a859b251c48e8087010202141c488f52976526c4ba89cf09821a5c1f18639276226c2154c9bb072e525c0ca872703ee371c1548013013a3502154c39725ca4d84a86423f8106021c1d64211916207dc1c280bd047e0b341548333042226da199c07f138a071e1ce857705562bac1c081c707b90aa60fb80bd055226a2192c8ef0712250a154c23f11620b34375884100fe0e7c1548bfb29360f64265849d2ef624bc0ac8333156224aa154c39f055208fc45882cd064a526c4db43258dd601fc1ec88f300fe0c921ecc6df076b0aac2658956873f08fc45882cd073d0aa645882cd116e222431886410c7e))) (q (ReplayFast.packedGroup 6 0x3dbc79b8ee31c0200040d881b5297a1edc2e9901509ca12dc00287e128b5001642187af091e0014c4f400183ba1f5cc36800100821f8c80487cf309215e40a3405f801e01e404a80fd1ede03fc08090011e32017c30880971e6e063c0ee824c812f3b8c78c910f0f661f9480b817320365c340f0901d243e3be4804846106ad0256808800f0202405c27380fd1ede03fc06f900100f2025480d845b012e059479b857f03ba3a9c10640979ede3b8c78c805f0c22443c3d987e501690256007807901fa3dbc07f900102e63cdc0ee824d00bf3f8c7718049856e0b1c9ca916b1f2d003e8008ee300fa5c9402490091e32003c80e805f202205a43f18095203605cc0c298df1ede18440718206812b0f242ae84570b75017e007901d00fa012401980192e4a46548008097012a06c402f4095a0123c6480d855d1dc6380404a816b1e6e45dc3e688432222401c7ab81ef035e1edc2e9901509720f2c277848e812b402478c901b0aba3b8c7b7861103c202543eb8ebd09661e5c15b90150b5a1dac5978a66812f003c80e807d00923c64b929009003a40047718173030a3cdcc6f8f6f0c22025c224909b20f6045480a901703363d5a04bc0e30af2398202fc07f001e407403e80491e325c9480491951f2e00cc00e801720023b8c119844b089201942bc8fb500c2088402f901b02e6061479b98df1ede0434b7491d10f9a1ebc888900f07d204c202fcf971dc6199c7da8d031fc640742d8805f1ede063c0f081550fae40ecb4a405f842e05ac17e9090801f01f40248f192e4a40248ca8f97003a006400b801b2002025c122805f001e40448ee859f0b1a59ec9a881e71e6e063c80d86672c12019408682171f6a471417095dd205e08843e2824f2895003e8ca90012e4a01f400b8019003a012404b805f1e3240247cb800f202e02ec80d81852c72270205dc5b10aba115c33e8ad7177a093c3328c88812f3c648048ee3036218440dc818502d607d47ab901b1e6e06bc05d85d3165e405425c80972022115c2bf9186812f07d40c2876b02d6141cb3d80dd00ca369c1cc97712bb5017e03f807d00923c64b929009232a3e5c019801d002e006c1228097202211242cf858d2cf6079c79b901b2c12019402f810d0aba471452f8fb5147e1f1411083e70f11025e03e80491e325c9480480330032005c00d90011dc60f24007901704ee3dbc07180971eae07ec0d780bb0ba6405427684b91752123a04bc07f20023b8c03e801b002e5c9480480491e32003c80b82771ede038c1e491951f2e00cc0878279203605cc4e08f37096638e404b83410f5a458c99e8fff25fe3ed213cc5b10aba115c3b58f550f2e293213bc1850eee406c1ff9732848b141c27e9011001e405a119c07d00923c64b929009200206c41198f57039e043c0c2816b203619f479b91c50f8a1f2c7e785790ed6573a119c1b101b601f40248f192e4a402400b90011dc60454808800f202e074c27c901d202a12e40b487b1201e08647b74169906e1f3c8b3901b02e63bdc79b400f80fe5c9480483c900c601f40248f19232a3e5c01990011dc612ec75184550f622b5c007882d20360fdc0b98f37048a04343c7411580fe138c8048ee30a02142428384fb202a407c80e90171f1a0f2c0738ea30f5a207c41484911c920de47ff81ed22e624f41a097091f6900963a793f280071d9438b871b0e8a504cac6938d283a258c001816f02d24bc40b983c71ede0f0c78c8f571d1239ec190831b305644d401290cd1542389a001d5c525ba1d9438b871b0e321d14ac6938d283a258c15b8f3700060f1c7b7832106360774126818b022a5a2455082330c1e2dac8328ca50a524ab4741424da00205fc771932511b23c6208ac003078e0c6c190938d282639ecae287650e2e1c6c3a2941d12c604540b18aa0822b507436f860f31aa32946c08c24800701fc79b805f2b8a504cac6938d12c608540bd81851e323a24086891f1f6a045400183bb1ffe56ec178922103d246443e784e3227203b480b8d810e8e635208ad58d030a3cdc0bd8f19021a3a2410a95c50eca1d149c6941d12c608cc5b590390a5204540769016822b01fc79b9413271a247c08a8fb5077646447ff977109c60bc40f48792822b3a249c69413123e3ed415b86a71fc5000eb2d82b71f6a000cac69413078e05ec5668f191fc63a2413b8b050ec5000e001965b158e0e248c689f080df596c7da8fe305ca0452001c72f2cb60adc7da8fe31d121d6c07582e506261e2c458880b10221e943f6876300de000c13c94d104a504567f18e8901d60c4c3f8807682071d2c03681ae81871d243a08d5b0dd609c4061874b00da026438d837f24ce0df4126877b2c3a045408194bd077a0b4451388851ed63b440dd8f0c849b1c6c1be82a30e9a1d2c1bf92f124ce030c03687490f0e1b8c06c84e309e252f43b88fc91e5e3ef478581eb0c25040e061874d0e821d2c03687492b76356c1388103056e1c6c3c39597022a0c841af8f5105a20dfcb0e92f12f82074c8c884f11f6e3cbc7c28ec71f9663747e28ecf03d2093435b98b086bf60b41be41158e9601b43a080990f0e565c06187491ab61c5c1e28183030e087410a908f2c063434278866b1f963ef424386af0c59030e3a6874b013201b43a4870f0e3239ec06196ff13220f1406d878702da) (q (ReplayFast.packedGroup 6 0x1d4431f832f0e4e002c1e98722841b1c84195939b0ae9002e1b6800a832b065409941cd865e47e4958802f03b500b6106875b0e6200b43af8133039a1cbcbb08be8841b07343af802d02665d841c381cd0ebe00b4099875b0e5e1cc44f78b76839b1d7c8a8802d13121d6c8a88731005a1d7c0998bed070e2df40e6838914ea5e3444c41cd805a454429f875e805b083401691512a6a1d7c2d881cc842f095c96f801284230d4c9d8420d86da1d7c2d8875b0e5e45443ab81cd2ca219fc6ae4207a4da461406941f78e965674878839d30de0b0ca8b8623035e549c10841b9b00a57520c8c24f174d01fe03f8c9e82b301fc384412380fe576208fc07f0f71045e03f9126821701fc42740f180fe1ef2076c07f111902fe03f87c2813701fc05f409380fe44e2041c07f0f1d010603f8806802301046ff400b8c7e1984049863f01065aac808809b2942114c333800b1d12004427f93b12b264054b8d883d0f5603b404496e31dc503b6041901108a6199c04d801109fe024ca5093b12b264054b8d88392146103c1fe863f0c961c9c822810b251d004631f80832d56002c04990110c96026c24380110905024e041811724d1020e03f809b0c7e1c9c3a88667068210f4221867b1f6a500403080832e8649a437e97df0b16208c0ac928f22d6405c74485551e763f4c07685eb0be20bac729901d117e3d5a041d4a129e64054078901708a6194c041846d08ea402474483cb096a03b4a0d40838126026ca5094f3202a03c480b87510c7e1c9c33d94010ed2020c9d18089098625da041d3b10cce11bc7448453013619ec7da834101e2405c076827d1f2e102c80d87690886110431f80832972619c930965b1fa610d47298ee3224239b2041d01b0ed2020cb2d986681071d449aa8b5d010619c437240f18c7e5f7a04dc0930c7e1d443408e292eaa0a1407897df013503c621e863f0d0252843939743253a162c078814d0b59026e21e94a129e64ec4236846f0c7e1a0439387690912103c60480f1208a047c0c84093812621bc0fb4093837218fc192864b2d56404404d901b022e197c008c00b1d1211dc80b8011202a141452d401189ce004422986672e360f3441a883910861ebc851832f081618fc393875125ea042c82283d50112174c771848f00d2024c409410b8682042c08f81231e6e44947ab41178c7e5aac0058e89050a192ca5084530e4e1d44ba191ff1796162c558930f01e241140ed8123022e12a40ae8f571e323cec8b682b720063b8a04dc63f2d560044192800b050a404432594a108a61c9c3a883410b6204cc24284872e860ff4207930f01e241140ed810b023e048c8a38f371eae026c80a41b9802207dc35694a10ea2110421e867b03723ed480b820702665d0c7d786fd261e0d8c1c6906d1311081e22986530682406c236847523fe402474484ab007603b480a8851079612d43af83f7116e20bc4188799221a1eacb3886f083ef18fc19294a10ea21a047149755001606e40fb901b08da197a0fbc7270b6204cc2449743253a103c98781db0b5906e6238846b203647fc09941b5a012516480841a79ce625ea0cdcb950ade15c20c7c50b298505fe18282f9077d05a68a785d8828f17148c887bf28e104febfa837c821f4d241f78a3a81831d944b187170cc2197c2c59101013a106a04ad71722e102469c38aa4809334d40248091012a571c6a340959a6a0124048809506ba5854a0589a11a7a4f0c6ad80c10dfe1be429386ad22ea2fd4589947f10ee21ccc46810f18790456b6893fc81830c2c0608d5b17ea2c4c127947f11021fdc14c8ce1021f0eac87340c193423dd204ac0c1012a02b6b0a98ab073a1c9c46e876f0e8656ec05685d70c1219d420e40c1ab8e3212048cd31012225945e093c319021cbc060832315ae21344578817153e304c196827106920e3446d8a40818358ac5e040919a6202443ab80c1012a0cca060cd310122286c04ad61531564de4069926d231e069c9d24091812a024405e874d07460ecc3638a1b064648bc26e40918122025663180bd17e20e1c4688b808123043c5f8405f987634dc9ce8b0a809334d402f804904a631fc375839d2b76025c048871b24b202d476584f1012a5d9c9fe81870306121a04ac74d017a1d2418582cf0486025469b8c3b160234e205ac71b24b2508c3a4839d0dc61e1cb0e960281230244375839d2b76025ca8b9399016a49bc1ce87830a16545c9fe96d11d9a3f7c16f81150182584208ac1150263161ca4b4115817a043e1c48a78816b0e74add951724de1e0c28586ad06160c848c88ee107562b2406a4091873a56ec37580b524de1e0c29d850b2a4602447a286dd25d207ecb6581c4812349bc1ce87830a1656ec04b8090816b0e74add80b5017a1bac04b86790e361c5c3a5874924b242bc5c68133053a508c0d092e90192043c69c90eb1a6d043e70897a0809334d40248d328177172c09f40b58e9a0cbc29d4097873a07dc7608512812b2c3c5678b0c80bf34d412980491a6a017c1ce8b870dd6286ca5d82c311b6071432095af00f3162c164405f9a6a2e1ca9d8a57017a4c1c1c38b8314365d841614049a816259474e4041801236d2007cff9052a3f1a002c1e1037600f48d74001a0023b8c00780c50192037c08080ff01fa405c7f1809500f2017c0bf81650092) (ReplayFast.packedGroup 6 0x9e63a583bd013109b61ce826d015e4dfc1e2919104ee1c3c83b81c526c23d4213bd5990f0909b605780c104da4dfc1e2880923221b5c56587830dd21e1a136c219015d08e68ba926284070b540e2418f9cee0712081cc63015f080c0c9839d2b76030405793c30e92317c3c18987022a1ab405e8c330616035413340af873a2bac05780c1031e071411c810304da1c6c92c8277215d040e1ce832324c649cc08a86cd020508e61ce8ecb04720c8c2938115046908e61ce8ecb15d608e20c7c39d15d602bc060818f0a42146c11cc0b504d9063e1ce8aeb0266063a081d08d18be39dc08195ac831f48541ce8aeb01821dc40578453009249b4136871b0e561d3492c90af017a02d43ac829d20c2527427888b110b2098c0c7915d21b20f8c1ed987f08fe0624bb8418f99f233d4ae48cf6815f03043ab835d031e080c11c839d15d609b438d874b215e09e490a80b50ba2036476584f1035e32cc05742798182063c1018239073a2bac136871b215e49640e28277a6c204542c3426daa2e5cd2133cbc7151509367f2894e847f0bf45df42398162080a103c39d22ae4ff408a91a28407287c05e88928383000422e418f873a063c3a48a1f017a0304449868f032609720c7c749143e02f44499665018242ac3ab81931d9a44ec8ee801d069601f40e29215031d03be8c78782818303041ce95bb13be02f407784370a46224a077d86f01820e74add89df017a0704937861f0c3a1e0c077919111b60f14575821d030e288409982a9060e0dac7e340ef83824d32060d86f018219042c580ef03f24784253827c83f319042c5827881df030439390d70579030639380c101de4a2486b801303f20e741be81a9070107e6167808d073a0a8c08a83c503825cd410e8adc81831c9c1ce876f21e21794a7687872962589204ad5c506e607e42e38141001e1d949c68ea10e321c5c3a2909709fa197c06085fd012907e6ac6820302de504c86a92f125ba0504ae283730eca1c5c330896d0cbe162c0fc841b299660141038435001e030475982372039080e96e81412b8a0dcc3b287170cc225b432f858b03f2106ca65980526d6003c060941321aa080cbb982070666563418f818b07760854a24873f1e6a3052103c141001e1be4a0990d504061bfc27f8c3f2a86050437c86ff09fe003ca0990d50406081c8f0864123fe41f424f958d0b9a173c9d64207a32e1a7c79d4203857646d20fcc01d22025accad0965e812b02543e441cf87120d6a0dcc1d303f63dc20d5c6f90f0638b43c041a986ee0dec5a2418f8ba262e20a6c02d2fb105260d483891dd9050654f81f8826b28945dc40efa6f21c9c864876f01de0c0411f872721ae256c4b1836d01de0ee406990c91fd20dcc0a0944f2bbe04d4800871d0a96154c331982b0371050605880ef06f2034c39390d71fd24de412b8255029a04d431f86c9275a0dd42e497eb0bf504d605880ef06f21c9c86b8323026a17ec52c869f2cf904d615e8a4481df1c9c86b90c9026a03bc0a083031952498a0a0c0ef0e4e435c939937924da22cc10340ef81de1c9c86b90c9026a49cc9bc98ab022649b40698303245a2884bd540ef8e4e435c864813524e602c49bc80ef274a044c93680d30aa60c0c916818f0bf503be39390d7064662a4b3040b1a6f20e7414840ad8c825dec15591e127464eb2038c14104a5002e126863f065e47e4393800b042e0b8a003c32d0e7a09c4003824f28fe44fc13688770b02232a007d5c7074609dcb0a98ab073a56ec007847722d2037446e80ad035643c2007c277315658541ce83a3081e0e944eb80b111ba445c1a991c10292080c1f180ef187e0d5c122800f30ce01c4009823b06f901c66ad8b0715a22bf459682dd158d003e1ce800f0266099c11c8fc11d9e3ed47de8e910afe3cbc978816702da3ac40e781a8801f56ec8208eab1f8e40a48258ef3001e0bc401a80e11eea01c40ec8ef084ef09141d295cf0ba2080c56b80ef187e0d5c46e82852d35080eae38353074a114c57083a301de0d5c12288dd0e4e0b0c22985d1110e573c101922b075a41047e3827720b10eb6229969b0ede440402c84d108350eae0078eaa874b23740fb43a38cca237411d8c3f24b10d8e0ef82e7112a1f9404d40ef81de197c38b836281df30fc46e80ef0e2e0a14330439f82663de4793805b23c63bca077d0830dfe1bdc07f839d2b7603bc61f86c504b903be3a580ef06c65f8cb2e43638e4e199432f871d13910d5e3178353299d05261a9824502920d5c39383b30e9a3d7c8738e8f06da2adcb27879c86af0d4c013936b299e198438f867086a75f549e143498c2212dc28b4333a3665f8c33243258cc246cc5f58ef4848b091438b866111ba1c6c142c23b24b1091646e81f71fd20e7412285670806105c39387830f0a1b3431381ff2ae61984322942b1df909f61ce919c848b1c9c71f88dd048a4cdc13e86cd03ee496438d841c84fb23741229337073a51f213cd16b24d109de33489ea848b035c06d83a50d9e580a0edd85f00250656393863f0ea20cbc39181db032a47e4119c24d172906563a8819483b71d44005819586da1f6a005c7510c7e085c8fc8727065e09340ed81950016094c1228232849b095446042458eae1744a5d8987048a0e2453542458c4a52ec122836d203109161c48a168467))))) (q (q (q (ReplayFast.packedGroup 6 0x58e96580c282c3305409d81610d72030c0848ad7012a3224191802282c3030c0248ad7012a32249658c1919065dac63885391e722fea0a4c667126d04ee0878c92809304ec0878bcd018656342d88149191218cc392816102c6293c9fd976b009231dc573853922ba215ca098a05183d058e09d810f27b905865e680c3299652120a4c109021e199c0618095019e526c1da413b8212030c8e4810f0276033c3338149071a0aac289889b2dea0e040e1823e829304ec6479235118e21e43598109021e199c0b0814502910586a4d8ab9103a32220a4cc8925b65fcc4504145819e0ed209dc109021e030c04a91c903fa07c2084cad7028a3224084813b177a2ce4061958d0b621c945e2838b14264fec83b8bc1296a2eea0a2c13b02122ce40878bcd018656342d88725012a323c3598ad72bce517c44e93fb297621640db413ba5ba030a087d5c7018503f610c9402818f031c34586eb0ee2199c36f86b10186227cbb481ed0c1e19bc7e5827104d609bc0c8839306d2220a063c7350d62088c43a9332818703f406380c305ee030c17f8c9081fb03f4084c38716b503f60618c9105fe3224320830e818f3244063805b08f1031e5c58c910e5a030ca2f892d05560bfc64481410c82633c24e8c8f0996085c356836720da03541c6830b02ee0314af040c381fa031c5248c9101fa031ca2f80c3017a4b9414e802d1162098cc2d8a9f191d03f664880c3017a00b445888790ca60d74c148ca323fa4dd2063cc91018602f401688b104c621e40638635276e4dd41f1824101fa040ea0482c281fb03f464880c3017a00b445880c710f24edcbb5810e81fb030c64880c70c6a1cb48d08ad6818f324406180bd005a5ebc1978c8306862a8c63c40c3991a030c1ac8a428187324402d8c931922292c6448141191e52ec009825704aa090456b81b10e4e454495d86b10cda22c445b830b062241b4942881110d2098c3cc937d071a182cafc912d1b8213a471a90db18da094c4b38c61191631fc77390752bf60cac7be833e8183001c3ea40a5866a254204fc089013e029412f81a1033a1f6204bc5b90221001e02d800680db02649fe400f813256aa003c2530e821d246ad874d0e961c6c03680071a3a312458d83871722003c6618085018235844b486af0c725904699400f8e8252eca56400780da1d040038d070e8205045b2400780da1d043a48d5b000e1d343a5872b0e36003c58c8c571a520cb429b80971b0618e443d88a70e1a224440c885f21a615841c6924506fa25a4a5d829d1a8e4dbc66a40978e82275404b8ba0801f003c03640c1873a030a036c7411aa6031c036874115fa1d2c583832d000e03043a087491ab618cc395877c80db1d043a48d5b0e9601b2063c7410e92356c31980070e9a1d2c3878c2b186a53f461190770b41030657687410e1e0e2483b89f0800f1d343a4874b0e82573c7768453018263b402d8d5b1892031c6a9800730cd031e3a0874b1dda016ca9e824328de0b3cb09874b0e820522060c05b018101b679c8ce7073a01b2060c7410182354c007c141001d030608887410e96347429b874d18921d246ad8eed1e722c6a050c9dd19850266ae3805b073a5b44add821d013228ac15480a10faa49bc3c18277030e060c0bc8f5b22ea14bc95c838124b20f840d4928881430e7404c8a2b00d902661ce95bb13be087410c96d12b8e028402d80c10e361d2c3a49259215e356ca1181af01ba00ac2788ecb056a08e404c81870306221c2438ca1191e2b5c6348f5d183903061ce95bb24de1e0ca8b8a2081432dd405080c1018e0e7402d83c101fa09e40b18ede81fb096c24b40c7877202840638783244a1e1c0368183030e423ca7c834d06b9031e1dc8215043a56ec57c40c181421d046359413073a56ec632878326263b7c57c809701fa086c12d8d04816b356c4fa852909d5028610e80a12da256ca050c72701420e740b040a191ba4a744dc94231a1a476a03cc6d715966174335405b814201e40a082b701820e74add8097018e04cc081871b0e2e02d41669259215e3b2c27897c10cc20b3c16993fd0306061c779805b28863aaa081c0c7014201e40a0839d018249bc7668c5f04ba44ec1e281fb0e3e0e0410b884b305a26d2063c39d2b7601e43a5975b04ee464446d8192815f2fecadf98c1166d01e60508079297602bc39380c1073a49bc3c1869d187e42ba012c63f004a473432f4079815e028400980c7058619041ce8277018201e2063c0a1002602bc1ce878324de56ec39380c10d3a42bc87890b3066e1dbc30491f323fd02be05080af11ba1d2c38d90af2f823cea057c0af001e0282057c74b02661d24395871701421d6445b88890d4256fc0578013263652eca2f85731956288a057c0c10e364964a119260814302bc0508213018e181c0e840c7815e028410983a7020602f4bad8c33145a0c2c06c80c501ae030421b9273040657cc0e2982d0696179ca8a98070eba22c445b88690f32042409d87492cca1e0c30586ad018d04ee05a939882130d2c58f81452db6012cc3f40c78de21332050c26d015e0b0c05780c104fa181c3b79079217a1c3cbc4813b050a031c10d80a1107e109c0c08167073a317c93783dd02124ff412385ab0d3e1b447bf83f923726032142c55b15f20fac601427d886e09b6057821904d9) (ReplayFast.packedGroup 6 0x342073c44717961a14a7b96a52a2629ca068c7271c02008c39480971c3a17b45a540c7804e1c4cb0c832101860714bc49191004e1b4c05f80bd00c21c9c38985c501a251c4b84860b1e664a1454486b104cd030e03080bf004e1c4438a982d220a53d435695d320d90186bc480bf004e0c2c393871101860c6c19080e7018e02f46ba8c4f0e6601848828c3729e90186bc480c3004e0c6c19080e7018e02f439380f92322301c1c48a8d0e220714799970929ea01842828f0281f31c9c6038389151a1db410981d081cf1c3c56940c7818e3802068c0270e221c3c3899619028d031e39280bf0e4e35dc6088b35049e030c1908715076e0d7c6f040c38e4e1c9412d80c3164637541db8ba5004e489436881f681871c9c02d80bd2c7d02fe191872700ff096c28c8de080c31c4438787f31851009e70083bd1ba60edc70181df0e4a01fc6ad80270e22022415b831b01860364bad8081210a3e0cc418e21269e570c07c8ded1b5e37840308669007e038c70983d7017e1ad435d8d86817f0bd406c8579107602fc25988270952174c30d86151c3d030e03f80891c020edc01397890e1e1c548c8827724ce0202044c7270e4a35ca040c7250dbe35ec710407f80fe27fc05e407f80fe1c9c6a6407f81021c4402d802701123fc47c197890e4e030c4de8e21018e4d3c6f682f30cd2384c96283d701a2041c89896e708e241fc03581d91c3a36746e9807f0d6a1aec6ba40d180b626f471086691c260bcc39380d101ce09c439381030d662c82081c7271649039e62786b31899034670c845307ae1db41a095c31b5e039c07c8de101a23674c0f847508de057c2708fa681f31c9c65b40d184420a4c9019218818f140428182271c2619a46f6906106aa3802061c7270e52016c01380810e5e1c440448ff10d1615e4185870f0e261a64c418e150d46138c3568c2f0a1238641138e130b4a0f342d880c30eb220d445888b7108621643cc84932ea64574c1b40818e22016c01380891fe23e0c34585790e1e1c4c0408e21185e1b9c97085090a0a386427182271c26169470a83cd018620d44218491096e570c6d740c39c263eac0b98a72810318cc39787110e52016c01380891fe23e0cbc4857906161db4061884d116221e406380810d660344a0b8be3195e14341f1838709c20b445b840818e522ff41c38b6d059e02046f040c7a0e609043cb40c38e221ab4351872f0eda1c9c39480c309663d041f980091c1629941e8975c8187016c06188b10299030e38886ad0d461cbc02d8ff11f060c2c3b6887901860adc16882cf1b5e378401f934f1bda018417986691c26140404086b301a2505c286897907c60764270981f17a22bba040c08117f9030e43c80c30cb22ff2061c05b0e4e1acc21892da81131ca402d80270e4e1b7c7108cfd01124d846f080c3018e02f401688b110f2098cc3a80f917f6093c15c40f98c660a743b686b90d5e1a5c9db8c0f19ae122c1f1825109be0b445d140c7818e1ae43578d748187016c36f8e210e4e030c0818d6a81874d846f0829d0e52016c36f8e2119fa0c2c3b680bd005a22c443c826314e24edc8c1925107c603e424595c309bd0226013872900b61b7c7108cfd2f120c2c3938df10112030c5fd8d6b1afa35e41c3872d22a203445cd88b10a1a2d7c1c48ccb151e3ccc91890928187016c39380c3020735bc6b640c38e52016c67e80bd005a22c445b88790f32460c07c8103018623845fe41038d1a02f401688b110f2195c12093b707c6098c08140f9999e4aec66640c3a7b20e243ca408980b61c9c04486b90d5e35d460780bd005a22c443c947f163102263978df100b61c9c5fd80c7017a18cc01688b110f22d7c1c4810901f2030c08793cf0111043e66886b319a503e605e8bfb070e0d046f882f91bda468488540c381ba030c07c8dae8213016c5fd8389021242c40444109829e2a52061c2ef01ba037c46292da81131c9c02d80c7011214e406140c7952e35c2061cbfb0e5e02f4319802d115e1e4419c9072811335143598d42804f1c9c3888323004e023404497bf26ca030c6f08df11b5e016c160849b1236248c48b86b91c41009e01380ff0eda042408780c7303e40ec17d83dc818f036c91c80c7044d043e01381730212009c07f870f0e265e543f785a524723dd2008c16502e20042084c02701fe042406c91192b45042601381550e1e1c5438981892c3a16a2063c8a30a121bda024ce191b3a031c0114027804e0c8c39387250e52012419397890bae096c08480231b3a2f446f08039164610c405e8e0115ee2b041de85b91ba60e2446191ae82131714bc4870f0e2a1c4cbc397ff1ee9031e53991b908c6382a061c3230e4e1c949b289491bc1012638a802706da43ba013c02700920be4144801b005e171439387290046107c7058d9d14721164709402785f21c3c389879f01fe006c013807d051a055c87b89e50751012617c828d0d861c54b7e83bb2545008e06193d3191605840248a4915ae04ec35c81610186504c4fc81090092043c33381a704e2008c64480950dbe3f2a011c13b0d720584061941313f2042401180c70646323a0b0c10902c228040b08667021e01240618ca506de183c06141618186532c60a816102c65dac630810f0092199c652813b191a31fc31c828104a604444488539217d)) (q (ReplayFast.packedGroup 6 0x1541838073008204143d08e1f10663434b8d8e1480c70364242803e808307b4020403f81b2003401180ef1c3a008c00887270e5203c46c78d911b2a0b9c03184571b26106426284d30966365c6c484ed007e0394163883b03be07b46c590891b3503c601180110e4e1ca4232845f1c0a37d420c84d3052e12cc74c8da881df36346ed845f1bb9036601a800d01b103860118729012e5e6206ccd9d1bc23874032844300f1019627d876d0046039cc2480650af2015c0048a648083117c27980f0806b1c3c06c8785001a00d4294952b08a630bc07740358e1e03643c2800d002200d416f80fb09a64b1c02080e1004614c427d88ba81c31c3c06c87850dbe003407f403589661c3c06c8785001a1db401a83dd3102038407fc45301df00446ce8dfb1bc2380c70f8e2101d60a5c01c82e703da13dc07840e181b20034008853101be03ec6ce8dfb1bc2380c70f8daf1c42017401c82e703da0b1c49940d1802203ac0708da4806b12cc06c800d0022138c27d851b004603446ce8dfb1bc2380c70f803501ca0b1c02e82e703da20ea06cc7152d1213f4305800d002203bc0228e0b1b3a37ec6f08e0301d60a5c17380d9020a42242978453096601cc3d087a30f4a20cc41487af10563c746d792c71c2a0f2c1fa80ff0b6211c47098d0f2c965c6ca1481e903ca1cec9e640ff80221db470e855d14ca05e41e040d980220f12022c0d91b2601146c640ef8c5200340088d9d1bf637847018e1301d60a5c01c805521123f6c229952b00e612cc26987a31b5e1ebc78e40559b3a00e40088dfb052e0b9c3b687270e52374c0ef805509da3854bce83d1098a36bcbae88ad14c901566ce80111bf603ac08b400d804e0032020c71116a61a8a006c04108a600443b68727001a5b9c6ce8dfb0076015453297571bda45343d4880d002237ec39397571bda0b9414a80eb240a0c4a02ac72704b6010400684711c3a00242bc8e010e4e01541a5919280ab00449be84711c3a00242bc96e7024e36746fd80eb09f6199c02a87c701de370c0c6857d020a387c0fa908f0552530a077c36d02da4bc40778dd280ab043402a8dc2801b01042298e010eda3674242818114ca00340ba8dc281f30044393822d06aa5c24063cc9b04b500360068341131a061c6e9400d9c26031c0068e731bd900360088dfb01d63e243d08c971c3e1f2c0868295001a488471091c71c05031e388870f2a4a629434240558e4e39dc12d816d06da0adc0088055078a15e434880091bd61a9c6fc4055802260ac1e24041804622ec01180110e4e1c3c27d8d9d1bf6017407380eb1c3a096c1a582b7089611242bc858d0b26387c6e181eb00aa19ec6f68295008213bc70a852d05b626f447883790f090106172804080ab07ac0088dfb01d601743b687110e1e388434082e909ee015404d8a65214659a205fc7270e520f44262842080cb1c9c394846b2151009e02c80110e4e1ca412d834b2466108426980f48023009c00880c71b3a27fca894011818e009c00887110e1e0194abe8d9d003a421a032c065018e009c00893291c26367480091b30e8e02fa032c0c7004e008c00880651b3a03fcbf1807d1c1600742268e1308ae5fe470e4065818e009c388870f0d0254946ce80ff00fa007403240c78e52004401387250046040c063971d01ce03e2063c011004e040c84d876d020e031c47b41078022009c081909b0e4e1ca420c8e151c3222ac7054103804e008c00887250e52384c22f80f98ba23872073c4651c15036601d80391bb103466d785951175031ebf684d8818737c415f8de0817f008c3b687270e5238646ce84551c1610646599309009a29fa013d789004d015602a980a810354546a940798e4e1c943948eed30ce5ff412795151a45009e07c80c3004d01863b68d9d1ba636bc70088a9030206ec5324027810203e407380110e221c3c4ff80c701b202fc70f8061004e0a1403c40c781120c8c3888ff10e2a464455081d90e1e1dc48c797630f0a380c14681fb03fe0342040c0f901ce114c388870f0112384c4ff82b706460c6c0409191018e085433386852a4a396cb8486e5005e087c6f8918f0f0a187c70184b11c2a42ec401971a810303e4044831b13fe039c008876d0e4a1c4c040828d2a4a1b6c282850b0be63d8470f408181f2022418d832301ce1c4438786852e6a020207cc9ff00b61c9c18580bd04a635541c38b890646354495d80f91a9d039e08180e701121c5470083b724cd040e07380f984a61c9c38a8e01076e0db405e838724ce2e22077c1b31b95039e00880e70266380470e818708ea11c423681751ba6367470c8e0b1b862f9c0ee87a70fca50fa073c72501ce0c8c0a140e781ce1c3c220834f0101039e061808906361c5406e80c72e8a031c044831b01ba0854388870f0e2a1b94340911907860db4b2b40d19b86372c6f6915f05e20e52063c70f25ee03bc04040c38642022205fc7110ab101fe06c80c919b50186388870f0e2a1c4c2528ada804f1c9c3928cfe802327fc393807f004e018405f85790e2646642e28010817f018405f85c52f1502fe0309789004e1c4cb0c919080c3030c190831b00c21dc405f87270e4a008c06385311c3227d40688d9d14fa378458d8253049e354a068c76d12e5031e01180270e221c3c07340c3864202f406181c5018e) (q (ReplayFast.packedGroup 6 0x1c4c01c85ab1cc607ec0458027001a004444786d9058500d601a808b004e001400680110dfe1be4293830303a500d638a80370e221c3c01a8685000a1aa402b8a4506f900e62e28026806b003400886f9001a009c01c8527000a13f43b68715060e00fc01d808d006900ee3b68005007213f400680270a4e00fc15640379b3a009c01c96e7002237ec01d800d004e004437c845301d6010c01b8072807f1dfc1848200806f1ea401c8037001a004401386f9060e11ac23887ff0a4e001428393c7007e001201bcded101a003437580eb05ca0c62013c00d00221bfc38780270b621ca439295cf0e2600140118d9d08be00dc03285aa806f011439487252b9e167c6dc81671bf9009e6ce8027000a387439287290b1a1742013c02700461c9c39484191171009e01188b9096600443938729006e37d401c84d31b52009c70482b7058e09846ed4027802237d414b80271bb500de01c87250e521c9c3b688971c3a00142e8858f001a004429284c509a6034437c8dfb1b8638547eb84ed1c060b9c0f48159004e3782002c70f0e26010401b80050b4a1622002c0370082008c6ce800501ce3872002c055006e387c0208d9d0072003437580110eda1c9c394841909a60f3cb8e84b3112e52fc7f2824d009201740708dad1b760c5400282e100d6374202ecddd008a36c2024c2971bc1010e14a82971bda019c6f040378082367401c8e011c3e061c38787250e521c4c13a85d102ea15e40c08dd3006e473c07d81e101d21db45328dc31cc236ba01bce0103021db45328e1f03c2010439287290ba215e470081751b3a010c01b87a10f9659a46e140439c0205d46e184b300821c9439485d10af25ba43e687cf0f5e403c6d78039002213246fd8e1f03c23674074805d052a0a5c6f0872722da28646f18de709de6342020ce011b3a00e40208e1f08ee11c4229817503021db47098e0b1b86299427985830085010601c87130e1e01242d28e1d090a009c020405780221be4006404980725b9c006803900921c3c38985a90a421c9c39287291c3a020405083f30221012670f80391b3a38040248e0102da374a024d6e71c3a1db43948f9d0222094c095816714c9011639287292b9e15e40044039801a004437f40338b6a0022006c0111bf6015c0198049008a003401c8d9d1c3200441a38a7d00221c9c12d8c9b043e199c03b87a1224209ec6f64057808a01546ce82951bd900ce00680110e4e015c12d822f22da0adc9198059006637dc6c78da500c237ca019c03300ae08bc91980590e4e096c15b916d008a00346ce82951bd2368c6f280618976118c9ad403380ae45b4006822f24660164019872704b60adc022801100c225046ce876d09c21c9c39480631bd2381c1728ae508a65c8c03940639c16605c3d187af243a36ba030c0111bee363c6d28df31cfe605a02bc0111bf600e66ce80451bda01240228bd11bc200e4333800d2f461fac89087af0f42453422980891c32015cc0b97f68093011400680111b3a37ec70c8ded068e0b9414a8b190dda3884024845300c2395c70a80631bc248643d4880d058a0c4a031c72704b645b415b8daf2cf245840344061802237ec14a83471be2018411280110ff637ea022c00d00221c9c3928265008a4d3c6ce8dfb1c3201840318de105b20a5c5918aaf15562aa4376807480c70044393822d018d018639382b704b6030a022cd9d008a02240308055001a018a044c00d14e5018e393825b1c32384c0448de109ce071414b80390966214a022c055001a1c9c33d8d9d1c32388402e86ed16320a5c7008de114fa011450c916501f2382c6d78e0300c6370a030cd9d00c2384a031c4bb03d2042a030c0550cce00340088e1914e6008c241804505be3784bce803900c638548c4917a80ab00446fd404580b2602a01fc7152c3900d60e9837e801b00340088035007e114c02a847108ee01147058d9d1bf6378470980630f4220cc0308579086647ac33384f309ea387c8e38e2080c300fc22980551b3a003423b8045002237ec6f080630f4220cc14b80eb08e2384c01a80bf30361f4c71082ed1bda0c147ed88cd01f601841638dae817f11c470984771c160f242298e1f09e610bc2c18dc302ea380202ac00d0e221c3c38a87250e26015427d84f909fe13f456d86a30b4a1e0470e81331ec201e46ef405580aa3872031c297132d015601f8453001a015423580451b3a37840088dfb052e03ac03987a30f5e00d4bc4805701f6446202bcde1002237ec393872505be36bc591843709663c7202acd9d007e114c00680110eda37ec6f084851c260a5c075803900aa15e4004923b14ca385402b80be80ab0034020c0791bc100fe006803f1b3a378470e806501e100fe0118035001a00443b687270e5200fc6ce805d1bf6378414b80eb0072010445c8e0b15ca2b6402a88972e42199c27d80111bf61e843d191210f5e5e8c78e8ded1b5e0c1433d80fb0a5a388406e8e1505d20764926405589f600446fd920d25de112c96285931c3e00bc70a98df2d0213bc0918dec808300446fd82970e4e1ca420c84d309663a646d7403f82de00fa01ac0351c0200440c383c4807f1c943948105211214c42e884fb044d00d60068de11b3a03647098039006a036401f8e1d08a6199c00887110e1e018c6fd8e030d0a549414b80eb05ce) (ReplayFast.packedGroup 6 0x50402e805b101e008c04b8c510eb222dc444806517f656fcb138067071644a40574067901e021cbf48a1080cb58cc04b805b18a21d6445b8889070e55241c48a0f140e5fa44fb40639162216404b801f22ba3f52030c061003d017e204804900be0174011809700b631448ff83e325161d7400f88b110b201868ae811080bf012402e801300be016420d91012e8602b202fd1ff00910176024875700be09144078c3f00ba18fc204944f276240f42c5936b12da47cc8b5822d064a5e0cac795b90cee1b24aca8061018a3d9c940952880c30014011852b0ff2221a02ec00500925acc3ab805f048a203c0118b3b26d625b40308a3900c601748ca871d0e2e19741f28b11205a450c00a966b0b822784821405d8092017c1228b3b00c2018c11d96b3147255dc32f9661027e00141db876f00ba15a480d4063864e3efa030c0050c8247fcabb858b22d638fc1d0405f8282012202ec049004616c40208f1e80af457400f40558236007a024c049017a2d2a024c0bd00b601246aa404d834a007a024c0232ed6025c002802321c622c442c8045017a4fec00f8cbb116a0442022c00520ed00ee002803a8083008c2d880970ec24654064804100b604cc2a1800102e205f495c92a91f3e0722020c5b10046025c3b091950192012c96686412d6600040be92b914c60b2201fd001000200f60b8817d03063c9c7bc8f471de600f40dd80e303ba04343eb8387025d00266de8008806b008c0128529239a40ca00fc01f006a4b740884035806a00fc5844035806a30e201fc03f003e00d486a8373271a052468b403f808200fc01183ed0aae12cc00f8ed3006a3e2c42e821906e61e641e3830b008a10640248323271a096c48f805f14ae3e42024c041096600fc0118529200a144469840458082007c01a803f004602549c6891f1f6a09c4baf8d3e808739f40114041800a3b4c83b8cb4807f571400f4035a826007e00f8d3305fe00fc699801f017a00b445888791da600d40e2824126ea32e4bb58b5f19c500fe020803f1a66007c05e8ed314022fca020c0051a66007c329803b1da500fe01f80911a66007c02d8d351da6011417f8b0e807f34cc00f80bd00b634d43968ed3007e008c0218041008a2fec127870525ca4c7c09382a307c60fbc0ea8cb8808b02f401688b110f24dd40558268808702f417f8042807f34cc00f80bd007e0104021c02d116221e452b9375170a2532020cd3305fe007a01fcd33003e02f476991f925ca0e5ca4b82a7054606840ce80a7038a0b3c3e0401f9a5600fc5bf8d2b007e0e1c00f403f96123b4ca5d8cb51a66016c69a804122a222bc83588b70f3200fc76994bb0026095c12a872d133634bc33692d32f9634b41c68023156244b2020d49b1da500fe0a08d30807741dc21b4039a2a222bc83588b70f321cb496992bb2bf249541c8838f01d900de32091e102ba0f44251801d0592610201ac00520ee3b4a019c4870912628c21c8420804f619429098852942101cad086411ce2519a008c64f00560acc19a80a530aa537a006d3b1289e0504ab84009ae125dda002c0051c0205f4006803300221bec013876d0e4a1ca47108dfb1c32299437680090af263b2006c035001a009c002876d08e6384c6e1980914c900d6bdc8004801b001400690831c0200140be8023004e1db439387250e52382c5328457006e00247098cc90af2400447b400d8046009c01a800d1c16118470c40358046009c709845b1c3100ce01980051c0205f40c481710eda299470e8dc33002387a019c0051c02060c01c8005002200d4c108032806b5edc0024033800a40040028e0102fa05c40c48035004600cc3b687250e52075c01d803f008237346d08ddd037651ac004404180661c9c3928b22807f00446d88db3058e3ad201dc023000a1c9c38787250e521c4c5cb8b6f09320fc46dd8db70b66013485485ab16f500d67008183000900ce7008005030600cc01a8039800a01ec0089789040900de2db8008806738040028033031200dc39480050e4e1c3c392871302e205f477d8dbb00f2020438296cc806f00143948023006e025c0be8dba806700e4002876d024e075c8008e01000a06242298039024e06c4394805b0d5a0044393803b006600fc6fc8dd11c36385c07981e109d2044410487df0fce215428a83f3134a355408f9102807700142398042807338040028035007600e423e84730082010e70f8e1d1c2615ec00440418eda299201cce01000a0624700803b006a1ca402d86ad002200cc01c803f1bf2374470d8e1701e613a40888253025623945438363220500fe394855d022100e601d8729000a1c3c39287131b76094c0b88efb062d00ce3948e1d022200e40198db6807705f400240398e5204440198253000a1c9c38787250e2611bc2d28081281e619a01bc189000900d63948023012e009e700800503123872006c0050e4e1ca4bc94005806a009c002800d00221db437f86f92472149c01f40358e2a0dfc002803519be00dc00280350bde009c00680390a42451c68d88e3003a07cc1474039806a00dcbce80050bde140c0fd808b004e0034008870f11c64d4c4e895f105ae529a01bc005006a17bc2818027001a00443b68727007200dc16f80f5069639dc25492fb219500e60028cdf006900de002803511c6001401a870f006e)))) (q (q (ReplayFast.packedGroup 6 0x8a050c6af30c501eeb0893b102665692005c07b0015027e2fe928900ed025650195eb150101de03b8091800a2d2a03bc0051a9e02448a888af20d61cb400280771aa24aec4c092d28123016c0028d5480ef011402d80051aaa4544458826310d221644d58d4f058632ec039976b0c02044400f88b52bf64dc42468023032e47c4a8783651a9a466c6eb40398c02069401c402186b2279cafe8020807358bc8e14027804e0032010c253000a2c541c48387154e016c0a08b1913ce526c4808acd163a00e458b4005800a008403b85450a8e1c740488a6300b602f401688b110f2001445e81c504824dd401080770a8a007c2a187210a6a25341c48065092a2a6203bc0bd005a22c443c8021000a0714120865b07c60bfc03b9749129a049c9dc4077800a071401080910ca6063c1a592e5065e025403b88d502490256a4b85fd2d8e07bc0984021817a078c01688b110b221e417f80210ac60fcc32a8ce50e020cf41984021800a0714002802d116221e417f824115d1001617f80950122027c05480bd06da02440228021005a22c443c80a1014e5204774947f071218c4547839714d21d4400240a7808a016c01080bd005a22c443c80910ca639949ba974d0451027e04a80bd06da00b445b8799013e143417f856506161bcc050409f812a0bfc02d80bd06da02440228021005a22dc3cc87f511621594185831b013e028437880a7071227b435889f2814f21e4a408b4f1dd2093ca3f83e3071218c414c8a8f215a0994b7840a1808a008405e802d116221e458c824f26ea610a04fc6ad292a1bc426d8b1907c62d3a04ac091153e02f2010c2ff017a00b445b809117f6008405e828b17f902464e68091017a00b44588653086e0bfc5fd8a55277248540228a08812302f401688b110f2016c32993750862273404880bd005a22c443c937504820714457906b04c60cbc97580450d362982048c091017a00b4458887926ea090404e81c4812302f401688af20d622c413188790682016c4e68091012a18d49ba8241038a546439686b11e42616c969938b0c1607b4115848b0f2214d42ea8f49003d025605e836d017a02546028a54812b194c12d8f968123273405e802d116221e41259375180a2e7a044c3ed0045021e1ce8380810b027c9dd407d854e4b9203dd1f9065e08cc97a40799a260f7c9d14077845e2972002c005039901d6002945680530014014406b800a2eca034c0053125019e0028ad480bf00149fd405d800a492a02cc0051219012e0029210808300149de403d800a447a015c0050e450006000901b002a0444002801500ae090400680490eae008c3af85d11162216400b812700560f8c32e80590abe017429a801f008211748e6858d0b261644c0a803d0bfe2aec96a909d02421dd2020c52909a213149e785f32882383201ed1cd279e4692015c0230cbe3a0c0da86430c7e483a00dc51107da22d47c5801b268211a200dc3ed2c41005e7c39490802b006c02b8017009600548d9900131d6096200ac01b00ae005c8d9804b2ed6012402d802b20020964c63807d26fa03240808f9f1eda00f40be818902e2005464a81c9095a0e7a01ed8c726bd00ae00d801700ae01242fe936d2366012c12c98c717c2066a00dc057002e012cbb58049004600ac0178645045e08c4800807d018a0324080801b00b654a42fe8f2b2d26429c25592811ece1704953817d0381006e02b822f0092191401780170036057420886031251006e00b80570096012403e81010192400401182310c8a00bc79590a7008207040c4803c802f4854bb58057001a012401180170036100c294805f00ce01a42d88133110e53cc035807508ce3a9403b80050ede150c2b685af00f2063407b83b91c620d1425b8c2080f300140a885a30c6d01d6754904700ea3f12035d10500d501d620180730bfa007c03a82951fee01de9b083b7233901d6571848d162d01ce002876e80d30014bb5801b001a14a403487f920a101ae3179709050e2f5c12c4069801a008c129838921862a0a033d76b0036017c006805b0a52008c0e08e89202e53cc233901b0b823d6494080652039017e0248057002e006cba184030cba4254042916b1fd2057200ec21d042a446411a401b801a14a4011801b0b823a6a00dc00d00b614a4bb5801b00464b2459781811d05006e0068529004618940328272802f5dac02b800d0092006c00b801d082e095c5b181e700b60dc448a875b115e41ac8ff805e80cb073c11b405f8eae27843ee94331445015e024886500ad01762dc879b0d7d015e024800d0046017400286410f76016c009984108020f8c0ed9743099600447ea89150b72278c8a885731162624c42c859d00ad01760248013304a01240098023022216e433283e300b626d420a805d0ebe22c442c915d003e17fc92490b70abe14d41ac80490c7e29ac3a7867280bb016c024800d18a21984318805d17f61d6c45b88af1112205c1c48a95146a2a644f68a8f2c6a434c3b994a880bb016c628875b27e2003402480130cca198438f805b18a2017403180650616017c16f4065a8da0352031cb1917fa0e2451b8a9d2fd22a4202fc4d72511017602d8c510eb622bc83588b104c62d0451192eb2b7d003602487570282017402d880f0046025c02f93b1001a0f8c04e80630ebd017e024875700be) (q (ReplayFast.packedGroup 6 0x27d201cc00118e900de0008d7a806b000420240318002559a016c0011a3900ae0008cc2804f0004542402580022c6a011c001166900860008b90803700046b240178002361a00ac0011ad1004e0008c5a80230004685400b80023582004c00118a6315c3588c5a800b068c00f400180b6001402280110002002c0048423000a526c01b896d10c10046000800b0012108c002949b00710026002803b000a0004004832305564e9c40082a5001b046c09e400980020aac00281b10012008408d814d116e1fd455c800d274e0a9409e400d84820aac15b868b06160c6c16a82990536226c1db87b51fa5002e000800b05620122005c005001200043ab86412936203c00981f9167a26e42c5830923390016000809100b60014004814102890016002889300161f7400880012e860ac400698ab00fe3cec88c81128023016c00080110562009a008c7dd001753fc05b4009801200440054009808a0044002800911250046004800500021d5c8f7801b12fa0aac3568011002a48542ed92f3010247c405980b917b9005600081c5001247bc323834b14c60aacc2b98f1002a326c05285e900e5005619088fd2321004600086470012005c024874f0886004434780148023011400086470012005c02480112c02191cb8482870daa1a9200dc001053e005e1588000802b00acc7898571fc2615c1558058801710dc004c0012e8600240ca8211004600b4458886929d215e43a883410016191c333926923fe162c2998097002a56844d3815b155a01ac01e8f3b22d6087c14180750a6a31cc00f848b1e8e3f747e385df05d609fa00ac751006a012c1a88024802744044da40098026008c00a80970002002400586470eae162c00b8529004a174401f86e0802f00048ff83e30026008c00a80970ebe22c442c80171692018200bc0012e86132a009c00129425d0c32380132ef64e8a009c0012dda016c005944f01060dc49d883e30c8e162c55894a108a60024010916b04b226e40ae82af0d5a005c3ae88b70fea1e6400d9863002611b423d80310de20c2c037403186e21d7445b87990dde061c0ba818131ba4e7c68f8f691c6e014c21581bd09ce0d8c881805f1229004e12080010d16008480d8fc71fba0a843fe87a500260c2c578832905363bcc06f971880270eac023817d0306004a00dc05b06e21d74458885917fa55541c38b78802f419cc31814a80273fe47e38ef31fba3de47d68f2680170004323944f1e9e162c8f4916a800301dc000957b0016000403b801325ca525c0d68b3b26da2d8c11796b30061004e6a0800b800201dc02d80210eae005420592150026090400580170282013c1298755029a22c4408801b0712015c04f804080af2a6454980a31539010611b814d1162204400a92150026090420592850596534409385cb0a91006e302820d2d122e7409b8b950055005e03b8001002a537403b8001002a4854009840b0cbe30fc054400b80ee0004b768014800301dc02d800b00c601040a0944f0482094c1c48111000231645418c470eb652ec4588cc110222164a68812700ad000608882530712008402d80770016018c020801b289e0904032800102660dc43af94911162049c42c80ad0d290006031802100b601dc00580410eae006c1298389022201940cf94bb289e0954120863f042e5cb401180970ebe00044588859002e049c05693970abe0174af7854d088a4ce430582750b490196a278255048218fc10b88eb145e239454394c70d624aec45888b720da4a14188830d102221644348799071a07b4a6895f902521434274809b0fa206640328023218601c400f82370d7e493c0348067088a0f8c245947480e34f140a94065a89e5844558815300c9015e10c9403014e007a00dc01b02665844a52401b97f60e2462a875b11622164420866700e2008c02b824102225244093807b003601e203dc141152a52ec056882119a101e665f94bb150101c65fd838918aa1d6c458885902224ec41f194a12c2201ec85b801f14de265403c404180e2010416180210d420d6404a4083ae5a08b476d407180b62d02013c00d004e42f4c424063814201dc03194bb0026095c120805b0282053445888110222002c010807117f6020ca688c448107002c08880770142050402d80632976004c120802104ae01c46af800b022201dc050814100b6053403194bb00260904010825700e22fec6ab8c51067622c409380ad114e18f431d8129025a22dc3cc8cbf188a358c4d9820b2afe23fc0418391071e03cc287809280e3053445b888900e202aa056c53901fa007a055cd5931d263046234071829a22bc83588b70f3222c4434881104a651b437886ef06220c34038866d1602312a038c1b118a226b46ae8cbd18865644969850f29a2182c0f681291b82026c00f87d1033257ea031c05b00ee02840a0814d116e2224005802128f6018c03880a38cda2c0409a40a18016016c01082c300823144adf8a230fba02843368b5480830b0c005807700b61bac006802700e6114cc55801313f61824be2823b014604fc727839922320e6c1c28e5f09c61bfc1db83bb1dc63c6499290150692405a005c07701560cbc31f81950016010434340aba5ca4d3c1cb807700420db4551985306c204cc3309361077e05bc0b58e84815325b438b8645162232c2053c8b500f6) (ReplayFast.packedGroup 5 0x7ca7994951fa2140c01786492a8a5faa009c0570026007a008c01100e9004e02d805d24f900460a080712936002ca5d80130c162834008803b0056123400a942f008258448fc804e802352eca4d800b00221234015401180e2004c50690db293652ec033860b02820044972949705460674c4a80690a0e13f48248e29006d00460058017008200dc31c942f00564f2c29c8010802f584401581110112481c93284bc80275daca5d814100e2526c00580170e361cacb44802300a200a400996112d5200d401581bf002a12341c6803102d21de2009c00b008200dc009402980fa00a2028c7170cbd008e38b865f0076002c1f180790e9e00dc36f802280530e5c8fc81be804714a401d9054802f00a4afe949b028201c43338037001652ec009c02b00a2005c011831d002501460288110805301c4a4d800b028252ec02095fd00ee00a401d961115620194015848d00d64132014d4bb001600a49d8961107c601e60158035091a12f4423886700d61762014c25704aa18fca5d82191cb6197c31f91e70052563a03bd44f008101c6bb5800724de52eca4d976b073a01b404c80072b7609dc8c8805300e25f0a03ac0592511018e026805900c501c61cd81fb041e4d841c040678a06019a037c001049e094a035c031002901a62e9862a80cf174c25640658ba612ba00fc5f5003d018e2fb801e80c317e400f405f8942007a02ec617003d016e30d801e80b3180400f40578a96007a029d6890a75014631c87350502123429c88912c5a5224a08404f84225842025d8571e02191c1c6923500810126bdf90ce807302c402580390e822ad4024404b80721bfc4478ab5073a43c493783272b7606e201cc0390762031406b80cb00961bd40d587870e36074c857404b822a00e601c80cd01b61b3c44783af0e961e1c313809d009500e601c944900970e7404c93fd1d963dd201cc08b011a021a019c53926310076b398032801b00341918141003a011410c88db24da256cb3080fb2d8a03d49209696803b0c8c37f804b0282003400e803900020c8c027800b0c6a034c4ad96610d5a0a7407d8693114a577a00ec3230dfe01cc2ff851d0a4a4de488c801d24e5013e9bc81410b850036027800b055662ac027800b00e64de4191814105b60b640288053001a5782029c051099e39dc784404f864645fc06983230d16013c37f93790646147c29395d724e6014c5c782a3040e465a029c073145a072c8d182da809f62ac06986cb26f249b428f80dd06460854107404baed6094c013c389004d00060008d52809300040a14047800202d2020c0011ab500fe00089fc807b0004c30403b8002))) (q (ReplayFast.packedGroup 4 0x504cc15400f84b614647c8400d8002002c4b187650e2e58ec10c83c7064e0b0c1cd80730092131a005d5c50001002696e8000800f113c0214005a71a00061298027070e008400080050e9a0cbc029400580020e74002868b0002011433c80991cb60024937976b000d00260008045001e01b418d83210132001434586792b7600e40088ee100124644297819d2ed6021c01f8a0b02fa060409c801c801300e413b850b0a0e1c643a480070176011a002c0010022002c0429365038d0006022800d00220004011800b0c6a006c02c804d002a0d94a4b896f00261cdc00f838d000a018c030860b0a6a1c849ab8383053a4bf4129832d0011001600f838d0036013402c836512de525c011800b002a122c04794f3292a504488c804100be140c00b80050e321c7408c93ed0d11007e011800b0036016402680152b760dfc3908061003e005c245860b285e0102011c0550037003400d8045002a0044000802300161ac4015848d2aea4e2c016889121b6212442d803d0222390cb57833d04a5008e375802305564a8406783810e3e08f2011c025008a004400a8197001a01bc129801b000200ac01190db00d600b42ee976921d2002c5238040804700ac01e8111169e196c01988c710ee002c433925b0095005e02c836512de004c059949700c2) (q (ReplayFast.packedGroup 3 0x2da40a48b50801f001cc66400d800e639a005c17f0519001e10c800d008a002c2948001078e0114003800b23660024007841900060042007c00121aa0f1c003800b2366010c000938d00062bea003c00100060f0c1e382fb001a43f400480c10002002c0048045000e10641e3800d201a56bc1e195c10362094c86a98590086003c84d8ae51dba09240098f9511563e4a003c007002300041e3800d008a002c1e182fb06524e3400490b526aa004494192bd01820b0c9df86a2802b504c000400780024e3400083c7001a56bc022800b201a435400340139d0e39647268e2b03c21af2008c00100320f0c86a81390316) (ReplayFast.packedGroup 1 0x41b9800d00063ed400a8005000e3eec12940038002005400180052b1a39cc73d800b030a05ec08e40038002000c1298015001e04ac1c380050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37013 : (runProg 6 (evenMask 217) (s37013,get4 s37013 0) p37013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h76 h84 h90 h93 h96 h112 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7741 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4929,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R (R (R Z5402 u48 48) u90 90) u112 112),Z1744,Z1744⟩,⟨(R u126 Z2384 126),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z954,(R (R Z5038 u48 48) u112 112),Z954,Z954⟩,⟨Z1866,Z5682,Z1866,Z1866⟩,⟨(R Z2661 u116 116),(R Z6842 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5157 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5782,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7069,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4564 u48 48) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5286,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,⟨(R (R Z3258 u125 125) u128 128),Z7495,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3608,Z7777,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4947 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R (R Z5457 u48 48) u112 112),Z1763,Z1763⟩,⟨Z2444,(R (R Z6710 u52 52) u116 116),Z2444,Z2444⟩⟩,⟨⟨Z288,Z3829,Z288,Z288⟩,⟨Z1046,(R Z5062 u84 84),Z1046,Z1046⟩,⟨Z1908,Z5703,Z1908,Z1908⟩,⟨Z2764,(R (R Z6867 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),Z4251,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1222 96),(R Z5180 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2068,Z5804,Z2068,Z2068⟩,⟨(R u121 Z2963 121),Z7154,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4644,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u96 Z1585 96),Z5310,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2234,Z6046,Z2234,Z2234⟩,⟨Z3351,(R (R Z7559 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R (R Z7828 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z864,Z4994,Z864,Z864⟩,⟨Z1797,(R (R Z5488 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u121 Z2538 121),(R Z6769 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3875,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R (R Z5082 u84 84) u90 90),Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5735 u48 48) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2853,(R (R Z6930 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4288 u48 48) u90 90) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1341,(R Z5200 u90 90),Z1341,Z1341⟩,⟨(R u57 Z2102 57),Z5830,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3045 121),(R (R Z7276 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z680,(R (R Z4670 u48 48) u112 112),Z680,Z680⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5355 u90 90),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u76 Z2272 76),Z6206,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3388,(R (R Z7621 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z915 u90 90),Z5016,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1829,(R (R Z5656 u48 48) u112 112),Z1829,Z1829⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6808 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z4082,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5140 u84 84),Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z5763,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2873,(R Z6996 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z545,Z4367,Z545,Z545⟩,⟨Z1388,Z5262,Z1388,Z1388⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5848 u48 48) u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3107,Z7398,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z714 7),(R Z4910 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R Z5379 u90 90),Z1706,Z1706⟩,⟨(R Z2321 u61 61),(R (R Z6394 u52 52) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3470,(R Z7693 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R (R Z780 u12 12) u48 48),Z4933,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1751,(R Z5409 u90 90),Z1751,Z1751⟩,⟨(R Z2396 u112 112),Z6618,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z966 u84 84),Z5043,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u116 116),(R (R Z5687 u48 48) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2665,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2665,Z2665⟩⟩,⟨⟨Z386,(R Z4184 u84 84),Z386,Z386⟩,⟨(R u71 Z1175 71),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5787,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R (R Z7093 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4582,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5292 u48 48) u112 112),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨Z3317,(R Z7512 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R Z7792 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R Z4951 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,Z5468,Z1768,Z1768⟩,⟨(R Z2450 u112 112),Z6720,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z292,Z3837,Z292,Z292⟩,⟨Z1056,(R Z5067 u84 84),Z1056,Z1056⟩,⟨Z1919,Z5712,Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6876 u52 52) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z450,(R Z4266 u90 90),Z450,Z450⟩,⟨(R Z1231 u84 84),(R Z5184 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2077 u112 112),Z5814,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7186 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z638,(R (R Z4651 u48 48) u112 112),Z638,Z638⟩,⟨(R u93 Z1590 93),(R Z5317 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨Z3357,(R Z7578 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7836,(R u65 Z63 65)⟩,⟨Z875,Z4998,Z875,Z875⟩,⟨Z1813,(R (R Z5492 u48 48) u112 112),Z1813,Z1813⟩,⟨(R u121 Z2547 121),Z6781,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1090 30),(R (R Z5087 u84 84) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨Z2857,Z6939,Z2857,Z2857⟩⟩,⟨⟨(R Z517 u12 12),(R Z4308 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5204 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z5836,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),(R (R Z7290 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z689,Z4688,Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z5360 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2282,Z6270,Z2282,Z2282⟩,⟨Z3415,(R (R Z7630 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z5020,Z919,Z919⟩,⟨(R Z1839 u52 52),Z5661,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2632,Z6814,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4095 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5144 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R (R Z5768 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2877,(R (R Z7014 u52 52) u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4486 u48 48) u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1392,Z5272,Z1392,Z1392⟩,⟨Z2173,(R (R Z5852 u48 48) u112 112),Z2173,Z2173⟩,⟨(R Z3121 u116 116),(R (R Z7421 u52 52) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4915 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1717,(R Z5385 u90 90),Z1717,Z1717⟩,⟨Z2330,Z6430,Z2330,Z2330⟩,⟨Z3498,Z7706,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z4937 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1755,(R Z5417 u90 90),Z1755,Z1755⟩,⟨(R Z2423 u48 48),Z6638,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨Z971,Z5048,Z971,Z971⟩,⟨Z1894,(R (R Z5691 u48 48) u112 112),Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6854 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4226 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1201,(R Z5169 u84 84),Z1201,Z1201⟩,⟨Z2042,Z5793,Z2042,Z2042⟩,⟨(R u121 Z2951 121),(R Z7118 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4596 u48 48) u112 112),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1572,(R (R Z5296 u48 48) u112 112),Z1572,Z1572⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨Z3323,(R Z7523 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7808,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4960,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R (R Z5474 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2507,(R (R Z6729 u52 52) u116 116),Z2507,Z2507⟩⟩,⟨⟨Z296,Z3859,Z296,Z296⟩,⟨(R u93 Z1064 93),(R Z5071 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1923,(R (R Z5718 u48 48) u112 112),Z1923,Z1923⟩,⟨Z2827,Z6888,Z2827,Z2827⟩⟩,⟨⟨(R Z462 u12 12),(R Z4272 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5190 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u112 112),(R (R Z5820 u48 48) u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3021 57),(R (R Z7236 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,(R (R Z4655 u48 48) u112 112),Z652,Z652⟩,⟨(R u93 Z1595 93),(R Z5321 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3375,(R Z7593 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R (R Z7844 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z882,(R (R Z5005 u48 48) u112 112),Z882,Z882⟩,⟨Z1817,Z5502,Z1817,Z1817⟩,⟨Z2556,Z6785,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3947 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5100 u84 84),Z1105,Z1105⟩,⟨Z1961,Z5747,Z1961,Z1961⟩,⟨Z2862,Z6970,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z523 76),Z4330,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨(R u121 Z2126 121),(R (R Z5840 u48 48) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4716,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5364 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2289 u112 112),Z6334,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3427,(R Z7646 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3756,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z926,Z5026,Z926,Z926⟩,⟨Z1849,Z5668,Z1849,Z1849⟩,⟨(R Z2637 u52 52),(R Z6829 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z5148 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R (R Z5772 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7029 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4531,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),Z5276,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2185,Z5857,Z2185,Z2185⟩,⟨Z3211,(R (R Z7459 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z736 71),(R Z4919 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5391 u90 90),Z1726,Z1726⟩,⟨Z2339,(R (R Z6486 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3505,Z7719,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7763 u28 28),(R u65 Z21 65)⟩,⟨(R u96 (R u76 Z796 76) 96),(R Z4943 u90 90),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1759,Z5450,Z1759,Z1759⟩,⟨Z2439,(R (R Z6682 u52 52) u116 116),Z2439,Z2439⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨(R (R Z992 u28 28) u52 52),Z5053,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1900,Z5698,Z1900,Z1900⟩,⟨(R Z2745 u61 61),Z6859,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4239,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5175 u48 48) u84 84) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2054 u48 48),(R (R Z5798 u48 48) u112 112),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2956 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4623 u48 48) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5302,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2228,Z6014,Z2228,Z2228⟩,⟨Z3335,(R (R Z7537 u52 52) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R (R Z7817 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1792,(R (R Z5481 u48 48) u112 112),Z1792,Z1792⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z5078 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1931,Z5728,Z1931,Z1931⟩,⟨Z2836,Z6919,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z477 76),(R Z4283 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u30 Z1293 30),(R Z5196 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u57 Z2089 57),Z5824,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R (R Z7263 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,(R (R Z4662 u48 48) u112 112),Z657,Z657⟩,⟨(R u96 Z1638 96),(R Z5326 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2256,Z6142,Z2256,Z2256⟩,⟨Z3382,(R (R Z7610 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R (R Z7851 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5010,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z5507,Z1822,Z1822⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6796 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z4062,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5132 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1971 u118 118),Z5752,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2866,Z6987,Z2866,Z2866⟩⟩,⟨⟨Z531,(R (R Z4343 u48 48) u112 112),Z531,Z531⟩,⟨Z1377,Z5250,Z1377,Z1377⟩,⟨Z2140,(R (R Z5844 u48 48) u112 112),Z2140,Z2140⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7370,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z705,(R Z4904 u84 84),Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6370,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,(R (R Z7676 u52 52) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3776,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z938,Z5030,Z938,Z938⟩,⟨Z1857,(R (R Z5673 u48 48) u112 112),Z1857,Z1857⟩,⟨Z2657,Z6835,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z363 71),Z4119,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5153 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5776,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7055,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),Z4554,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1487 93),Z5282,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7484 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4925,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R (R (R Z5398 u48 48) u90 90) u112 112),Z1739,Z1739⟩,⟨(R Z2346 u125 125),Z6518,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3517,(R (R Z7728 u52 52) u116 116),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R Z7742 u28 28),(R u1 Z6 1)⟩,⟨Z754,(R (R Z4930 u48 48) u112 112),Z754,Z754⟩,⟨Z1746,(R Z5405 u90 90),Z1746,Z1746⟩,⟨(R u126 Z2391 126),(R (R Z6594 u52 52) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R (R Z5039 u48 48) u112 112),Z958,Z958⟩,⟨(R Z1867 u116 116),Z5683,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2662 u116 116),(R Z6843 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z5783,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z7072 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4567,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5287,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2207,Z5869,Z2207,Z2207⟩,⟨(R (R Z3259 u125 125) u128 128),Z7497,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3610,(R (R Z7780 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4948 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z5462,Z1764,Z1764⟩,⟨Z2446,Z6715,Z2446,Z2446⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨(R u93 Z1051 93),(R Z5063 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1909,Z5704,Z1909,Z1909⟩,⟨(R (R Z2766 u118 118) u125 125),Z6870,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4252,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1223 96),(R Z5181 u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2069,Z5805,Z2069,Z2069⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7156 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z632,Z4647,Z632,Z632⟩,⟨(R u96 Z1586 96),Z5311,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨Z3352,(R (R Z7562 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R (R Z7830 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z866,(R (R Z4995 u48 48) u112 112),Z866,Z866⟩,⟨Z1799,(R (R Z5489 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u121 Z2541 121),Z6773,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1084 30),(R (R Z5083 u84 84) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5736 u48 48) u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2854,Z6931,Z2854,Z2854⟩⟩,⟨⟨Z493,(R Z4291 u90 90),Z493,Z493⟩,⟨Z1353,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1353,Z1353⟩,⟨(R u121 Z2112 121),Z5832,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),(R (R Z7281 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z682,(R (R Z4671 u48 48) u112 112),Z682,Z682⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5356 u48 48) u90 90) u112 112),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2276,(R (R Z6226 u52 52) u116 116),Z2276,Z2276⟩,⟨Z3390,Z7623,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z5017,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,Z5658,Z1831,Z1831⟩,⟨(R Z2611 u118 118),Z6810,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z336 7),Z4086,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z5764,Z1977,Z1977⟩,⟨Z2874,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z573 76),Z4474,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,Z5268,Z1389,Z1389⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5849 u48 48) u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7400,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4911 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5381 u90 90),Z1712,Z1712⟩,⟨Z2323,Z6402,Z2323,Z2323⟩,⟨Z3471,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R Z7748 u28 28),(R u1 Z14 1)⟩,⟨(R (R (R Z781 u12 12) u32 32) u48 48),Z4934,(R (R (R Z781 u12 12) u32 32) u48 48),(R (R (R Z781 u12 12) u32 32) u48 48)⟩,⟨Z1752,(R Z5411 u90 90),Z1752,Z1752⟩,⟨Z2401,(R (R Z6622 u52 52) u116 116),Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3792,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z967 u84 84),Z5044,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R (R Z5688 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2719,Z6848,Z2719,Z2719⟩⟩,⟨⟨Z387,(R Z4187 u84 84),Z387,Z387⟩,⟨Z1182,(R Z5166 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z5788,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R (R Z7105 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4587,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5293 u48 48) u112 112),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2219,Z5970,Z2219,Z2219⟩,⟨Z3318,Z7514,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7798,(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z4954,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1770,Z5471,Z1770,Z1770⟩,⟨(R Z2451 u112 112),(R Z6721 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z293,Z3840,Z293,Z293⟩,⟨(R u93 Z1058 93),(R Z5068 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1920,Z5714,Z1920,Z1920⟩,⟨(R Z2771 u125 125),(R (R Z6879 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z459,(R Z4267 u90 90),Z459,Z459⟩,⟨Z1235,(R Z5187 u84 84),Z1235,Z1235⟩,⟨(R Z2078 u112 112),(R (R Z5817 u48 48) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3018,(R (R Z7200 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4652 u48 48) u112 112),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1591 93),(R Z5318 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2239,Z6078,Z2239,Z2239⟩,⟨Z3359,Z7581,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R (R Z7838 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z877,Z4999,Z877,Z877⟩,⟨Z1814,(R (R Z5493 u48 48) u112 112),Z1814,Z1814⟩,⟨(R u121 Z2548 121),Z6782,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3884,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1093 30),(R Z5093 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1955,Z5743,Z1955,Z1955⟩,⟨Z2858,Z6953,Z2858,Z2858⟩⟩,⟨⟨(R Z518 u12 12),(R Z4311 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5205 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2121 121),Z5837,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3056 121),(R (R Z7292 u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z693,Z4691,Z693,Z693⟩,⟨(R u1 Z1666 1),(R Z5361 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u76 Z2283 76),(R (R Z6286 u52 52) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3422,(R (R Z7632 u52 52) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,(R (R Z5022 u48 48) u112 112),Z921,Z921⟩,⟨Z1845,Z5662,Z1845,Z1845⟩,⟨Z2633,(R (R Z6816 u52 52) u116 116),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4096 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5145 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R (R Z5769 u48 48) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z7017,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4487 u48 48) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1393,Z5273,Z1393,Z1393⟩,⟨Z2177,Z5853,Z2177,Z2177⟩,⟨(R (R Z3123 u116 116) u128 128),Z7422,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4916 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R Z5388 u90 90),Z1720,Z1720⟩,⟨Z2332,Z6434,Z2332,Z2332⟩,⟨Z3500,(R (R Z7710 u52 52) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R Z7754 u28 28),(R u1 Z18 1)⟩,⟨(R u96 Z787 96),(R Z4940 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1756,Z5446,Z1756,Z1756⟩,⟨(R Z2426 u48 48),(R (R Z6646 u52 52) u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z267,Z3806,Z267,Z267⟩,⟨Z973,Z5050,Z973,Z973⟩,⟨Z1897,(R (R Z5692 u48 48) u112 112),Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),Z6856,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4227 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R Z5170 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2043,Z5794,Z2043,Z2043⟩,⟨(R u121 Z2952 121),(R (R Z7126 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4599,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5297 u48 48) u112 112),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3324,(R Z7525 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7810 u52 52) u116 116),Z35⟩,⟨(R u65 Z847 65),Z4961,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z298,Z3860,Z298,Z298⟩,⟨(R u93 Z1067 93),(R Z5072 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨Z2830,(R Z6891 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u76 Z467 76),(R Z4274 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R Z5191 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u112 112),(R (R Z5821 u48 48) u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3022 57),(R (R Z7246 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,(R (R Z4657 u48 48) u112 112),Z653,Z653⟩,⟨Z1597,(R Z5322 u90 90),Z1597,Z1597⟩,⟨Z2244,Z6126,Z2244,Z2244⟩,⟨Z3376,(R Z7594 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R (R Z7846 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z884,Z5007,Z884,Z884⟩,⟨Z1818,Z5504,Z1818,Z1818⟩,⟨Z2560,Z6787,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),Z4055,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5127 u84 84),Z1108,Z1108⟩,⟨Z1963,Z5749,Z1963,Z1963⟩,⟨Z2863,(R (R Z6980 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z525 76),Z4335,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,(R (R Z5215 u48 48) u112 112),Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R (R Z5841 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),(R (R Z7341 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4719,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2295,(R (R Z6342 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3428,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z164,Z3757,Z164,Z164⟩,⟨Z928,Z5027,Z928,Z928⟩,⟨Z1851,Z5669,Z1851,Z1851⟩,⟨Z2652,Z6830,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z344 7),Z4107,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5149 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R (R Z5773 u48 48) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7032 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4539,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5278 u48 48) u112 112),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2186,Z5859,Z2186,Z2186⟩,⟨Z3231,(R (R Z7466 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z739 71),(R Z4920 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5394 u90 90),Z1729,Z1729⟩,⟨(R Z2342 u125 125),Z6502,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,(R (R Z7721 u52 52) u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u96 Z798 96),(R Z4944 u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1760,Z5451,Z1760,Z1760⟩,⟨Z2440,Z6690,Z2440,Z2440⟩⟩,⟨⟨Z271,Z3826,Z271,Z271⟩,⟨(R (R Z996 u28 28) u52 52),Z5054,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1902,Z5699,Z1902,Z1902⟩,⟨Z2757,(R (R Z6861 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),Z4240,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2057,(R (R Z5799 u48 48) u112 112),Z2057,Z2057⟩,⟨(R u121 Z2957 121),(R (R Z7143 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,(R (R Z4624 u48 48) u112 112),Z621,Z621⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5303,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨Z3337,Z7547,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7821 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4965,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,Z5482,Z1793,Z1793⟩,⟨(R u57 Z2521 57),Z6761,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3864,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1078 30),(R (R Z5079 u84 84) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1937,(R (R Z5732 u48 48) u112 112),Z1937,Z1937⟩,⟨Z2842,Z6920,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u30 Z1294 30),(R Z5197 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u57 Z2093 57),Z5825,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3032 57),Z7265,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,(R (R Z4663 u48 48) u112 112),Z663,Z663⟩,⟨(R u96 Z1640 96),(R Z5352 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6154,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3384,Z7613,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R (R Z912 u84 84) u90 90),Z5011,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1823,Z5508,Z1823,Z1823⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6802,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z4074,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5134 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1973 u118 118),(R (R Z5754 u48 48) u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2868,(R (R Z6990 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨Z532,Z4352,Z532,Z532⟩,⟨Z1378,(R (R Z5251 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2145,(R (R Z5845 u48 48) u112 112),Z2145,Z2145⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7378,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4905 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5376 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6374,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,(R (R Z7680 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3778,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z940,Z5035,Z940,Z940⟩,⟨Z1859,Z5678,Z1859,Z1859⟩,⟨Z2658,(R (R Z6837 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4127 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5154 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z5777,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7057,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4561 u48 48) u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1490 93),Z5283,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2194,Z5864,Z2194,Z2194⟩,⟨Z3254,(R (R Z7488 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z746 71),Z4926,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1740,Z1740⟩,⟨(R Z2347 u125 125),(R (R Z6526 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,(R (R Z7732 u52 52) u116 116),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R Z7743 u28 28),(R u1 Z7 1)⟩,⟨Z758,Z4931,Z758,Z758⟩,⟨Z1749,(R Z5406 u90 90),Z1749,Z1749⟩,⟨(R u126 Z2393 126),Z6602,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,(R (R Z5040 u48 48) u112 112),Z961,Z961⟩,⟨(R Z1868 u116 116),Z5685,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2663 u116 116),(R Z6844 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4170 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z5161 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5785,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R (R Z7080 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4575,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5288,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2210,Z5871,Z2210,Z2210⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7499 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R (R Z7785 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z4949 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5464,Z1765,Z1765⟩,⟨(R Z2448 u112 112),Z6716,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,⟨Z1053,(R Z5065 u84 84),Z1053,Z1053⟩,⟨Z1911,Z5706,Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6872 u52 52) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z436,(R Z4254 u90 90),Z436,Z436⟩,⟨Z1224,(R Z5182 u84 84),Z1224,Z1224⟩,⟨Z2072,Z5811,Z2072,Z2072⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7165 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4649 u48 48) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u96 Z1588 96),Z5312,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2236,Z6058,Z2236,Z2236⟩,⟨Z3353,(R (R Z7566 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R (R Z7832 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z868,Z4996,Z868,Z868⟩,⟨Z1805,(R (R Z5490 u48 48) u112 112),Z1805,Z1805⟩,⟨(R u121 Z2542 121),Z6779,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1087 30),(R (R Z5085 u84 84) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1951,(R (R Z5737 u48 48) u112 112),Z1951,Z1951⟩,⟨Z2855,Z6933,Z2855,Z2855⟩⟩,⟨⟨(R Z514 u12 12),(R Z4299 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,(R Z5202 u90 90),Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z5834,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),(R (R Z7285 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z685,Z4679,Z685,Z685⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5357 u90 90),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u76 Z2277 76),Z6246,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3412,(R (R Z7625 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3725,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5018,Z917,Z917⟩,⟨Z1833,Z5659,Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u118 118),Z6811,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4093 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5142 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z5765,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2875,(R (R Z7007 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z574 76),Z4484,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1390,Z5269,Z1390,Z1390⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5850 u48 48) u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7409 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4912 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1714,(R (R (R Z5383 u48 48) u90 90) u112 112),Z1714,Z1714⟩,⟨Z2325,Z6418,Z2325,Z2325⟩,⟨Z3472,Z7698,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R Z7749 u28 28),(R u1 Z15 1)⟩,⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z4935,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1753,(R Z5415 u90 90),Z1753,Z1753⟩,⟨Z2413,Z6626,Z2413,Z2413⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3801,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z968 u84 84),Z5046,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R (R Z5689 u48 48) u112 112),Z1879,Z1879⟩,⟨Z2732,Z6852,Z2732,Z2732⟩⟩,⟨⟨(R u1 Z389 1),(R Z4190 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1189,(R Z5167 u84 84),Z1189,Z1189⟩,⟨Z2030,(R (R Z5789 u48 48) u112 112),Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7106,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4594 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,(R (R Z5294 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨Z3319,Z7518,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7799,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4956,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z5472,Z1773,Z1773⟩,⟨(R Z2452 u112 112),Z6723,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z294,Z3854,Z294,Z294⟩,⟨(R u93 Z1060 93),(R Z5069 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1921,Z5715,Z1921,Z1921⟩,⟨Z2825,(R (R Z6881 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z460,(R Z4268 u90 90),Z460,Z460⟩,⟨(R u57 Z1239 57),(R Z5188 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2079,(R (R Z5818 u48 48) u112 112),Z2079,Z2079⟩,⟨(R u57 Z3019 57),(R (R Z7213 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4653 u48 48) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1592 93),(R Z5319 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2240,Z6086,Z2240,Z2240⟩,⟨Z3372,Z7584,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R (R Z7840 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z878,Z5000,Z878,Z878⟩,⟨Z1815,Z5496,Z1815,Z1815⟩,⟨(R u121 Z2550 121),(R Z6783 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3885,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1099 u54 54),(R (R (R Z5095 u48 48) u84 84) u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1957,Z5744,Z1957,Z1957⟩,⟨Z2859,(R (R Z6957 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z519,Z4321,Z519,Z519⟩,⟨(R Z1365 u28 28),(R Z5206 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2123 121),(R (R Z5838 u48 48) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3057 121),Z7294,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z696,Z4708,Z696,Z696⟩,⟨(R u1 Z1672 1),(R Z5362 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u76 Z2284 76),Z6294,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3424,Z7636,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨Z922,Z5023,Z922,Z922⟩,⟨Z1846,(R (R Z5665 u48 48) u112 112),Z1846,Z1846⟩,⟨(R Z2634 u52 52),Z6818,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4098,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5146 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R Z5770 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,(R (R Z7020 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z578 76),Z4506,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5274,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2180,Z5854,Z2180,Z2180⟩,⟨(R u126 Z3205 126),(R (R Z7442 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4917 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5389 u90 90),Z1723,Z1723⟩,⟨Z2334,(R (R Z6442 u52 52) u116 116),Z2334,Z2334⟩,⟨Z3501,Z7713,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u96 (R u76 Z790 76) 96),(R Z4941 u90 90),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1757,(R (R Z5447 u48 48) u112 112),Z1757,Z1757⟩,⟨Z2427,(R (R Z6666 u52 52) u116 116),Z2427,Z2427⟩⟩,⟨⟨Z268,Z3808,Z268,Z268⟩,⟨Z976,Z5051,Z976,Z976⟩,⟨Z1898,Z5696,Z1898,Z1898⟩,⟨(R (R Z2743 u54 54) u61 61),Z6857,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4228 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1205,Z1205⟩,⟨(R Z2052 u48 48),(R (R Z5796 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2953 121),(R Z7132 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4608,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1578 u32 32),Z5300,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R Z7813 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4962,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5479,Z1790,Z1790⟩,⟨(R u57 Z2512 57),Z6744,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,(R (R Z5076 u84 84) u90 90),Z1072,Z1072⟩,⟨Z1925,(R (R Z5725 u48 48) u112 112),Z1925,Z1925⟩,⟨Z2831,(R (R Z6899 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z470 76),(R Z4275 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5192 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2083,(R (R Z5822 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R Z7254 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z654,(R (R Z4658 u48 48) u112 112),Z654,Z654⟩,⟨Z1598,(R Z5324 u90 90),Z1598,Z1598⟩,⟨Z2245,(R Z6130 u28 28),Z2245,Z2245⟩,⟨Z3378,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R (R Z7848 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z897,Z5008,Z897,Z897⟩,⟨Z1819,Z5505,Z1819,Z1819⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6791 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4058 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5128 u84 84),Z1114,Z1114⟩,⟨Z1965,Z5750,Z1965,Z1965⟩,⟨Z2864,(R Z6982 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z526 76),Z4339,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1375,Z5221,Z1375,Z1375⟩,⟨Z2131,(R (R Z5842 u48 48) u112 112),Z2131,Z2131⟩,⟨Z3069,(R Z7355 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R Z703 u94 94),Z4724,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5368 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2306,(R Z6362 u28 28),Z2306,Z2306⟩,⟨Z3430,Z7668,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z932,Z5028,Z932,Z932⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,⟨Z2655,Z6831,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z361 71),Z4111,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z5774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,(R (R Z7051 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z582 76),Z4543,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1484 93),Z5279,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2187,Z5861,Z2187,Z2187⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7472 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4921 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,(R Z5395 u90 90),Z1734,Z1734⟩,⟨(R Z2344 u125 125),Z6506,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3512,Z7723,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u96 (R u76 Z801 76) 96),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1761,Z5452,Z1761,Z1761⟩,⟨Z2441,(R (R Z6694 u52 52) u116 116),Z2441,Z2441⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨Z1023,Z5055,Z1023,Z1023⟩,⟨Z1903,Z5701,Z1903,Z1903⟩,⟨Z2758,Z6864,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),Z4243,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R (R Z5177 u48 48) u84 84) u112 112),Z1212,Z1212⟩,⟨Z2059,(R (R Z5800 u48 48) u112 112),Z2059,Z2059⟩,⟨(R u121 Z2961 121),Z7148,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4627,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5304,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2232,(R (R Z6022 u52 52) u116 116),Z2232,Z2232⟩,⟨Z3339,(R (R Z7550 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7823,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4991,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z5486,Z1794,Z1794⟩,⟨(R u57 Z2522 57),(R (R Z6762 u52 52) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R Z5080 u84 84) u90 90),Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5733 u48 48) u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,(R Z6922 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u30 Z1305 30),(R Z5198 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2095 57),Z5826,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R (R Z7270 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4666 u48 48) u112 112),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1649 96),(R Z5353 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2270,(R (R Z6162 u52 52) u116 116),Z2270,Z2270⟩,⟨Z3385,(R (R Z7616 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z5014 u48 48) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z5653,Z1825,Z1825⟩,⟨Z2596,(R (R Z6804 u52 52) u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z333 71),Z4076,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5137 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z1974 u118 118),Z5759,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2869,(R Z6993 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z535,Z4355,Z535,Z535⟩,⟨Z1381,Z5257,Z1381,Z1381⟩,⟨Z2151,(R (R Z5846 u48 48) u112 112),Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7381 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4906 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5377 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6386,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,(R (R Z7683 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3780,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z941,(R (R Z5036 u48 48) u112 112),Z941,Z941⟩,⟨Z1862,Z5679,Z1862,Z1862⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z365 71),(R Z4145 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5779,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7058 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4562 u48 48) u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5284,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2196,Z5865,Z2196,Z2196⟩,⟨Z3256,(R Z7491 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z748 71),Z4927,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R (R (R Z5400 u48 48) u90 90) u112 112),Z1741,Z1741⟩,⟨(R u126 Z2380 126),(R Z6542 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R Z7738 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R Z7744 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z779 u12 12) u32 32),Z4932,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1750,(R Z5407 u90 90),Z1750,Z1750⟩,⟨(R u126 Z2394 126),Z6610,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5041 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1869 u116 116),Z5686,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2664 u116 116),(R Z6845 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4175 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5163 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z5786,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R Z7085 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4579,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5290,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2212,Z5872,Z2212,Z2212⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7510 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7789 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z4950 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,(R (R Z5466 u48 48) u112 112),Z1767,Z1767⟩,⟨(R Z2449 u112 112),Z6718,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z291,Z3835,Z291,Z291⟩,⟨(R u93 Z1054 93),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1914,(R (R Z5710 u48 48) u112 112),Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),Z6874,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z440,(R Z4255 u90 90),Z440,Z440⟩,⟨(R u96 Z1228 96),(R Z5183 u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2075,Z5812,Z2075,Z2075⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7168 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4650 u48 48) u112 112),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u96 Z1589 96),(R Z5315 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2237,Z6070,Z2237,Z2237⟩,⟨Z3355,(R (R Z7576 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R (R Z7835 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z873,Z4997,Z873,Z873⟩,⟨Z1808,(R (R Z5491 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u121 Z2544 121),Z6780,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3882,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R (R Z5086 u84 84) u90 90),Z1088,Z1088⟩,⟨Z1952,Z5740,Z1952,Z1952⟩,⟨Z2856,(R Z6936 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R Z515 u12 12),(R Z4303 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1362 u28 28),(R Z5203 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2117 121),Z5835,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R (R Z7288 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z687,Z4683,Z687,Z687⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5358 u90 90),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u76 Z2278 76),Z6266,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3413,(R (R Z7628 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z918,Z5019,Z918,Z918⟩,⟨Z1836,Z5660,Z1836,Z1836⟩,⟨Z2613,Z6812,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4094 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5143 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z5766,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2876,Z7009,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4485 u48 48) u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,(R (R Z5270 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2167,(R (R Z5851 u48 48) u112 112),Z2167,Z2167⟩,⟨(R Z3120 u128 128),Z7412,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1715,(R Z5384 u90 90),Z1715,Z1715⟩,⟨Z2328,Z6426,Z2328,Z2328⟩,⟨Z3475,(R (R Z7703 u52 52) u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z7750 u28 28),(R u1 Z16 1)⟩,⟨(R (R (R Z784 u12 12) u32 32) u48 48),Z4936,(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨Z1754,(R Z5416 u90 90),Z1754,Z1754⟩,⟨Z2418,Z6634,Z2418,Z2418⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3803,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,Z5047,Z969,Z969⟩,⟨Z1893,(R (R Z5690 u48 48) u112 112),Z1893,Z1893⟩,⟨Z2735,Z6853,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),(R Z4191 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R Z5168 u84 84),Z1195,Z1195⟩,⟨Z2033,Z5790,Z2033,Z2033⟩,⟨(R u121 Z2949 121),(R (R Z7116 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4595 u48 48) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1571,(R (R Z5295 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2222,Z5986,Z2222,Z2222⟩,⟨Z3321,(R (R Z7520 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R (R Z7801 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R Z4959 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5473,Z1787,Z1787⟩,⟨Z2453,Z6726,Z2453,Z2453⟩⟩,⟨⟨Z295,Z3858,Z295,Z295⟩,⟨Z1062,(R Z5070 u84 84),Z1062,Z1062⟩,⟨Z1922,Z5716,Z1922,Z1922⟩,⟨Z2826,(R (R Z6883 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R Z461 u12 12),(R Z4271 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5189 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2080 u112 112),(R (R Z5819 u48 48) u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3020 57),(R (R Z7225 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z647,(R (R Z4654 u48 48) u112 112),Z647,Z647⟩,⟨(R u93 Z1594 93),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2241,(R (R Z6094 u52 52) u116 116),Z2241,Z2241⟩,⟨Z3373,(R (R Z7586 u52 52) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R (R Z7842 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z879,Z5001,Z879,Z879⟩,⟨Z1816,Z5498,Z1816,Z1816⟩,⟨(R u121 Z2551 121),Z6784,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3899,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5097 u84 84),Z1103,Z1103⟩,⟨Z1959,Z5746,Z1959,Z1959⟩,⟨Z2860,(R (R Z6969 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z522 76),Z4323,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1366 u28 28),(R Z5207 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2125 121),(R (R Z5839 u48 48) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),(R Z7297 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4711,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5363 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u76 Z2288 76),Z6318,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3425,(R (R Z7641 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3739,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z924,Z5025,Z924,Z924⟩,⟨Z1848,Z5667,Z1848,Z1848⟩,⟨(R Z2635 u52 52),Z6823,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5147 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R (R Z5771 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7025 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4526 u48 48) u112 112),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u96 Z1427 96),Z5275,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2183,Z5856,Z2183,Z2183⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R (R Z7451 u28 28) u52 52) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4918 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1724,Z1724⟩,⟨Z2336,Z6462,Z2336,Z2336⟩,⟨Z3503,(R (R Z7716 u52 52) u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R Z4942 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1758,Z5449,Z1758,Z1758⟩,⟨Z2438,Z6674,Z2438,Z2438⟩⟩,⟨⟨Z269,Z3821,Z269,Z269⟩,⟨Z982,Z5052,Z982,Z982⟩,⟨Z1899,Z5697,Z1899,Z1899⟩,⟨(R (R Z2744 u54 54) u61 61),Z6858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4236,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),(R (R (R Z5174 u48 48) u84 84) u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2053,(R (R Z5797 u48 48) u112 112),Z2053,Z2053⟩,⟨(R u121 Z2955 121),(R Z7133 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R (R Z4622 u48 48) u112 112),Z599,Z599⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5301,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2226,Z6006,Z2226,Z2226⟩,⟨Z3333,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7815 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4963,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5480,Z1791,Z1791⟩,⟨(R u57 Z2515 57),(R (R Z6746 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z5077 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1928,Z5726,Z1928,Z1928⟩,⟨Z2832,(R (R Z6915 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z473,(R Z4279 u90 90),Z473,Z473⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5193 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2086 57),Z5823,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4659 u48 48) u112 112),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 Z1637 96),(R Z5325 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2250,Z6138,Z2250,Z2250⟩,⟨Z3380,(R (R Z7603 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R (R Z7849 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z909,Z5009,Z909,Z909⟩,⟨Z1820,Z5506,Z1820,Z1820⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6795,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4059 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5131 u48 48) u84 84) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1968,Z5751,Z1968,Z1968⟩,⟨Z2865,Z6984,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4342 u48 48) u112 112),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1376,Z5249,Z1376,Z1376⟩,⟨Z2136,(R (R Z5843 u48 48) u112 112),Z2136,Z2136⟩,⟨Z3071,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z704 u94 94),Z4732,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5370 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2310,Z6366,Z2310,Z2310⟩,⟨Z3441,(R (R Z7671 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3775,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z935,(R (R Z5029 u48 48) u112 112),Z935,Z935⟩,⟨Z1855,Z5671,Z1855,Z1855⟩,⟨Z2656,Z6833,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z362 71),Z4114,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5151 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z5775,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7054,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),Z4548,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1485 93),Z5280,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2188,Z5862,Z2188,Z2188⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7481 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4922,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R (R (R Z5397 u48 48) u90 90) u112 112),Z1735,Z1735⟩,⟨(R Z2345 u125 125),Z6514,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3515,(R (R Z7725 u52 52) u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3606,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z811,(R Z4946 u90 90),Z811,Z811⟩,⟨Z1762,Z5453,Z1762,Z1762⟩,⟨Z2443,(R (R Z6702 u52 52) u116 116),Z2443,Z2443⟩⟩,⟨⟨Z287,Z3828,Z287,Z287⟩,⟨(R Z1044 u29 29),(R (R Z5057 u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1905,Z5702,Z1905,Z1905⟩,⟨Z2761,Z6865,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1217 96),(R Z5179 u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2062,(R (R Z5801 u48 48) u112 112),Z2062,Z2062⟩,⟨(R u121 Z2962 121),(R (R Z7150 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,Z4635,Z629,Z629⟩,⟨(R u96 Z1584 96),Z5307,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2233,Z6038,Z2233,Z2233⟩,⟨Z3341,(R (R Z7555 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R (R Z7825 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z859,Z4992,Z859,Z859⟩,⟨Z1796,Z5487,Z1796,Z1796⟩,⟨(R u121 Z2535 121),Z6764,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1081 30),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5734 u48 48) u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2852,Z6925,Z2852,Z2852⟩⟩,⟨⟨Z484,(R (R (R Z4287 u48 48) u90 90) u112 112),Z484,Z484⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5199 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2100 57),Z5829,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),Z7273,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4667 u48 48) u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5354 u90 90),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2271,Z6202,Z2271,Z2271⟩,⟨Z3386,Z7619,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),Z5015,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,Z5654,Z1827,Z1827⟩,⟨(R (R Z2607 u116 116) u118 118),Z6807,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5138 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z1975 u118 118),(R (R Z5761 u48 48) u112 112),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2872,(R Z6995 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z538,Z4364,Z538,Z538⟩,⟨Z1384,(R (R Z5261 u48 48) u112 112),Z1384,Z1384⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5847 u48 48) u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7393 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4909 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5378 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6390,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,(R Z7692 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z194,Z3782,Z194,Z194⟩,⟨Z943,(R (R Z5037 u48 48) u112 112),Z943,Z943⟩,⟨(R Z1865 u116 116),(R (R Z5680 u48 48) u112 112),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2660 u116 116),(R Z6841 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4147 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5156 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z5780,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z7066 u52 52) u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4563 u48 48) u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5285 u48 48) u112 112),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2198,Z5866,Z2198,Z2198⟩,⟨Z3257,Z7494,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z749 71),Z4928,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R (R (R Z5401 u48 48) u90 90) u112 112),Z1743,Z1743⟩,⟨(R u126 Z2382 126),(R Z6554 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37013 ok37013)
