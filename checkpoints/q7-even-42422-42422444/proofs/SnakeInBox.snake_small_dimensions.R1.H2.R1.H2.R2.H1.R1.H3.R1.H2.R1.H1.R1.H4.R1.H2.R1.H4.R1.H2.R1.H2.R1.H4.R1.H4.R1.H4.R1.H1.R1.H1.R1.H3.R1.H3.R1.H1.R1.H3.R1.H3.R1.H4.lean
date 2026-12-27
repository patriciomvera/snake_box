import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s28268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 1008911880117485712) (lf 8412580087702768582708) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 175926223028272) (lf 7305586267904576503816) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 1071950177185234986) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 221195) (lf 94567060308012) (lf 221195) (lf 221195)) (node (lf 1515697) (lf 123158187999296) (lf 1515697) (lf 1515697)) (node (lf 1477229061658427400) (lf 6051198665889813790732) (lf 1477229061658427400) (lf 1477229061658427400)) (lf 1657386792661942320)) (node (node (lf 5570224147) (lf 1053965465221333003) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 128658162139236) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 765693306419363860) (lf 14430134419) (lf 14430134419)) (lf 1720444884563509310)) (node (node (lf 10268876937) (lf 125354795368476) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925158) (lf 1103472078591655956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 7674593216869081333786) (lf 123710025195679) (lf 123710025195679)) (lf 3260711))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 8412679166894570913844) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570601027) (lf 7305649318299359805448) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098570) (lf 1071953475720118320) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 774698310208405636) (lf 100060658843659) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 9150666030031676768320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 7453160222693544607756) (lf 44535388921869) (lf 44535388921869)) (lf 2007251)) (node (node (lf 29138736029701) (lf 10201169944) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953460881) (lf 8855446079352376918102) (lf 12953460881) (lf 12953460881)) (node (lf 135804116066455) (lf 7674755343157132083220) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 1103490772168654896) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345490641) (lf 1071941381092212762) (lf 141302345490641) (lf 141302345490641)) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 1116992771199696950) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512599404548) (lf 7674611221371986198536) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177963) (lf 114361558040656) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302667) (lf 123151745384459) (lf 1302667) (lf 1302667)) (node (lf 6936768500368374268044) (lf 1080983764853276748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 936849886958714892) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 1237015) (lf 1008889887871205400) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 1117012562812010586) (lf 1466531) (lf 1466531)) (node (lf 8120901657) (lf 6272640665065582018582) (lf 8120901657) (lf 8120901657)) (lf 3244303)) (node (node (lf 6375596059) (lf 1008900880974053420) (lf 6375596059) (lf 6375596059)) (node (lf 12013887643) (lf 1103512763877933126) (lf 12013887643) (lf 12013887643)) (node (lf 15369789603) (lf 7231916401692590342182) (lf 15369789603) (lf 15369789603)) (lf 3473729))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 8634058111277509328950) (lf 127005875298467) (lf 127005875298467)) (node (lf 963883583311200390) (lf 7305793433487435923464) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110620845065368920025317422) (lf 1071964470836396100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219409) (lf 16107266160) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (node (lf 7584096337) (lf 7453160227091591118868) (lf 7584096337) (lf 7584096337)) (lf 25233924214)) (node (node (lf 7895918115861830975622) (lf 819740902544556060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 1103466580228128776) (lf 1499191) (lf 1499191)) (node (lf 745549) (lf 101165136805910) (lf 745549) (lf 745549)) (lf 3162395)) (node (node (lf 15100797081) (lf 8634058105779951190060) (lf 15100797081) (lf 15100797081)) (node (lf 1564735) (lf 6272559592575707807752) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8781532975879558823974) (lf 1892455) (lf 1892455)) (lf 3359063)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1008905279020564532) (lf 2886000675) (lf 2886000675)) (node (lf 12953575613) (lf 8191029983444245594120) (lf 12953575613) (lf 12953575613)) (node (lf 16175128805) (lf 999900284157935664) (lf 16175128805) (lf 16175128805))) (node (node (lf 1269899) (lf 963864887317676076) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 828743704692031500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507057660081)) (node (node (lf 12013707411) (lf 1080989262411497483) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 128658296356966) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 7674638249566820237332) (lf 52232775721031) (lf 52232775721031)) (lf 17249018049)) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1103489670777962516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099679) (lf 7674611231267590848538) (lf 122610245099679) (lf 122610245099679)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 8855419039062914973748) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 6494001586253917896712) (lf 13624713411) (lf 13624713411)) (node (lf 131407546245347) (lf 104465953390654) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 15033172044) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 6272586616372495335436) (lf 5436448781) (lf 5436448781)) (lf 2023603)) (node (node (lf 99516071190675) (lf 123155503644696) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 9150639020528540401750) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108003719927611542) (lf 936830092259754004) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178761)) (node (node (lf 1279038238836817932) (lf 819749695282135084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136901614280857) (lf 134703731900490) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752589668560) (lf 101166076330020) (lf 140752589668560) (lf 140752589668560)) (lf 3473717))) (node (node (node (lf 9463472261) (lf 117656804573195) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 7453277314084833198088) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177901) (lf 130854232637528) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 131948912148491) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 1053965465221333068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 7453376395475658784780) (lf 16040730831) (lf 16040730831)) (lf 7986798679)) (node (node (lf 84022336846697872777953286) (lf 8855473066865280729112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 1117015861346893920) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586635) (lf 7674593214670058078230) (lf 6107586635) (lf 6107586635)) (lf 3178773)) (node (node (lf 1302683) (lf 119858310889516) (lf 1302683) (lf 1302683)) (node (lf 103366039781530) (lf 5460866824533992112136) (lf 103366039781530) (lf 103366039781530)) (node (lf 15772442819) (lf 855785095410728998) (lf 15772442819) (lf 15772442819)) (lf 3293509))) (node (node (node (lf 1122439) (lf 85767007469579) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 8855464076158700388406) (lf 1368229) (lf 1368229)) (node (lf 8486466157489704943750) (lf 7674737322161552801800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090799) (lf 999907975236354118) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 981902375571374166) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751184) (lf 6051225691885624573972) (lf 123159329751184) (lf 123159329751184)) (lf 17249018041)) (node (node (lf 1253401) (lf 864776898818342940) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 134702523547656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 630813) (lf 7674737329858134196246) (lf 630813) (lf 630813)) (lf 3293467)) (node (node (lf 12953297041) (lf 8634103141776224976940) (lf 12953297041) (lf 12953297041)) (node (lf 69823350956079) (lf 7305577260705321746440) (lf 69823350956079) (lf 69823350956079)) (node (lf 65427854647335) (lf 8191246172719034187814) (lf 65427854647335) (lf 65427854647335)) (lf 3342687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 119858847760436) (lf 15235063971) (lf 15235063971)) (node (lf 17248559295) (lf 6272586614173472079880) (lf 17248559295) (lf 17248559295)) (node (lf 1974503) (lf 882802289893998640) (lf 1974503) (lf 1974503))) (node (node (lf 80999653353768227677749252) (lf 1053936877918584843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736874783047434250) (lf 8412697187890150195264) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314768067) (lf 7453151215494289850380) (lf 129207314768067) (lf 129207314768067)) (lf 9445818464107209818288)) (node (node (lf 14161207443) (lf 128651317035019) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 131957099724906) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 936849887495585812) (lf 52232641372183) (lf 52232641372183)) (lf 1157561459784024256)) (node (node (lf 10404368998033136959498) (lf 8486484144393913319452) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614297269) (lf 1103489671851704356) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008928926708908190) (lf 792718202718519322) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375405))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 105565330604086) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 7453232278088559411208) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962027) (lf 107764488273988) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 105558217064459) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 16107044940) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465223) (lf 8781343810401557757964) (lf 5436465223) (lf 5436465223)) (lf 1108019663920054450)) (node (node (lf 99516071190661) (lf 131951596797976) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 8634085152666482901082) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 6272586621870053474326) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 86322065875085) (lf 8633895976193365557292) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622809) (lf 1103490773510832196) (lf 16711622809) (lf 16711622809)) (node (lf 6778806339) (lf 882795692824231972) (lf 6778806339) (lf 6778806339)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 131953610063926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6912794691) (lf 891813890416492552) (lf 6912794691) (lf 6912794691)) (node (lf 62129856929895) (lf 8191246185913173721150) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 14630469643) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 1117019159478976588) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 5682272796012252938260) (lf 14966972615) (lf 14966972615)) (lf 16712130775)) (node (node (lf 84023517546408279781031942) (lf 8043555121041219354652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 9150666050922397696102) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 7674611229068567592982) (lf 122610245066907) (lf 122610245066907)) (lf 3293461)) (node (node (lf 10671579287) (lf 128654404042796) (lf 10671579287) (lf 10671579287)) (node (lf 1548461) (lf 6493884492663606050824) (lf 1548461) (lf 1548461)) (node (lf 195719848542276) (lf 936849888703545382) (lf 195719848542276) (lf 195719848542276)) (lf 3293511))) (node (node (node (lf 1122313) (lf 963856091224653852) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 9150666024534118629430) (lf 1515687) (lf 1515687)) (node (lf 5973352519) (lf 7674755336560062316552) (lf 5973352519) (lf 5973352519)) (lf 1080995317913796782)) (node (node (lf 1712273) (lf 1080981567373705302) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 14630764634) (lf 12819226791) (lf 12819226791)) (node (lf 131956429430928) (lf 693635712381304852) (lf 131956429430928) (lf 131956429430928)) (lf 2105533)) (node (node (lf 48929945329673) (lf 1035913683047907356) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 1103496267042521096) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701911) (lf 936831191771381782) (lf 69825498701911) (lf 69825498701911)) (lf 3522845)) (node (node (lf 15100747921) (lf 1116987274044571692) (lf 15100747921) (lf 15100747921)) (node (lf 11732696719070564040734) (lf 8781316786604770230280) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007335) (lf 1071947978161979430) (lf 15504007335) (lf 15504007335)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 128654940913716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545776) (lf 7453178234893030866952) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2040049) (lf 7674755358550294872112) (lf 2040049) (lf 2040049))) (node (node (lf 95118293082253) (lf 12080021515) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772000427) (lf 8855464081656258527296) (lf 15772000427) (lf 15772000427)) (node (lf 1053962173196812426) (lf 8781316788803793485836) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 679987)) (node (node (lf 1220629) (lf 8043555118842196099096) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 16107159664) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 7674728321559367811092) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 120407060603027) (lf 8634085118581622439964) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 1103490771497566246) (lf 12416639129) (lf 12416639129)) (node (lf 6510338137) (lf 891797394520850458) (lf 6510338137) (lf 6510338137)) (lf 3522861))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 12214435894) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 8781397851398063046664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071986469458690218) (lf 108863999901766) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187975) (lf 1116998269764829248) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 1053959967663112268) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 828759097855049740) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 810733705035423890) (lf 8412679151501408124952) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12148170899) (lf 8855464095949909688410) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 8781343815899115896854) (lf 66526426882073) (lf 66526426882073)) (lf 3260685)) (node (node (lf 846763051944411276) (lf 8855301941074556616748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819341467) (lf 1103512763743715396) (lf 12819341467) (lf 12819341467)) (node (lf 7181459523) (lf 828755801064947750) (lf 7181459523) (lf 7181459523)) (lf 3309887))) (node (node (node (lf 13221666949) (lf 1026904284635267083) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 8486466144289054965814) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 1071957875511640072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 8191246189211708604484) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473613) (lf 15301640203) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 125358687682646) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 6493929535256949604372) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 118208171548823) (lf 8412526031313100505116) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 1117024657439916144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122060489244826) (lf 792716003695263766) (lf 122060489244826) (lf 122060489244826)) (lf 3277079)) (node (node (lf 14966579351) (lf 8043744281021662281772) (lf 14966579351) (lf 14966579351)) (node (lf 12953559197) (lf 8781280757807751200776) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 7305793449980110340134) (lf 15906676933) (lf 15906676933)) (lf 3195211))) (node (node (node (lf 10268844169) (lf 1080949679992307723) (lf 10268844169) (lf 10268844169)) (node (lf 12416491657) (lf 1080969471202000960) (lf 12416491657) (lf 12416491657)) (node (lf 5436383241) (lf 999873890375893000) (lf 5436383241) (lf 5436383241)) (lf 1974385)) (node (node (lf 1812111379) (lf 1080983764853276683) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 828753600833699860) (lf 5839151123) (lf 5839151123)) (lf 140753864851644)) (node (node (lf 84122774184073) (lf 85770363306012) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 1103463281961631756) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658228184424395685918) (lf 6272640667264605274138) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309861)) (node (node (lf 1008893188419813520) (lf 8412535051706494795828) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12819292335) (lf 6272568599774962565128) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 101166478983210) (lf 15503777959) (lf 15503777959)) (lf 3539301))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 12080218164) (lf 1335331) (lf 1335331)) (node (lf 21475369022) (lf 7453160220494521352200) (lf 21475369022) (lf 21475369022)) (node (lf 135805726941351) (lf 891813893100847152) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 94563100622859) (lf 352267) (lf 352267)) (node (lf 1450121) (lf 125357211287616) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 6124985642184786214924) (lf 1663051) (lf 1663051)) (lf 202317723467824)) (node (node (lf 5570256915) (lf 1117015861950873696) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672337) (lf 131956697071716) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 8781415872393642328084) (lf 14698569923) (lf 14698569923)) (lf 1720444884026638398)) (node (node (lf 12416393365) (lf 126454307012636) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 1103473178103300116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162959) (lf 747682206444732442) (lf 123710025162959) (lf 123710025162959)) (lf 3309863))) (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 963869284760207412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 7453223270889304653832) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 882809992917844030) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 774704907479523466) (lf 12214255627) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1417261) (lf 1116998269160849472) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 675616915825278988) (lf 42336231399437) (lf 42336231399437)) (lf 2007219)) (node (node (lf 29139004465157) (lf 1035911484024651800) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174817457) (lf 9150593984532266614870) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553951430) (lf 909808494495481876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3514795)) (node (node (lf 15944730714125) (lf 98967589650476) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 134701986283568) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321425) (lf 828753601907441700) (lf 15101321425) (lf 15101321425)) (lf 3375413))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 100064014467126) (lf 125905692565637) (lf 125905692565637)) (node (lf 15302435010) (lf 765686709349597192) (lf 15302435010) (lf 15302435010)) (node (lf 15906726117) (lf 999913478834339920) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433739) (lf 125351037075467) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 1117012562409111628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 101164465717260) (lf 14027448523) (lf 14027448523)) (lf 8523800679)) (node (node (lf 30238247673875) (lf 8855464059666025971736) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466515) (lf 8855473106447699329120) (lf 1466515) (lf 1466515)) (node (lf 12691900407449987498008) (lf 6494001593950499291158) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260687)) (node (node (lf 4228112407) (lf 1116987273641558060) (lf 4228112407) (lf 4228112407)) (node (lf 104466222563498) (lf 134704133767248) (lf 104466222563498) (lf 104466222563498)) (node (lf 15772475619) (lf 7674638259462424887334) (lf 15772475619) (lf 15772475619)) (lf 3522881))) (node (node (node (lf 188423) (lf 810733698323546123) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 8855419040162426601526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 7674728314962298044424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110621361574202983892762670) (lf 936857580050448454) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9731940489) (lf 16644104312) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 14362329174) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 7674521155976508391444) (lf 132506252353743) (lf 132506252353743)) (lf 206716307161176)) (node (node (lf 7896026202252887867526) (lf 105563585773596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 1103472077786349576) (lf 30239992635415) (lf 30239992635415)) (node (lf 745501) (lf 7305793441184017317910) (lf 745501) (lf 745501)) (lf 3195163)) (node (node (lf 15101075615) (lf 8855419034664868462636) (lf 15101075615) (lf 15101075615)) (node (lf 35738356211759) (lf 6493920521460625080328) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808365607) (lf 7453376409769309945894) (lf 61029808365607) (lf 61029808365607)) (lf 3342681)))) (node (node (node (node (lf 548875) (lf 3539307) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 1026919677798481972) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 8781325793804024987656) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711999717) (lf 1071957878195994672) (lf 16711999717) (lf 16711999717))) (node (node (lf 1400971) (lf 981879282806915079) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 136352327729216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99740291233317385788735498) (lf 7010429357724455305228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17248952529)) (node (node (lf 14161191059) (lf 125352782102539) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 131956831289446) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775720983) (lf 792714904183635988) (lf 52232775720983) (lf 52232775720983)) (lf 17248952545)) (node (node (lf 10404098780955983101962) (lf 10470015004) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288719541) (lf 134702523662358) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008928926708973774) (lf 765696604954247194) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 8855464075059188760628) (lf 15369281699) (lf 15369281699)) (node (lf 14161584323) (lf 828753600028393480) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245291) (lf 1071961177267748926) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647185) (lf 1026920777309929483) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 15301640268) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 6493947545257412608012) (lf 5167947789) (lf 5167947789)) (lf 1859795)) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 1080981566769725526) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 8781587009179482718228) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211529)) (node (node (lf 10537361557) (lf 100067101294636) (lf 10537361557) (lf 10537361557)) (node (lf 12953526425) (lf 134704134553680) (lf 12953526425) (lf 12953526425)) (node (lf 1859683) (lf 999900283352629284) (lf 1859683) (lf 1859683)) (lf 3522869))) (node (node (node (lf 10000343173) (lf 774702701744422923) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (node (lf 125357547602052) (lf 792708307113869320) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676909) (lf 7305793463174249873470) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 8456339467) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488437388) (lf 1080987063388209228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 891789697939456012) (lf 13893198023) (lf 13893198023)) (lf 7986798647)) (node (node (lf 84023517438318590189256710) (lf 1035911485635477528) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856916) (lf 1035953267077333092) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107521051) (lf 747680007421476886) (lf 6107521051) (lf 6107521051)) (lf 3195157)) (node (node (lf 1302679) (lf 123156845821996) (lf 1302679) (lf 1302679)) (node (lf 104465551409306) (lf 5534653800828964536328) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772442787) (lf 882806693175001126) (lf 15772442787) (lf 15772442787)) (lf 3211591))) (node (node (node (lf 1237127) (lf 10469212167) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 1026920779055136822) (lf 12416589991) (lf 12416589991)) (node (lf 5436399685) (lf 891787498916200456) (lf 5436399685) (lf 5436399685)) (node (lf 131407411994831) (lf 1071965570348023878) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187977) (lf 981902372551442443) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (node (lf 131955422773392) (lf 6272586620770541846548) (lf 131955422773392) (lf 131955422773392)) (lf 1153058410315284664)) (node (node (lf 13745439023113) (lf 10469605404) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 1103486371437723656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 891795195497594902) (lf 1826911) (lf 1826911)) (lf 3326235)) (node (node (lf 15100780689) (lf 9150620983040286703660) (lf 15100780689) (lf 15100780689)) (node (lf 69823350956063) (lf 7453151213295266594824) (lf 69823350956063) (lf 69823350956063)) (node (lf 13208400242012121219142) (lf 7674755353052736733222) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (node (lf 12953559225) (lf 6493947543058389352456) (lf 12953559225) (lf 12953559225)) (node (lf 2040039) (lf 7674737344151785357360) (lf 2040039) (lf 2040039))) (node (node (lf 81000833945388945089052676) (lf 1080958476085461003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 8634058116775067467840) (lf 11745468587) (lf 11745468587)) (node (lf 981897982089117834) (lf 7674512144379207122956) (lf 981897982089117834) (lf 981897982089117834)) (lf 974947)) (node (node (lf 12013756563) (lf 85772107743256) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 136355146301546) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 101165002588180) (lf 65426780905495) (lf 65426780905495)) (lf 3162371)) (node (node (lf 10671595675) (lf 8855419025868775440412) (lf 10671595675) (lf 10671595675)) (node (lf 12953526455) (lf 134701180977188) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926440472734) (lf 909828290133966874) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 7896071254737473241142) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 7674593206973476683784) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 999906881764573252) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 12885426183) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 16643981388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 828753600296828940) (lf 6376005711) (lf 6376005711)) (lf 2040053)) (node (node (lf 99516339626117) (lf 136349643374616) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 8855446081551400173658) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 6493947550754970746902) (lf 53332287348761) (lf 53332287348761)) (lf 3178765)) (node (node (lf 10537312397) (lf 9150404810258172526636) (lf 10537312397) (lf 10537312397)) (node (lf 9150449853405433594008) (lf 1103496271069052996) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7181492323) (lf 7674737337554715590692) (lf 7181492323) (lf 7181492323)) (lf 3522871))) (node (node (node (lf 11074117765) (lf 963853892201398296) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912860231) (lf 936849886690279432) (lf 6912860231) (lf 6912860231)) (node (lf 69826572574827) (lf 936853182003937342) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 136347898544204) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 6051207677487115059220) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 100615582834835) (lf 810733699934355484) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 1117019159881777254) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245001371) (lf 765694405930991638) (lf 122610245001371) (lf 122610245001371)) (lf 3162391)) (node (node (lf 12819095707) (lf 131952938975276) (lf 12819095707) (lf 12819095707)) (node (lf 1548445) (lf 7305541231908302716936) (lf 1548445) (lf 1548445)) (node (lf 195719848542244) (lf 101166210547750) (lf 195719848542244) (lf 195719848542244)) (lf 3342663))) (node (node (node (lf 1677795333) (lf 1008892084880637963) (lf 1677795333) (lf 1677795333)) (node (lf 1368201) (lf 12885524544) (lf 1368201) (lf 1368201)) (node (lf 5436399625) (lf 909801897425715208) (lf 5436399625) (lf 5436399625)) (lf 1080995317913600174)) (node (node (lf 14027202705) (lf 1117010364392734806) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7674584206371291693076) (lf 1728595) (lf 1728595)) (lf 2007277)) (node (node (lf 1261056275853262868) (lf 1053928081825824796) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015777091751) (lf 134699301928968) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909938767) (lf 1071939182068957206) (lf 52232909938767) (lf 52232909938767)) (lf 3178789)) (node (node (lf 15101075609) (lf 100067638165556) (lf 15101075609) (lf 15101075609)) (node (lf 12953575607) (lf 5682272789415183171592) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 7674638261661448142890) (lf 16040911047) (lf 16040911047)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7674539163777948139528) (lf 1597507) (lf 1597507)) (node (lf 136355549855972) (lf 909823887658270768) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 95118293049477) (lf 963869285364187188) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452195) (lf 9150620994035402981440) (lf 11745452195) (lf 11745452195)) (node (lf 8634058124478159274122) (lf 6124994649384040972300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1666396739890462770)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686381) (lf 16644030584) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 882786896731209748) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 14698127515) (lf 8855446047466539712540) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 134701315194918) (lf 16711622839) (lf 16711622839)) (node (lf 6510338129) (lf 8781541976481743814682) (lf 6510338129) (lf 6510338129)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 981884780365316150) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 6494019600652427411464) (lf 1613893) (lf 1613893)) (node (lf 1071986469458493610) (lf 999907981276201030) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302673) (lf 622599) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1026940568519524428) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 7674638245168773726220) (lf 7449731147) (lf 7449731147)) (lf 8523817079)) (node (node (lf 810731505810817156) (lf 8634040080386325397528) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499315) (lf 8855473103149164445786) (lf 1499315) (lf 1499315)) (node (lf 8120967257) (lf 6125057705276382412822) (lf 8120967257) (lf 8120967257)) (lf 3293453)) (node (node (lf 1302559) (lf 11543347244) (lf 1302559) (lf 1302559)) (node (lf 12819259563) (lf 1103496271203270726) (lf 12819259563) (lf 12819259563)) (node (lf 15504023779) (lf 7305676356389798494246) (lf 15504023779) (lf 15504023779)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 1080947480969019403) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 8855401025763917086774) (lf 12282355879) (lf 12282355879)) (node (lf 118211393151171) (lf 7305766411889671651336) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076833871) (lf 936856480538820676) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 15435874315) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 126458199326806) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 828744804740546580) (lf 6510223437) (lf 6510223437)) (lf 1117028512710705334)) (node (node (lf 118209782161559) (lf 100066027552796) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 1103458883646619656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122060489179290) (lf 882806692101259286) (lf 122060489179290) (lf 122060489179290)) (lf 3293463)) (node (node (lf 14966841503) (lf 8634040091381441675308) (lf 14966841503) (lf 14966841503)) (node (lf 12685058221) (lf 5534689829625983565832) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 7453367402570055188518) (lf 15906676901) (lf 15906676901)) (lf 3244363))) (node (node (node (lf 684626317392527492) (lf 85770362912779) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1515685) (lf 105561572606016) (lf 1515685) (lf 1515685)) (node (lf 5973254153) (lf 1071931485487562760) (lf 5973254153) (lf 5973254153)) (lf 62129856716849)) (node (node (lf 5570207763) (lf 119855223881739) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688749) (lf 136354475212896) (lf 62125695688749) (lf 62125695688749)) (node (lf 12470404365078690807826) (lf 7305658332095684329492) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 69826438225983)) (node (node (lf 10268893321) (lf 117658213859356) (lf 10268893321) (lf 10268893321)) (node (lf 105015642742935) (lf 134702523580428) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658223678075989245982) (lf 828753601236353050) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162407)) (node (node (lf 1008911880251736216) (lf 819754096684089396) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12819292319) (lf 6493929528659879837704) (lf 12819292319) (lf 12819292319)) (node (lf 131407143526599) (lf 7674737340853250474026) (lf 131407143526599) (lf 131407143526599)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 963869282075770932) (lf 2617548835) (lf 2617548835)) (node (lf 21475369008) (lf 7674521149379438624776) (lf 21475369008) (lf 21475369008)) (node (lf 135805189808295) (lf 936849889374634032) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 11543085063) (lf 614411) (lf 614411)) (node (lf 1515657) (lf 126456722931776) (lf 1515657) (lf 1515657)) (node (lf 58829979639883) (lf 6272559594774731063308) (lf 58829979639883) (lf 58829979639883)) (lf 16175194321)) (node (node (lf 10134659219) (lf 123153758814219) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 136354743648356) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 828759098391920660) (lf 14698569875) (lf 14698569875)) (lf 17249018097)) (node (node (lf 12416393353) (lf 128653330300956) (lf 12416393353) (lf 12416393353)) (node (lf 9076626847213796245654) (lf 1103478675661520916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162911) (lf 8781397861293667696666) (lf 123710025162911) (lf 123710025162911)) (lf 3326247))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 8412697181293080428596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5570650179) (lf 738665111585325064) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545428901930) (lf 891817192172601406) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 774704907278172292) (lf 12214951990) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131685) (lf 14362001484) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 8781325796003048243212) (lf 5436448837) (lf 5436448837)) (lf 2023651)) (node (node (lf 10182728842672787832836) (lf 117657945423896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686353) (lf 8855464093750886432854) (lf 16174686353) (lf 16174686353)) (node (lf 999917328870719638) (lf 8191264177221939052564) (lf 999917328870719638) (lf 999917328870719638)) (lf 3547567)) (node (node (lf 1946378261) (lf 8043591158634331406380) (lf 1946378261) (lf 1946378261)) (node (lf 12416622745) (lf 134703329247300) (lf 12416622745) (lf 12416622745)) (node (lf 17248821471) (lf 7453277329477995986980) (lf 17248821471) (lf 17248821471)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 117659958689846) (lf 125906229436549) (lf 125906229436549)) (node (lf 13222035588) (lf 8781415865796572561416) (lf 13222035588) (lf 13222035588)) (node (lf 15906726061) (lf 1071971072872398928) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695883) (lf 128649974611979) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 119855223881804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 999900281742016524) (lf 14027448519) (lf 14027448519)) (lf 8523800663)) (node (node (lf 30238650343447) (lf 1026904286380720152) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 1035951068054077536) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 828753600967917590) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 6375596055) (lf 94566456328236) (lf 6375596055) (lf 6375596055)) (node (lf 104466222563482) (lf 134705073340504) (lf 104466222563482) (lf 104466222563482)) (node (lf 15504007363) (lf 792724799788285990) (lf 15504007363) (lf 15504007363)) (lf 3547567))) (node (node (node (lf 319495) (lf 819740897712504843) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 8486511180285328752694) (lf 11879637157) (lf 11879637157)) (node (lf 1035945575395639430) (lf 882780299661443080) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192090855) (lf 8191291226307494019142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187981) (lf 16643981323) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 675621313871790100) (lf 132506252353681) (lf 132506252353681)) (lf 25233924184)) (node (node (lf 7896026205551489900678) (lf 8486367050803601473564) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 1103473177297993736) (lf 34638307581975) (lf 34638307581975)) (node (lf 794701) (lf 882787996242837526) (lf 794701) (lf 794701)) (lf 3244315)) (node (node (lf 12953297049) (lf 9150593961442522431532) (lf 12953297049) (lf 12953297049)) (node (lf 35738356211743) (lf 828743704423596040) (lf 35738356211743) (lf 35738356211743)) (node (lf 56631493189671) (lf 7674737338654227218470) (lf 56631493189671) (lf 56631493189671)) (lf 3277151)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 98964502839348) (lf 11476967587) (lf 11476967587)) (node (lf 12953575609) (lf 6051225685288554807304) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 7305793455477668479024) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 1008900880973791243) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 12885934144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 7231790286609372577804) (lf 120410416439491) (lf 120410416439491)) (lf 16174948529)) (node (node (lf 10403111059) (lf 1117019160485757030) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 882806691967041556) (lf 48934106488855) (lf 48934106488855)) (lf 17248952513)) (node (node (lf 85232590831888008332066826) (lf 8043744272225569259548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 1103490770423824406) (lf 12416639157) (lf 12416639157)) (node (lf 8265145767599913156766) (lf 7231916395095520575514) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260715))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1026919679543509044) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235326147) (lf 7231871349203642138632) (lf 15235326147) (lf 15235326147)) (node (lf 130307900137643) (lf 891820490707484740) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385035) (lf 1080963973643681803) (lf 385035) (lf 385035)) (node (lf 11068262641749675245580) (lf 15435874380) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 7231817308207136849932) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 1117010363788755030) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1071938082557329428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913)) (node (node (lf 10537361549) (lf 8043600165833586163756) (lf 10537361549) (lf 10537361549)) (node (lf 16711688377) (lf 16443179096) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 1071957877390688292) (lf 6913040483) (lf 6913040483)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 819738698689216523) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 126456051843126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15302434948) (lf 8781442887394336833544) (lf 15302434948) (lf 15302434948)) (node (lf 1080994218402152620) (lf 7674737351848366751806) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1117015860944044108) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 8781559983183671934988) (lf 14966972619) (lf 14966972619)) (lf 7986667575)) (node (node (lf 84023517546404981246148614) (lf 774704902915325980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347742228) (lf 1080989263351119972) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 8781397859094644441110) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 1564831) (lf 125355869110316) (lf 1564831) (lf 1564831)) (node (lf 1581245) (lf 5682227753418909384712) (lf 1581245) (lf 1581245)) (node (lf 8634112179769926238370) (lf 891813892429758502) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 9150620988537844842550) (lf 1450151) (lf 1450151)) (node (lf 5973270597) (lf 8191246156226359771144) (lf 5973270597) (lf 5973270597)) (node (lf 131407411994799) (lf 999913472794493008) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940553) (lf 1008923973335646294) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 6493947549655459119124) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2105589)) (node (node (lf 48929945346069) (lf 963856087936237596) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 1103489669972656136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 8191246163922941165590) (lf 53332690034775) (lf 53332690034775)) (lf 3391773)) (node (node (lf 15101075613) (lf 1035922480751755308) (lf 15101075613) (lf 15101075613)) (node (lf 69823216672799) (lf 7674512142180183867400) (lf 69823216672799) (lf 69823216672799)) (node (lf 13208400242012121219110) (lf 909818390100131878) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 125356405981236) (lf 12013887651) (lf 12013887651)) (node (lf 12953559217) (lf 7231817306008113594376) (lf 12953559217) (lf 12953559217)) (node (lf 1974501) (lf 891809489148756016) (lf 1974501) (lf 1974501))) (node (node (lf 81000834017446539126980612) (lf 94566456066059) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 1008911878103760960) (lf 11611234467) (lf 11611234467)) (node (lf 1053955576127045770) (lf 666609716570521612) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 974899)) (node (node (lf 14161240211) (lf 774702703892070424) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 15704506474) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151174) (lf 1071957876316946452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 120407194837147) (lf 981870489130188828) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288719513) (lf 134702523793446) (lf 106115288719513) (lf 106115288719513)) (node (lf 1004422578034032798) (lf 101165405241370) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440941))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 8412580088802280210486) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 747672310840082440) (lf 14161633475) (lf 14161633475)) (node (lf 129207851638955) (lf 1071964475802632260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1032268) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 7674593209172499939340) (lf 7449747535) (lf 7449747535)) (lf 2007269)) (node (node (lf 6641530511650192507012) (lf 10201579544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 9150593986731289870426) (lf 1482931) (lf 1482931)) (node (lf 8120901719) (lf 7453178242589612261398) (lf 8120901719) (lf 8120901719)) (lf 3195149)) (node (node (lf 12684861589) (lf 105564659515436) (lf 12684861589) (lf 12684861589)) (node (lf 12819341491) (lf 134703328460868) (lf 12819341491) (lf 12819341491)) (node (lf 6913024067) (lf 891802892078989348) (lf 6913024067) (lf 6913024067)) (lf 3244351))) (node (node (node (lf 13221601413) (lf 981868290979348504) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 12214845494) (lf 11745419427) (lf 11745419427)) (node (lf 6912925767) (lf 101164197281800) (lf 6912925767) (lf 6912925767)) (node (lf 69826572574823) (lf 7674737355146901635140) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187857) (lf 15033171979) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 119861129461846) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 6124994653782087483412) (lf 16040845519) (lf 16040845519)) (lf 16577781975)) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 9150666053121420951658) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410684874907) (lf 7231916392896497319958) (lf 120410684874907) (lf 120410684874907)) (lf 3211543)) (node (node (lf 14966579355) (lf 136350985551916) (lf 14966579355) (lf 14966579355)) (node (lf 12953559221) (lf 7674476113383164837896) (lf 12953559221) (lf 12953559221)) (node (lf 1603336999258325028) (lf 999900283486847014) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457353))) (node (node (node (lf 9739988966106397196292) (lf 1026906483658555403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 963875879145537600) (lf 12416589989) (lf 12416589989)) (node (lf 5973270537) (lf 936823495189987336) (lf 5973270537) (lf 5973270537)) (lf 1080995317645164718)) (node (node (lf 1204243) (lf 1026940571136852058) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 738671708655091732) (lf 6107619411) (lf 6107619411)) (lf 2007229)) (node (node (lf 1261056275853262856) (lf 1080949679992700956) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015777091735) (lf 1103503963624030216) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 6125057707475405668378) (lf 69825364451415) (lf 69825364451415)) (lf 3195173)) (node (node (lf 15101075601) (lf 7896026217641687826484) (lf 15101075601) (lf 15101075601)) (node (lf 12953575599) (lf 6051207670890045292552) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 792726998811541546) (lf 16040911015) (lf 16040911015)) (lf 3424613)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 136351522422836) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 693629115311538184) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 936845485422542896) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 981883684142137396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 1035933475868033088) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 6272568601973985820684) (lf 44535388921925) (lf 44535388921925)) (lf 2023669)) (node (node (lf 29139004465171) (lf 100065759117336) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 8855419057754612645974) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 7674737328758622568468) (lf 122609976533143) (lf 122609976533143)) (lf 3318163)) (node (node (lf 14698111123) (lf 9150593952646429409308) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 134702523875376) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690018385) (lf 7674755346455666966554) (lf 53332690018385) (lf 53332690018385)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 1026920777310109750) (lf 15369281669) (lf 15369281669)) (node (lf 6778560579) (lf 7305676339897124077576) (lf 6778560579) (lf 6778560579)) (node (lf 1062978719843958954) (lf 1071965575314260038) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 622603) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 1035947767908483148) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 792710506137124876) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 810733704834072708) (lf 963853891597418520) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388643) (lf 8855491117547673960538) (lf 12282388643) (lf 12282388643)) (node (lf 6510288921) (lf 7453223278585886048278) (lf 6510288921) (lf 6510288921)) (lf 3162383)) (node (node (lf 2080595991) (lf 963864884029259820) (lf 2080595991) (lf 2080595991)) (node (lf 12819259547) (lf 134703462678598) (lf 12819259547) (lf 12819259547)) (node (lf 15772459235) (lf 765703202024013862) (lf 15772459235) (lf 15772459235)) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 1116976279532273688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 963870384271835190) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 855758701897170952) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076833839) (lf 8781587035567761784900) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 15704342539) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 128657222615126) (lf 4228243495) (lf 4228243495)) (node (lf 7583965261) (lf 7231799298206673846292) (lf 7583965261) (lf 7583965261)) (lf 2039929)) (node (node (lf 118209782145171) (lf 8633895967397272535068) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 1103463281693196296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410617757850) (lf 891813891356016662) (lf 120410617757850) (lf 120410617757850)) (lf 3326231)) (node (node (lf 12953313437) (lf 8412697176895033917484) (lf 12953313437) (lf 12953313437)) (node (lf 12685058205) (lf 5682263782215928414216) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 7674728331454972461094) (lf 15369543845) (lf 15369543845)) (lf 3342667))) (node (node (node (lf 1138699) (lf 810742494416699403) (lf 1138699) (lf 1138699)) (node (lf 1351817) (lf 117660629778496) (lf 1351817) (lf 1351817)) (node (lf 5973352457) (lf 5534689831825006821388) (lf 5973352457) (lf 5973352457)) (lf 202317723713616)) (node (node (lf 1812127763) (lf 1026943867054456843) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 15033417824) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 7674593213570546450452) (lf 14698602707) (lf 14698602707)) (lf 1720444884563640414)) (node (node (lf 12416393367) (lf 119857237147676) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322647) (lf 1103489670241091596) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195735) (lf 7231871359099246788634) (lf 123710025195735) (lf 123710025195735)) (lf 3211559)) (node (node (lf 1008911880251736208) (lf 105565196386356) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 864796144030826654) (lf 828744803935240200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143526567) (lf 891806190613872682) (lf 131407143526567) (lf 131407143526567)) (lf 3408231))))) (node (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 981883680853688372) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 675614716802023432) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 101166881636400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 11543085067) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 128655746220096) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 6493920523659648335884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175177937)) (node (node (lf 10403094675) (lf 1053967664244621323) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 15301853284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 7305703368091958116372) (lf 1761367) (lf 1761367)) (lf 17249018081)) (node (node (lf 828746454143238280) (lf 131951865233436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 134702523645972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245099727) (lf 7231889373497756303386) (lf 122610245099727) (lf 122610245099727)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 8486484157588052852788) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 6272640657369000624136) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 936853188446388286) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139271) (lf 963870384875814966) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 14630469708) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 6125012663782550487052) (lf 44535388872717) (lf 44535388872717)) (lf 2023635)) (node (node (lf 10182836929063844724740) (lf 119856968712216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132504104607889) (lf 1035945570495938646) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568553951382) (lf 8781559987581718446100) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3383707)) (node (node (lf 1946329101) (lf 8486313016404165951532) (lf 1946329101) (lf 1946329101)) (node (lf 16711622837) (lf 134703463465030) (lf 16711622837) (lf 16711622837)) (node (lf 17248821457) (lf 936849888569327652) (lf 17248821457) (lf 17248821457)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 119858981978166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357547602052) (lf 7305703361494888349704) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177957) (lf 122058139484248) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302663) (lf 131950455947340) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486540) (lf 1026943867054456908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 882782498684698636) (lf 14966989007) (lf 14966989007)) (lf 8523800631)) (node (node (lf 47832447000599) (lf 8634112137980363456536) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 1080987064327864416) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376087627) (lf 7453232285785140805654) (lf 6376087627) (lf 6376087627)) (lf 3326223)) (node (node (lf 6375858207) (lf 117659287601196) (lf 6375858207) (lf 6375858207)) (node (lf 104466222497946) (lf 134706147213400) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504007331) (lf 8781442903887011250214) (lf 15504007331) (lf 15504007331)) (lf 3178821))) (node (node (node (lf 581639) (lf 864776894657298443) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 1008906380545622070) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575865442438) (lf 7453376393276635529224) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192090831) (lf 8781587036667273412678) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 1032203) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (node (lf 131956429430990) (lf 8781325800401094754324) (lf 131956429430990) (lf 131956429430990)) (lf 16712130745)) (node (node (lf 7896026205551422750854) (lf 8855301932278463594524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 1103478674856214536) (lf 65424633159703) (lf 65424633159703)) (node (lf 794653) (lf 8781532967083465801750) (lf 794653) (lf 794653)) (lf 3277083)) (node (node (lf 15100780697) (lf 1008900882987483180) (lf 15100780697) (lf 15100780697)) (node (lf 69823350956087) (lf 7231790284410349322248) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 891803991590617126) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 117659824472116) (lf 12013838499) (lf 12013838499)) (node (lf 12953575601) (lf 6125012661583527231496) (lf 12953575601) (lf 12953575601)) (node (lf 16712081639) (lf 7674728336952530599984) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155085) (lf 1026915279751708683) (lf 1155085) (lf 1155085)) (node (lf 10994736874783114616842) (lf 963875881829974080) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129207314800843) (lf 7305577262904345001996) (lf 129207314800843) (lf 129207314800843)) (lf 141303419117745)) (node (node (lf 12013723795) (lf 1080992560946429963) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 15436071014) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470487) (lf 891813891221798932) (lf 52232641470487) (lf 52232641470487)) (lf 17248821441)) (node (node (lf 10404368996933625331722) (lf 8634040082585348653084) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 101717107974297) (lf 134702523777060) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008928926708973726) (lf 7674638252865355120666) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3309867))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1035926878798266420) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 7305658325498614562824) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962059) (lf 936856486981271620) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385031) (lf 100064014286859) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 15704342604) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 7453178237092054122508) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 99516339658901) (lf 128653061865496) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 8412724223781565628506) (lf 3557187619) (lf 3557187619)) (node (lf 6510288983) (lf 6125012669280108625942) (lf 6510288983) (lf 6510288983)) (lf 3260681)) (node (node (lf 12684861595) (lf 8412535047308448284716) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184537) (lf 134702925807678) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181475939) (lf 7305793448880598712356) (lf 7181475939) (lf 7181475939)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 83567984181259) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 128655075131446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 882806691161735176) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 891817185730150462) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 14362001419) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 1053968763756265548) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 936825694213242892) (lf 16040714443) (lf 16040714443)) (lf 16712130791)) (node (node (lf 84023517546408279848181766) (lf 94568469331996) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 9150639029324633423974) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066955) (lf 6494019608349008805910) (lf 122610245066955) (lf 122610245066955)) (lf 3277077)) (node (node (lf 1826975) (lf 126455380754476) (lf 1826975) (lf 1826975)) (node (lf 1548469) (lf 6272523563778688778248) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 909828290939273254) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 1630343) (lf 10469212171) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 1035927978309894198) (lf 12416508041) (lf 12416508041)) (node (lf 4765294601) (lf 8781541966586139164680) (lf 4765294601) (lf 4765294601)) (node (lf 1080995317913796814) (lf 1071971067906162768) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1450129) (lf 1035945571099918422) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 7231817312605183361044) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2105581)) (node (node (lf 48929945346057) (lf 1026906483658948636) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091763) (lf 1103490769484300296) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701915) (lf 909809594007109654) (lf 69825498701915) (lf 69825498701915)) (lf 3440925)) (node (node (lf 12953264273) (lf 9150666019036560490540) (lf 12953264273) (lf 12953264273)) (node (lf 11732417495893667069982) (lf 666607517547266056) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007367) (lf 936839987864404006) (lf 15504007367) (lf 15504007367)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (node (lf 17248559281) (lf 7305604282303086018568) (lf 17248559281) (lf 17248559281)) (node (lf 2040037) (lf 8191246178216592326704) (lf 2040037) (lf 2040037))) (node (node (lf 81000834017453136398098442) (lf 12080701492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204227498147) (lf 8634103152771341254720) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173398212746) (lf 8191020978444014092300) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 136355548954736) (lf 12953460909) (lf 12953460909)) (node (lf 103367511405016791359471638) (lf 7305793440084505690132) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227907)) (node (node (lf 10537361555) (lf 8412724189696705167388) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 1103489671985922086) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 7305793443383040573466) (lf 1843297) (lf 1843297)) (lf 3457325))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 8633941017687197483062) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 8191102041038283653128) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458690250) (lf 936857586492899398) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187979) (lf 1035933474257108999) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 981902372551442508) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 747674509863337996) (lf 5302214727) (lf 5302214727)) (lf 2007221)) (node (node (lf 702645114753925252) (lf 8265105198911463276568) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12148170915) (lf 8634103167064992415834) (lf 12148170915) (lf 12148170915)) (node (lf 5973401625) (lf 693636811892932630) (lf 5973401625) (lf 5973401625)) (lf 3244301)) (node (node (lf 12684861581) (lf 8043645201829859950636) (lf 12684861581) (lf 12684861581)) (node (lf 12819341483) (lf 1103503967650562116) (lf 12819341483) (lf 12819341483)) (node (lf 6913024035) (lf 936838888352776228) (lf 6913024035) (lf 6913024035)) (lf 3277119))) (node (node (node (lf 11074183301) (lf 1008889888475185176) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 8043744286519220420662) (lf 12282290339) (lf 12282290339)) (node (lf 56630687948871) (lf 999900281473581064) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 891820484265033796) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957193) (lf 15033524320) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 123159664394326) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 6272568606372032331796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781943)) (node (node (lf 100615985504407) (lf 8264952078723155656732) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 1117021358905032810) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122060489244874) (lf 7674638250666331865110) (lf 122060489244874) (lf 122060489244874)) (lf 3227927)) (node (node (lf 12819095703) (lf 11543756844) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 630578720528236552) (lf 12953559213) (lf 12953559213)) (node (lf 195719848296484) (lf 1071957877524906022) (lf 195719848296484) (lf 195719848296484)) (lf 3162443))) (node (node (node (lf 10268778629) (lf 1053928081825431563) (lf 10268778629) (lf 10268778629)) (node (lf 1450149) (lf 981890277923455040) (lf 1450149) (lf 1450149)) (node (lf 5973352517) (lf 8191291192222633558024) (lf 5973352517) (lf 5973352517)) (lf 1076488969238724782)) (node (node (lf 1543675923) (lf 1053962166686400523) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 128657893703776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 8781388850795878055956) (lf 5839151171) (lf 5839151171)) (lf 1941693)) (node (node (lf 10268893333) (lf 1116978477548535836) (lf 10268893333) (lf 10268893333)) (node (lf 135802505339063) (lf 1103512759717183496) (lf 135802505339063) (lf 135802505339063)) (node (lf 105784551419033653416149022) (lf 7231862351899992031258) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227941)) (node (node (lf 864778000343957648) (lf 8043600170231632674868) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12953575583) (lf 6124994647185017716744) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 936849888971980842) (lf 16577781959) (lf 16577781959)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 12080627764) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 8781343808202534502408) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 999895880608448560) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 1080962874132037643) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15771984035) (lf 8855491103254022799424) (lf 15771984035) (lf 15771984035)) (node (lf 5436448843) (lf 6493929530858903093260) (lf 5436448843) (lf 5436448843)) (lf 2007267)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 9150566962934502342742) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068439) (lf 891794095985967124) (lf 135804653068439) (lf 135804653068439)) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 1026906485403975708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1103489672657010736) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457315920) (lf 8781587012478017601562) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 1053942375476985910) (lf 99517413499013) (lf 99517413499013)) (node (lf 6778626117) (lf 7453250292487068925960) (lf 6778626117) (lf 6778626117)) (node (lf 1071985919098699946) (lf 936859785516154954) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 119852807847943) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 1053962166686400588) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 909828289194442764) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 810733705035423876) (lf 8265123213309972791320) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12282388627) (lf 1080983765792981082) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 738672808166719510) (lf 66526963769369) (lf 66526963769369)) (lf 3211535)) (node (node (lf 4228112411) (lf 981879282807177260) (lf 4228112411) (lf 4228112411)) (node (lf 12819194011) (lf 1103503967784779846) (lf 12819194011) (lf 12819194011)) (node (lf 15369789635) (lf 828759099599880230) (lf 15369789635) (lf 15369789635)) (lf 3440961))) (node (node (node (lf 1105927) (lf 83571944439832) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 8412697182392592056374) (lf 15503646887) (lf 15503646887)) (node (lf 127008023109831) (lf 8191210127429340741640) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826438324303) (lf 999906875724726340) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957257) (lf 16107044875) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 131955757547606) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7305586274501646270484) (lf 62128917192781) (lf 62128917192781)) (lf 206716307161176)) (node (node (lf 6715326495144419672198) (lf 9150404801462079504412) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 1103464381204840456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794715) (lf 936849887629803542) (lf 794715) (lf 794715)) (lf 3490073)) (node (node (lf 15100797085) (lf 8486484153190006341676) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 6124985639985762959368) (lf 12684992669) (lf 12684992669)) (node (lf 9003074083391570215076) (lf 882796792335859750) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277139))) (node (node (node (lf 106507) (lf 819749693805658123) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 119859653066816) (lf 12416589961) (lf 12416589961)) (node (lf 1477229061658427460) (lf 5682263784414951669772) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 202317723713584)) (node (node (lf 3422740499) (lf 1035951068658057312) (lf 3422740499) (lf 3422740499)) (node (lf 35737416605713) (lf 126459138850916) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134467) (lf 747678907909849108) (lf 14430134467) (lf 14430134467)) (lf 1720444884563640382)) (node (node (lf 101715094462601) (lf 123155772080156) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 134699570364428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 7453232287984164061210) (lf 123710025195727) (lf 123710025195727)) (lf 3227943)) (node (node (lf 1008911880251703440) (lf 8043645206227906461748) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1581121) (lf 7231799291609604079624) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 936842186887659562) (lf 127008828350631) (lf 127008828350631)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p28268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19477c4f1181fa018c7884ed781163b5a76ac08b1da93a8e0788ea28927023424940a5810e02921adc6b706b50d7635b835c892b023424a4499811a1262131c06d04c50a8604582a088c701bc231415f80d6057a0b2c06b02c9059e035816680f701a403d409d810e0272051c0870145058e035816282c301ac0b045df8d6a177a1acc6b706b10d7e35b835e86af1adc1ab46eb8d661baa73ec0891cf9067e044819e88cb01bc232446780de119a230c06f08c13ace35b8eb29d5f10bc7574e7580da39d204fc1b3013d1e1e3c3828c9f3701ac0e5817d02bd3c260e5806b02ee3c227ccc5c900613e5e1598f958f521e5e40d87969e77037479d4f1f87ae0b0a3c4cf1f0f113e4e02480e31e05027e04380e5013d3e462ee844688d301bc23447b58eae1ed27c7c5910b263d7627e855c8ecf3d743b34f8d81e213aa3dcc7e70f711f763dd87dc8ec320dc3b04f5180fe0364155803f01211e0e0088f510f053e2e0e580d29e8b3d141484743809e3a4a127c065049d02d63a180b49f1301240718f149ecf00447b380909f0f03cc7c2c4c701a53d9e7b387369e673ccc04a4f838622034a3a7c80d0e9d3e060418f409eff1d8c3e54f7d87320e027bdc67909d51cfe05a87d90e7d3de62118f6484a3094405a4ef985ae3be27bbc7cb0fb320e43ec4f7581160b8c069457b8df615ea78cc0b51e32052a24dc08d09353dce03682e501a53dc61b28f069edf0d947a04f6d8b2e15e27b5c72d0f153da679980909ea7018401c82071ea60a423a3c74701693d9e413871687e31bec1f84f658c3e122a39ec73d01693bee77d824e904320ec410869a9e2f018478b4f258e5a1e7a78bc03900e93c1e0308f170fce1e0c126800d00063c1a78bc0610e621d6c79242519e2e09423dbc80d0f6d3d8e3ab87649e17004405a8f0b0e291e3e3f3878e8fa71eec3e94f339e6602d27b0c73f01693c3605a8f0d03153d7e7ac84048517020c1454f5d901a1e327adc78f0fce1cea7acc82d0f7d3d5e50c8f55925e047c4c24f538f1e00447a8c7e70e3520b6417882c8e8b1d1405a4ec58c2219da3c3c7871d8a0c1a132c26507013d3e77383488e031b142b887009e9b1aec370483d907e20f4775474b8e9620e43954f4b8992034a7a4c06b03ae0dd40af4f47851a3d1605a8f0b0f113d0e41b87868eff209c3bf472d904e1cb279dc0651e753d0603180b51e32054279fcee70dc13cf63c48f1f06113af60258ebc9e7700dc03a4ee99dd21b8239ac8390e693bd677a83088143021c0504f399cfe1fc2794c08300ca0824794828d0efa3cde41c87889e2f3c5c3bf40a181d2028279ac0651e51125e04684969e671cf441b87329e63036415583089e5f012402581b89e5b023426184968e831d0405a47cd904e1f32795c7830fce1f42794c209049d3c9e211851108b13c9603a800102913c8e04883071e431cd478fc8390f393c760468f1b8986034a3d0c7a101691d5e41387569e331d5c78bc8270e811e863a18eb902911c7638e87a09e2b021c0504753906e1d4a40cc075016a20643944f13901a1d9a781c087013d1dee781877a9e2306f40a44f0f906e1dea3b1c8390ec53c363b18f0b90721cfa784c10502bd1d663ac880d0f013c1e0a480751e0b1d4c781c8370e513c0641c874a9d5b02347564eff8e3a1e0a77ec841100b20ec4024efb8f0602d438e87449df308241264ef7860e3bd605a879b103320dc39e47218e422062779c67d09ba2712778c6bb0e4e1bfa741c23b1d911ece35d8e828e4b1c943d947278e4e20f2777c15b07093bb635e86de9dd71aec3804ee986963b9e41587a590761e92772c6b71dc91c7e416871f0f7e1002393c72710521b8a28ac6c908aa1452772c33306b13b8e36986b30e120e5c3754ee18d761b8a76fc6c70e010ea61e9812f07511eb641f87ac87531acc19a83a906b13b7641e883f0f453b6e196834a8ebf051c1b547238e461d7a76cc71f0f620daa3f0c83f0fc11e9e1e283c706820a82193c82f0f4d0c56193831501a53b5e10b82ef05413b5617582a089e31bf433e883d107e204a273c4e7017e13c2769c6c707ce0da2768c017005a1112663ccc705563842107c20f041a0f22767c3c50792022c10682ed05413b3628e8519022d14ae217852a9d970234265842f09353b2635b839f07aa0d5a763c77b1d8b20dc3cd4ec387a20f22760c3d70df13afe03784630daa118275ec06901d6060403d4ebb8f9e3ae640687589d6f118c75ac5ef0bee1ac2759c3cf066a0d5a758c0c5019600c2108c20f04221ac2757c06f09961182756c4cd09353aae07581cb02f607da754c4d501a53a9e35286ab0a4d3a9607581cb02f607e2100c105026d07ee10080bb03f53a8e2d18ea1898e13ba74fc4151d3b03bc1944e9b85d219d2295c08d0996124a292c52b0d4e149274cc5a70df13a4604684291d213a5e262858f80de109c231458b8b1e033c2c54e95839e168c26385909d2701a4076807a9d23130c2494e8f89fe140435786a106ae0916122823100613a36360853f0dc53a2e1ec86f89d131b842e98e8790561fce41d87f29d0b1abc35381d103a60e0a741c6e10dfe3a064148e7f907e20f273ec115033d39ee36086e29cf31b8c34a83489cef0c043414e7584260bac1314e7386020aba738c4dd09c22b3223fc45508fd) (q (ReplayFast.packedGroup 6 0xb3c0de80fd211312d478c4caf8c3a187c7658caea107420c1458c0d0412099c6074f1980c63c62843c0f7210b068c7b1c1bd03163d8c0a54f6b9e763dac1454da19b42362c33d82a70611420e10382a9051542060b78d05050a2f8a83fc5c520fb1b5c3584789859e0c1c3c4828a851b0b3c10382a5051941ee25082ab012a3c84184507983a204340b3507789a2119a82bc4cb20ad41d619983dd06b141ce311907187c20a241e1506f877a3f7a836c3f306760f0a835c5ad0ba541a62f690678ff61fc23efc7df0cfd41960978358a0c708cc1ab50618e121be209fc4fd0ab104e609f80170271417e32986fea0bb0bb41fe505b8c821be282cc709075f0ebc3755057885e118a82ac5d10fae201a226c7050df1110e221801b0899414e02a9051885211123d5c7ab0691413e35685dea09b0cd41e4504b84820d72824c3a106bd411e0cd81b8a08b1b641c1504387aa08ec1af50418e1e16a281fc70b0df140f619683e706d540ee199835aa0730f541ac479190061e4281bc6d902b60e0a81ac2991d8518963298624a06716f431b50318db2056c293502f83361562816c82b0dc540ae38686f8a05317042df8030a04f0f4437c50259eb2100a811c1eb03be034a158c301056140861f08402a03f0a6431c501d85320f0a80dc0850106404280cc82d100d405e18b8418a02b20b43715013898e139406950118b5e189a807c0650fa21f3477f87410012093a6f5c08701ca034a6edc47d08f637ac6ed900d81d2402e02a8f02a01311f469b4fe381e23f8a2a8c4d10aa2034a2c6c0df01ae037465d455189a2072428c8e7d0aa207ac2c64f85839e03c47c24ebb80c614443ff8ebb02a138462e186369c1b333470a847b1c19333623784751c21332666685e71991401e2c3900589fa155a73ec5511cf9400e0e1836502913ece16b82091e763ecc3944f6581ba0b5c1048f64a00313f42be85569e670b5c1048f329f9f190c7e74fa38e6a3cdc7d14f3d854a081c79e4fff80aa3c527ccc5cb1f313ff62fd86010d613fee601816d18e53fe621984310d613c3604182d91e193d161ee83568ecf020c16c8f448af31f942bc442d885a111220bc1a10ecd105620b84150df13fde26284629f6b07347da4ff58a16052a7f9c2051e2e1dec1264ff186660d5a7f7c4d108d13fb615180a29fd707640af4fe982fa07da7efc3fd07a63f7a7c5ceff1df11a3e0358f8a8d131a3c34486f89fcf035c01a80749fcb15140c84fe38b4607f27f0c2d90ec23d0c7f0800d05213f860df818a9fbf0cec1e44fdd87ee034a7c3c2e703b63e1a754c1db1d513f6e09b813f02120d5a7ecc6750ce6170c31e46678cce034a3efc7210fbd3f5e2f084629fab058401684609fa710b42244fd189aa3e92754c2f51d513f3e2de863c9f9b1d3439b4fcb9e0204927e4c2a71e653f1e26284609f8b0d243d287bd08013f0e26284e89f831a2c34386f89f7f15742ca4fbd884e11127ddc02f088d3ee628881509f4b0bd433a4d27825608a40184d2582963d8c0c64d21895a348425984b51a4a349c0ed8fa49f6f04943a7c74f0e313ed60d9818303ed3ece7a182909f63037479d8075006a32427b2c2a7006a3d927d7c51b103d1d9e0c587670521348e691816b02e235ba691cce102de348a7d6c4d30b1d3de606e82cf054a3de23d1c71b0f453eae07c820900ca0b3c04182a50f0e010c3fa828d0f161ddc3bf8717044a088c12685b5065a1b2c20187bd0fe6208421085d0858b191416142c1858a1bdc1604f3d859e3cf41464fa981ca3c527d3c02b021e0d641234fa585ea034a7d1c09100060a327d0c72d00e93e7e21384489f3b03a42754f79840e00e47b2c28d1ed601d27a9c645058d3cce0488f299eb60a323c3c083054a081c3c34f2781e207e2791cf0500e93bee3e18402885b10b421586b0857f014c15f8f149d6f0bd41fe483f9e92043c1e4483b8f5a1e8a41cc2d1106f036401f82ab104d0e1e1c38160905f015c09d479b81b20b4401f8205055609343be8f0f0e6a1e6c048830703420ffc755409f80a2027a1c3c6d907010dfe1bf86a9070d1e1e1678786904f01fc791482580fe3cca411c0651df509460328250903f01bc75b481b809604ea408c0831ea5203e0428f64901b02147bc457b898215ea3ffc4b91e4d1fd616b8f2880eb018403a418b8102062a126c0650499025603f8094851b020c146418d810206320c8c0810321024603f809089130214244445980ce1162129c06504a5054603181508297018c0a5414d80c605320a7c063029d05260318148890f0214243409380fe024a04bc07f012d0a46041829089170214245428f81060a3a0c7c081031d1fb641787fe8f6320bc3d847d7905e1fd23c9c83b0f251db641d876c8e2f209c38b4777904e1dda3a6c8270e991cf641b873c8e2720dc38947c5906e1f5a3e1c7c50f851eae3e287aa8f331f143cc47718f8a1dc23f5c7ed0fd5202640d88089003206c40047d590361f523fbc81b0fed1c6e41f871a900720fc40147fb907e1fea3ddc7bb10211fa63dd87e88fc71eec3f147e78fce203a3bcc7e70ef113ee40684fa8fcb20343f2471590721c523bac8390ee91a6e412869a8fbf208c34d471b903e1a6a27dc7df09f5004638d80108e331c6400847178e2e004238ac71500211c4e38980109df3) (ReplayFast.packedGroup 6 0x1aa4357817d0a520734206852709a201bc64e8183077a023c2c6852b02d2308c3d78bf4984705f41de90088423028406b8035039a1aa4357817d0a52149c268806f211e32741b0840d077a3adc0b482111846425416682e700ea1cc438e847d1b423642611c36102d2060c35786a902fa149c294908f014208440e6840d09a201bc64e83bd011e16342958bf503ce16425fac1cd1d6e3f8c6ce8d891b3e0ff430f82f105ce36047b28d8e8f5f0ed40478183037116360e6857d212212161e981fc8423141c01a80d701fa06f4791814a8207168c27440a1839a1aa4357817d0a52149c268806f211e32741b0840d077a3adc0c1818502d2141c08187af010206f407e814b0eaa3cdc3b1858d1bd60b340c88545184630c410880a1187e037478c84bb090a340c695828d17ea33da61fc06f039a13446f582e71d2a3422050c16900de07342688deb059a0844173814b1d721cbc3ad8eff187e3cec74a80a11c3a11ec707421181be12bc78c40a184220154213806f039a13446f582e7059a32740508df31fae3cd261fc03700de07342688deb05ce0bc4166816902961d5c0318c9d1d6e329c23d8c3f00aa32a46e384bb0e82037c6e18bf5014132a60a58eb90e5e326a61fcdc1187e3782653cdc51be230fe06e84bb1e3130c661186a90d5e05f42948361039a103429384d100de423c64e87af020606f407e81690a0e052c3aa8763032215140c18185077a16340e684d100de14ac6f582e705e20b34043816901fa06f40a58eb90e5e02047b182111d2a068461f80dd1e32348479d8c311bd930fe6d28e1901be3c5a618cf3b1bb5308e1b081cd081a1abc354817d0a4e14a4268806f211e32743d78103037a03f40b4850702961d543b181910a8a14ac0c18185077a16346f582e705e20b3479b854b189230fc6188209051608441528c22994b01140924c9d81160bb4069458d82d2141c07e81bd010216340d08f629937037403a458d8a0e073475b8fe307fa0b3417882e70b1a32f465d847d17a116360a58eb90e5e16345ec8bd501c242222c6c58d21163cec65b847d19691ebe081840d0d5e1aa40be8527211e14a40c1818519360bc43d74c9b876a0eec1b081cd077a3adc0b48c9d2122326c17387ae993b0d041a183bb039a0ef475b806f09a2021c6f582cd05ce0844652803300aa328464e806317ba30446078c15181a03dc0418209054a0a2c3c587770e2e10f41124c9d80de13446f582cd02d2037464e8f8f03ce329c03a87291e8632a41048fed051532a66c5847b1b0d329e6bc8d851afe35d430f8f78993b14ac64e857d0c3a07f40d08ca719d63de46744ca781ba01d43958f0101ee0492650cc131b2211ec6c64c9f80c62f7460c8c11181e305407b80850412011420f8fb68e971d2c677847b19e11d2e07b80370e96360c23d8d7c8e971d2c79d4c9b995232ac63f8bcd1962329c6578fb28f5f0d84849410386c2073420686af0d5205f4293852900de13440c18103057e1ebc64f8bf785ce0ff23d7d08f0d521abc0be852900de149c2688185081a07346f582e705da2fec6ac87af01be355c5fa80a100aa11ec6aa474b8e960492050c1cd1fc606dc2d18bf7058602825fbcf150c9213b25fac1cd1fc606b4108c0530d461abc3548211010e07341a18ca48f5f05f40c286a90d5e14a403781cd0a4e13446f582e717f600dc1768d4f05e2350c1668169077a34cc392c0f9082f020c104806500ea1ca478787131e6a106c7eb42bf839a336463e82e71bd5040e1b081cd081a1abc354817d0a4e3adc847852909a2060c0c281690d460cac1f0909501860b3417882ed082e335463e8cd717b6339c06e872503fa16941da83bd0df2334415f81028e4b0d840e6840d1d6e339c03784d10d521a8c19586af07c206b46688103006600e401d8cd319ba0844213869b868600c2081c07502061caa15fc039057e334a081c0830412019403a87291e1e3cd42f086cb0bc60dac3d7882102061c5420d8462882f0d8484784168897109c02a8f150c96112a212c03700c23cec10487290e563d0c7878f011e6a1b2c1b587250522020c30e85b31d962fd430f8d390d3603e4212871297eb34d407c8124882f060c0be86af0d52149c294909505da0bc416681cd081a3adc0c28169076a0ef45fa8c9b0152038406e8c0517f22fcc5fb8fe3194203e4104841697eb0d041a183bd076a0eec35486af02fa14a429384d1030606140b4840d039a0f8484a80c3059a0bc464d8bf517f234c46a080f91a8e3cec0fe85910e5206842a28761031d351e6a985a308fa35425fac6af0d52149c2948ca502d232845fa4ca580de1344018842f1f1e079c7814bf58d521abc294852709a21ab40298ca50f161e343968f131a8e3e3c2d18d3d17e62fdc7d58bf49a8f134464e86390c8a190429580a30a8a15f40d084ed1a7a2fcc07c818e9a7b3cec6a4847d1a953296148828d041234ea650c6a90d5e14a429384d102d2187464e8f8f03ce3c0c051803300aa014c1518ca1180634f46a382071ed53286041861f1816353469c8d6700c23cec10480f9083e1c543954c9d89a210bc24a4c9b9796329464e8c9b1e7608243948f430522187430f8ca11d9642462be9090a12b1034849c1cd07f942460dc81fca11f10340e68361211b02f41fe508b990a326463f8c930106))) (q (q (ReplayFast.packedGroup 6 0x134475b863f08c6006c09d81b9011e24740c58519149d062e1de8285031630745f9816d17b9028610886d1039a07fc38381f707a61bac28383c9035606b40cd81971f360ff406882f105ce0bd405085290a4a1aac27f85a30c0e0afc24d8285051a0ed46238bfb187630a46268be3189631242f3816d0c3e251a1dac3b5125e10947108df50c3e386a212c47508fa384a1dac42519b24204685428d839a07fc2d183fd05ea0bc416681f703420ed414687130e961c946f684751bc51c963928fb104121ca47a18f0f05163cd41538cc88e971d2c30f87691cce11f4735476988ea11cc737474b8e4a36ec23a8dbc8e4b1c946fd847d1bf91c9639284751c011c962f3894b0ca618644a44713851a1c94389874b179e31146138c41187a179c25089228e97018c042861f17b231bc61c8bf101b200f41538423041203dc7b3472598e2319c2388c72851b14641468ffb17d50a3628c8713051a2f8430f8bf0851b05b4146471397f2187c60545199a4614640b581711ae6187c6a945198a3205bc66b861f19cd1466680861f1a590ed649783b50a3200d401b8417992a05bc63e43b5876a0a340b68bcb17f200f420b43b5876a2fa45e48be117e22fb45ef80050962036415385e708b23e8c3e545198a321c4c0b787248a3305ac0b8874a857f124c31f40a18da207fc38386eb1f360afc2d4851901411d2e65184171aa51c9663e841719ad1c4e64a84171a0110960b581711ab1105e06c82a701223d6c14743b597922f845ef80d904123f2215fc1ff0da2168c29384ff0c26118a146cbd7186a31ec6218c7301b200f4153861f1e6508460e6905c830b01bc292410381e2039464940a18da21acc35885290866207a04bc507081a07341b083e10d5e0cac35480a107760ed419a83bd06860ecc7cd8211012e061439281f703fe0684293852909a23adc2be85a30a5609ec138861307fa118c166801b083604ec0dc808f057e105c07e81031ec60a343b4816f1a0233fc67a878f04120a94145441781ba168c20b8ce319ae339c6698ce10cf6187c79e4417810203e420b8d2302e2354c6b98d3f0c3e204220bc0370b46018469e8d470e52109438982071a750afe037874b01be1ebc6a782bf1a86356401b80f902e2105a3d7c0fd1ec60a340b78d0a8e97355c1468d088e4b10342c6c1cd211912262a68486889711f423c8d64851b03e40b58f62830b0d8420680a1039a061404b8361081a1abc35480a1066a0ecc1a18f9b04220ef41dd8285065607341f085270a52134475b857d04e2184c1fe8463017a0b3400d842703ee068409d828d1a6e33446988d331a5e05c4212428d851a33c4676816f0e950a360b5874b1941025e1b0840d0d5e1aa4050833507660d0c7cd8211077a0ed41dd82850d46073404b818b179a2fcc0728fb503ee07fc5ee81a10e0e1be460e85270a52112c0b6857d04e214ac64f4211839a2fda0c5c081050a1aa4357840d039a0eec1da83350686062c0ff81fb01aa03c407281a117962f445e78bd500c606f408182cf1e2602d425a8eb717b1062e20683b30312141c0e685270a52134475b857d0b4609ec309852b07fa118c05e82cd0036109c0fb81a1027606e40c5828d01fa3d8c08187690f1e3c5410882a302da2f845f88beb0c3e0a3a146cc0517fe11dc603421198f630946218c730c3e0a320c5cbfb18962f8c07e816d1ec5025e05086ad0d521a8c357840d039a0d8404780970312062c1dd83b5066a20fc1d987070a4e14a475b857d050209ec30b86190a5618fc37c82c10c99062e1b080a1081a07340c2d08d03fd040e0de80fd0315025e142840d039a025c08181ff03f602dc05c80d501e203bc0d083bb077a0d0c1a08c111836304c25084a7054e0b3c60c8c15210610a43c780310e7600cc0484103850a1aa43578102812f1aa435780970207040c1dd83b5077a20fc2944097881a07340ff81fb01aa03bc0d083bb077a304460982a7059e025c7ad908282071aa4357840d039a0eec1da83bd182220fc2938eb70afa168c140827b183e14ac60d8c13181a0b6c60c80db0cf600fc83d40a18d521abc20681cd06c206140c1817d0a4e14a4268806f211e3adc1de8c9d0142023c2c6852b0422122460c8bdd1822307c01e82db0c3e040c84a82f105ce303c609820901b20a9c7948094820713442508103183512260b48185030605f435786a90a4e14a48478361039a103475b83bd0142023c2c6852b04221c9428381cd09a201bc64e8361081a3adc3d78489210e2faa244d087037a03f40a587550fb23cdc5f08bf105b6187c25d84888f5f13448438beb0942040c5f64725839a13440378c9d18062f6c6058bf917e600f40d187251d2a3012392c4bb0c3e0b6c06d84a101261ccc7a187c509131224007829084231aa4357817d0a520d842068527211e060c1de80a1011e16342958169006a035c10887af0e4a308c2508bf500e9308e23e8d6e97eb1cac39a80d7006a024c0d1847d19c91c961b0908f014208443d781cd081a1abc354817d0a4e14a40c183bd011e16341fe80d7006a0d840e6840d1d6e13440378c9d02fa060c0b4832b07c20b3417882e717ea33646a187251a9d2fd60b48c2317ea3f8a611cce31aa235240d1842497eb035c01a816903422fd47d0873697eb035c01a84d101220a9c0818d508f5f) (ReplayFast.packedGroup 6 0x11f42d08d689ae716947344d579c9a16847284397828617940378069072e355c6b38d7518d631a423b8c610b4a01a40378b6f1ae535d66b38069072e008c0098d7516e631d42358c650b4a35ba6bacd6700d20e5c238846d18c616946ba47258e4a3d326bac06916e235ce01180131adf04d469ecd3d0df104d60c1801f00260d4c0da81349acf01bc0348c5118aa11c46294d578bca050c2d183968eeb1dd43ce4c578c921be261bcf3f1db5229e01180130d6a11221cbc06918ae01a40378c6d18f211c463b88a7030a01b461b8b750196031c05c818310a61504479839703ee06d45f64d53803e004c35b813a9a8f066c19d83c49a5f1a1c27541438286234a41cc0c7017201bc0c181f903fe06840d983ff1072332a691c82b0f4a3b6a68ec06f00da379c6978de49a2f36d423e8db299fb347423e8d1e8bcb01a403785e517d2347c23d85e91a2d1cae23a84731a5117962f2846f08ea1caa5f6cfc109d51cae0118013088a346a2f2c0690bca11b45f385e98046004c22245e580d22fba26dcbef08e22fb20a1c5970e56302426d88e300d2348463a41018d561a9429440ff85a2017c7b0874519d61c5477f85e90bca03fc080824d0e36050c41486df10b91cae26d8cfd08ea33cc3954d1985ba3dc2486c2811c39231e12783611a611cae67e84750e56231c26d8c09019602e4036890d09de37bc13d8db7007208141408e1d01ba0b44684885d00ea3fcc1d583990e5234c4787824e9a1301b46f782d1018e02e40b481f903fe06840d983ff106e333a486ccfd08ea11bc26d8c090046004c308890d1a12351c72d8c0d1cc1342623a80cb017201b42f384e91bdd33f660488e3118e1cac26d80cb017201bc7318bbd09de060c6918fc099e71b9441987eb0b3d22063868c708e57136c06580b900de1cac2748d1c8e57231c26d8023002611bc6908d19088e01b467e80c70172173c2ee8cf30072081444082a3044a1ddc3ba879f0e560a0468480dd05a20c1c03a83ff02d207fa440c0b900263c54649888105560a0468448818aca22026a4c0351031231e26d80cb0172352403784db019602e423a88c69a9313a472048c789d238da26dcd5308f211f46a484db09c201bc72b80230026351c4634d558d761bf26a9cc091aa6238e29d88e29aa73524034806f18d5354620681fe9a9f08146754d4989c2352426d88c69a9b008c0098647088d1cfe39f84869a9311ac239847100d2319401180131a8f18542244d438f4a0d226a0c5ad0ba1175e10f85d69a7b17642234d3b81263f3409248f18c3223c20a1c14502863c2a69cc64b0df134de1968fc49a5f01bc036806908e211f461747a38f460d22604cd2f0762302269ac7ab20d534c6063806f00d635c473183650bce394c75b8e6e9813302406380b903fd34b606580c700de01ac2c98d2d0b21317e62f85370a7a23b262fc8570a5e214a604c3ad1a5d229e037806b00d231e4604850d18d90e5e1cb88a7081a317a697c0691a5e315c6978d309a671b0c32a84f09a6301bc72384751c7534be06580c700de01ac2c985910da234b627e85289a57094c3ac81509a47031c05c81ff07b207e2690c0cb017213a2681c0c7017207fc0fc83d9019634067e084ee98bf01ac0348c0906ca317a67bc40110db1f0c423485190da2142678c64b048233be8278356981b032c05c8c0c99db0c6c1504ceb85a2208a674c6ab0d5e0862673c33b19c70f441e24ce1840a337616f824e81c70124071807a99b33ac42314cd789a6118a66ac5c30c7d334e05f80bd0ced3346214849299930b5406c8740997b0f4c37c43f18a9a0642170c1c705c20fc265dc1bd01fa054265bc063038a1d1265ac4ff196310dc3584caf82ee0582655c5530a5532a616b8252994f070c0a84ca3a04a1b92650c4cf0c5e10dc24a4c9f95da15845584c7b879a41b244bca151302047c495486d90da047c44b4c7390561fcc2e84c71879a1be2637c6d90d61319e3878ec0989b1b4c1cd86ea989316bc2e84c45871e41d2296c4fd0aae415c2964c43887e1742620c6950dc130fe0e68c9c98771b642914c398b5e41543104c318ca216cc3104c2987ce100a613c0550149308e20c8c1f85f219fa60dc7d7102d30662d785d30f571eac3fc4c15810e022c32582410591304e1ea83569823137433e4c0f811a02242ad4c0d8d0a13ba605ce7f0dfd301631e863f0c8219d2601c64f0dfd2fee3608e8897f3174c3fb87a88ebf0cb408f834a8d9b1b343af4bf587622f825f9c5af0ba52fae76c884297c702340448f5c97c31b4437541499e0a052210bc215042e1ac25eec6b1042e0f225ecc083059e1d125eac4b7084611647bb848a97a312ec21185e708b12f3e09f849a979b0b740e3874097970814111494b82620d7a4a4c6c30dfd251e0778923839a034a41fc1cf01a520f671884791c81204668884791a191f2e26984668f5f1a3426284ea8ed3100c3de87bf0f4a20b473c474b809a01ea392c83d10511c4e2eb85d59d0e1b820c2c06b0309146627e902e884b16bc2ea43bd993a034c04483c8812f025c1d98335039a07dc1ee827b06ba06ac82e83c8876b2bac2b08aae851b406431142118cfe062e39088308143409473d4097839a07dc0ff86d10e0e1bac1e9821101421abc3568097066a0ef41a1883f0502184c293852920ae)) (q (ReplayFast.packedGroup 6 0x17c23784751c61017e153807300d601bc02f8d5d02d62e9c0348119177638e40c38d030b4606141548e3a80bf17a4153807300de017c34445738602101202fc0cb017234bc02f43b983e607b41cf885080bf0a04037806d00d6017c70680dd0bca1a2c6b58de702d603dc79d82d10e521d4c3b090031c9e348474c85a3077239a46cc81c101021cf40a5857303211a2e03780cb017201b4035817108f6358c6ec80f71e761ca43a984e900de01ac6b1806d1bb2400c7258e990b460ee472c8d9703823fd2344c68908fa11ec72a46899cae11e47314367836e1be2154c50b10a50a9e037806900e631441548c6b00d201bc0358c0102da031c00f859d054e2f4c1b38c17035a067a1b3c06900de01ac600816d0b3a0a9c5e980b900263c0c034806f00d630040b680f7037a052c3aa8f01034204940228366854f01a4037806b180203dc1539085182d0a9e01e806900de01ac60080f700da30bc063801f033e068409287490e9a1d4c39b90030296316c05483bf01220a9c61e459d80de01ac46685250ad615f426dcc0911c6234a154c06900de0aa46348c6b08ee0d9e2f48c6085530aa4034806f00d630042d18c6d0a1631aa154c06900de01ac6008c6b0a1614bc29a8c0912050a9e15382a9188e09d46104095855602521b1c8310dc90d561b08250836b081412641438caa17aa09ac65507ce252207fc0c918a211ec71640c988ea11b46274073828615ac0c2806d00d601a40da8135177e136c0398355097a03fc6258c75180e30d407082d10a22212413d8cb7184a3bfc102824d06c20d9462e8363019216a21b1c0c70172060c6a840ff86aa15ac0c2850901fe060c62f40ff830a03fa1aac06f00d215ac0c2806b18d231ac600859d0a1623b407fc5a90dd2060c479854110a501ce5df856b030a01bc035807301fe11f46b4816f0a16060c42940ff80de34742b5806b1cc638546b580df09660b440e2827b1a2e00e441c80c7017201bc02f85a90e1e060c0fb81a10366332c03f82ab1ed101ce5df856b030a01b403584bd08ea11cc6f78d711c3a09ec0e2851101ba00046db884902d201cc1028d0919d616a422886e901fd04d606580b900d623c41aa813508de11d4453836310be33921b1c143026a14440da88f106aa3484237847506c6229c2b58185018e02e41b38d0b1a3600046a681690d1209ec0fb8cf51d320f7c0db8889055632521b3c47508de229c06580b910bd0d8e45380cb017201b442f8cfe826b0d5406580b900de01b409a8cfb1732217a09ac355019602e4037806b026a2e3442f8cde826b06d44788355019602e403783631a0e38345d081351a9a1be434584ea86c723c41aa80cb017201bc1b1816f1a3e2ef442f436385a223c406e8143038a0d54690856b030a3c1c7b8836106ce0d8c395850b10a60ec41d288f31dd2226a395c06f1a3e2ef4727813501921be43438d5681930324063870f07f9000625e805f038a144442480dd05a21cf478c8729000201d21aac8f1028615ac0c280cb017201bc035835509de303447784751aba142c39548ef8ad60614037806d00d638e46b08dd31c9214442f3861111dd0d56478806f036a01b4034802300260d5471c846f1c623e44143435580de01b4034847b08ea38b46878ba71a9a0a1c2ee8e9907a20d52478c1430ad6061406580b900de01a45ed8c5118aa14242368c4f09d601b40348c2b00de314401180130d0a111c4788c5897b72f6c09a8d570306354c7e04bdb828615ac0c280cb017201bc035806917d22f6c5f7851108da2f9c275806900da2f7c0378be90046004c342844717e223c63048d3c8e57032c05c84ef11da19e429d88f111e51a2638784130df106d603481b50d120a045f24689836a1a2423a82811a251a2603782811a1d136e03784db0e5633f226dc06f00d2136c5f441b58d1206d41408bbe9a7b179c47741b58192007c009868d036a3a7c1ed813c8d13032c05c806f00d20a045df8d6718a231545b4846d0d12313c69e84ee9acf2efc06580b900de1a342778d671c722e9c23d8d3d1c59359e5df846f08ea229c7188d3d9a9a3a625dfc06f1ace2eee5dd847508e639025ddce3908fa38da2f2cbbd0b4311ec5d84397850238c20a1c397177611d423985e5028616845df81351c812efe2f28143072e2eec2d08475177d2fb61048822977f168c09a8e4686ab004c0108355048d16862378475114e16845f68bbe914f229c5da4bed819602e45f64bbf88ea11bc239802300262f0c69e8e5a977717940a183970b4201bc0118013177e35cc23d847d1caa38dc5dd8d6e9ae701bc01180131c72398c5de84791ade395a6b6c2d71e69353606580b91a9a13aa5dfc397028617942d18bbe9aaf02e406584ea977f032c05c806f1cd238ec5df847d1cca217e09a8bec8b4301bc42f8d6d1aae35cc2d082811c2d35ce03782811c2611f470a4d6d88e611d46b685a1121a39026b6ce470502387a42fc70b019602e442f847308ea16942758e6c90bf01bc0368d5710be37a42d08d1c9aaf38e471d847d0b4238da42fcd7305a235b406e806f10be09ec6da485f82de11f442f81c31ee1217e383870f0192031c0378d5707fa217c392839910b9217e1cc885e9ae70b446b680dd0e1e0324063806f1ae605bc23e8ff306c20d941fe8d569adb01bc0358d6b1ada) (ReplayFast.packedGroup 6 0x353661e896b0aca25fa61ec5670ad22aa23f5cc3d07a2113424187eb1a9a360c6c38d8507a2362c4b5898b0aca25fc6bc86a30d6a0f0c6c489809b170f442b3856915522ad46bc86a30d6a0f0c5558d8987c216bc7a6870b105620d440287c30c42100432782f90d220b0c16384e500a63c0a3f5cc3d09060a241e8844d1b061fac6c3c9890ad22aca6c2ca730ad2258a6c1caaf0ad226123f5c7eb12d615944bf8d790d6a26046c0c5af2022201c3eb8c428fd7159c2b48aa9156a35e435a8aab0fd640426bfc2f9058535d626185a89a9b1c3418f8d7505860b1c0298f03017a03a46a64d7d8cb233ca547c6bf151d35e638590269aeb130c26786909ae714140ce85589adf130c24a4d69867641fa6b3c42f0996125261ec3d10336156442b86a10a0a10d414a8c3d204e125438580bf019e3ac404d81b9025a07fa6b2ceeb1ac73bec4234bef88522fba6abc33b07f60f0a6a9cec30786074c0cf4d51865a3d3a6a6cec517fd34f636a8606986b0f5c61a4d318d2e189a697c1970371349e77386e49a47033c1fe4d218d76405268ec39306fd345e1eb8c5a9a13201c3eb8c4881430f9c0504d07805a006c09d4d038d661c1c37c4d0189fe00c267fcf5f0dc533f638585a899f70c6c1654cf38d8e0f9c37f4cf18e1e16a426c867c99d71b542914ce5999a3036606884287070e0c66fc1d1021a067a66ecf4f0dc91fae35d87eb100d335e40288150cf9333636186550df933266648b10902320445f24cc98caa2c2265bc32706992d0e3298659168532be3298659161532a62b7857115a9326e018834318e71404358483d907a3152413c2d3104d1136359844c98bf1a7437c4c5d863a0b2a62dc6b320c1315e06681fe988f19445874c4588aa17aa05cc653017130f61eb902a986b0c5c1654c219cfe302260ec6531de11c9e3938700982f348c73d4c159012211437f4c0d905a3d32604c655129130060e480d297ff0c7c2ce4bf185f20b2a5f7c2370bbd2fa635d8e8897cf40643124bdf8a6224922a8c06f0aa12f6e11c8d2697b306fc7864767837e1d9a5e9c1051f4d209e06c882682871b0c0a14bcd80fe33225e5c06517992efe0e28eba855319141544095807e02521f8c1c107e12eee01c8bca8f5f03cc3d7494785ce251a407c4bb101d203625b880c8af7071c2bd47ff80ce1ffa299c4af0a6512160ea848480db07540364ba187ba41925ccc1cb195d2e361f38ede921b076c75b4903839e3f8a47fc39f20851de619a877891e7190c81948f187b63052477c70717c123b60978c4491d3075473e48e38c623b5a466c8730ad22302463c85311363c52107c20f1173014c12348a98c22118a453c497092a10d4817489b8032006c444c2a101a21252438c19b0ab5217e37b885d8336215e2ac86af0791214e05e80bf054200bc24a485189aa212617780d29073087c15947ef8fde223c32188908fdf192c32289068fd720b437047e986760e023bcc3cf07851cae80c86e28dd31a0c0c586e4812f103404b46c5866a0f3c1e2468b81d2028a344c209195119c636486bf0d8a2d4a15ac3c9056a3b3a337c759029d17a610282dd0499167e2e3803081731aec05c459d8e1a1a42299c41f093a121a289c3fd079a0f2226dc5f319ad084e1098ed4890b13342a98590882704347a443b987b633c21cbc3df0e16315a01bc03719350da633780d10ce10aa614c82c2854f195437f88430f621fb41b486970bd908962d6906b0caa41a20c2c5330a722bea065c04f00f501a635e85ad18e61b8202fc5e719b90006000805f00d601a423a846f0bd23592034c06b00d2301c23685e917fd032639b87770449031e2ac849a81731c9c37e40738efa0932036c553033d004e145878f17b1000602f82a708e611d40008073019224340368def02d603dc06e8f3b05a21ca43a98f0f04f6400c6db8e531fe6081420688c6800317a400985a3030a01cc153816b00be11bc23a806d1bbe397c1cb80011999004e03982a702d6017c0648013017215ac28881850d12214a05cc05f00260aa4153847500e605ac23980f7019201b4604885d0b3e1fbc3e180c7017237bc1d588b90502387479d87290ea6400c20140b988ea11bc45380cb01723402063c0c70172104c24242a9920630242b58511030a23b2009c0cb017213a403982a702d6017c239846f08ea0324037806b1cb60aa4292856b19e6215c0368def0046004c22483ab073218344548d3111fd0aa602f82a708e611d42378e5b0046004c15484550a22144c36f88330fd611242cf860d11fd0aa603982a702d6017c239803708ea03dc47686e510661fac2cf82a90ace3f2c3aa42a780be0a9c236847100d20ee42f48c62877301cc153816d00be143406483b909b6168c0f3818510e216742b188e889b7136c476853b0d130ec447944db80de01ac292856b09b50ee6037806b10a614942b585a310ae302429d885c854f01a402f82a718ea11ac2f48c64854f032c05c807300be0a9c27480f7018e02e4034801f0026165c2d1818518f2071425e85110552214c3ae81e70fd221c42bb8545033e30740d18f0317ad0a9e03480c900be01cc06380b902d217a4632846b18ea0a9c0ff85a3030a31e428888cc854f0ee469040c980d20a9c02f85e9019231522f2c77904490a9e2f482a685530714288814a854f)))) (q (q (q (ReplayFast.packedGroup 6 0x159455550698f5a0daa832c6190c9941861968d34a0bb292c495814715b13fb600c802b1fd93fd619a83a31fe93b06028813a8dd31ba46f8905d1d82284a82ec6e91f623b046f84f3d8d7e3cf2760c3d3066a066c767835d025e3acc1e48e4f0d8a10344298e6f1f8a07fc7609055817e164a429c55b114e214c827c0cf03fd410e39087c08ef30f841448778a0670e945d05015866a3a0a804c3a11741400e27f86b09ff7194c73e4ff59d9e0d5a7f9c52f0a7a2492374c3450dd13fb609d8f909fc72bb418089c89f9b01540dc4fcb8ca633ca7e4c1cd1f8b0f2482e83c49f6b0c0433f4f23803200ac79147fb8ff6204a5a2c65116891ba630b86e89f67205440988051cfe1bf4381869320e5398640a8813100a39fc31290711cc13ec62b28a028dd31ba472fcfab15f51ba66f886e91cbe15ac30a8fb10336362c2b28aaf156a2ac451c8ec5108620b474681e512413ec66f8861515ee2be472f8afd0ad63ea63298c0d981a3552374c6e91f563ea23d3c3fd0f4d3b0627e86d91d813eae2b28ab29f531ba457d4fa7899a12527aec4950ab91ba63748df09cbf066c72f855a8dd33d7430a85650a7626ec53986e915613e8e2b28aae9ebb0f4c0cd8afd13962bdc5408f5d15f23a7e3298e9e9ebb2bf43048f4d20322bdc57e8f5d15ea0f8432c85b3078e0a243114fa187323bba7c8cfa903713de6329867c9eef006401784449ed71ad42dd907c9ed315ac6cc4f6786021c7a146c28d0dc13d967cb83489ec714ec57e42a78d8e0a9a7aecf5d15fa2bd432c8af69ebf14ec5404f2382763c8a7aec7b315f93d6e50e853b142539be0608e6e9e9f13342c94f3d8b6619446ed401d811200747854f359e7a14ec79a4f498d360f0a79ecad70a6a2bea79dc089004e393a79ac52f15c13cce35d86c10d7a29ba796c4cd1da93ca62d986510c453c8e1e98ee71e2b07341e24f0d8aca157c5034f0b878a0f1c045869a9e0f022404583c69e0b065c7274f018a8214d449b469b86821a6a519c6c10d7e28ca773c1b901ca07fa76cc30108013b5e17182a09dab10a424a4ec58ca63552760c6b50682170435849498b66196483989489b2f1b5c6cb4ebb99ee1bfa74fc3011cf93a56329882b1052201473f86250a8e355273ec2111e9939e632a867c9cdf03340ed87a69c970a247254e678ac2270265bccb70f29398632986210d261bfa6cec3f318f61b646ce46e9860213843744e5f842a21726cfcc7b07e6367a72cc455028513c627086c30caa15c42784e53843e1aec7294d378602087c69b4d279a4e0d32729cf4d1a873a2441586971a851eae10f87130bae1a5634a87aa95932b24598c5650abe2afa564cb310ac22b224ccc649204d25ce4cc85670aca25ca4cccac90ad22662566c5650abe2aea561cac30ac2157c5664ac3966a159456145c78dae171c3584b238aea15bc5914e5184260f0a130c6ab0d4e098242fc33b10be041c1e44e4f87920f1417682a0965f157c2b28ac4958f2b1c2b08b2e9c9b26742e9426184c2181a725c3e1078d282635683c2933b3a1c36f499780b2111a4bbc6d50d6125be4b789770aca26724b7c5690ace2b324abc9570aca159c4b74957958e15a44cb495392a628242b4895692a715942b389529c43282c2b489589c3f19644448efd1291386e523855f149138662b0896a9c2f28e42b08a4697ff19245ff497f9c2e157c2b1897e9c2f2b942b3897c8e3f1c7c3704df39be62bc2709ca7f1bfb15845394cfd87fa0f0a212c42519fa37f2707cae90ac22ab2706caf10ac22ad2700cae70ac22aaa6fec4251be137ee1f38d368bab17546244df58ac22aca6f8cdf10ac2157c5544df38abe2bf26f8caa70aca2b926f4ca111b6715845014cfd9e5a33f26ccc6590d861bf26c8c32d104240b26c4c25f1b11355e15083c290bf0cec1e48d57033d1096212864910be360c6f484250c92217c6c8898b1b3226242418647130219244a7821f1b65366635d8647130216bc324894f043e3a226c8cd910ad236626c8cde9084a191c6f885691b1a364455a4df18c9237b62b489ba9bd31094324885f1bc7280c2b4895490bf085442f4ddb88aa14d46ed86e29bc31fec4144ddb906220042f54dc78b5a1af47444db38b5e183c2e98db3130537162d986591889370e19184189b831b5c1c24dbd89fa30ea6ddc0cd03ed36ce3f888031111369610f8d519aa239ea6d0c32d1e9e1b8a395c72b2021363e1e9819b1b1d367e10987e89b3b084c6ce459d864616726cec3930fd1365e12f8f7c97f32fe44634d8d8ad22aaa3f5c6bd0dc1109630a87eb084a21746cb894f12aa260410f898b1b06363430c89889b2f18543f584250ad22ad450189bb10ba360c6cb8d998c322aca6cbcaab1b23087c6c6c5af17d136062d78e889963087c463c32d069121761e9885c913710d465848898b66196431044258fd6120c14486151b22360410a842513090856444889b118e084c04688a707a6066c28c80d1019e1234758855903721e9c10a86a702762e640c181e51b1910964a7896b1302087c808880710161f5c3cc842509560aca6c8c1a10ad2360c4dd8a03155616bc808821f100e1f5c2e94d8f8ab21a8437c4d8d870a0ff26c0c6150512120c5018a191b0228526c5c3cd06760fcc1e24d898dae1fa26bcc1e702752226015802d1111) (ReplayFast.packedGroup 6 0x274e2b089ba8ed3087c1b143918a8e234c1e9819b078a0f245d083e10512023c6228cb70722274c3b48a1a996f28643b489d08723307450f839113ad31164fe8a87072226d22a3c8d30f4e383470983b5193e02e677088310e4220ac40285af0172194c33f86210a8e3f8a5fdce6f06ad295e1f3840093cf194c1088ee08dd329fc5448a8d0dd21aec3298ee11d0e19fc1528e948f4f0f4c79d819b1d9e0f141e4835705da295c1c687a691a7279c469855f17c70cd41a186af02ee0f4c0cd902f0aba15fc24a801b1af23e425eec651188914662be851897433c140bb83d31c9e06e400c8d788e571b1c1f3872a965f331c6d849e791a6279c577c1ed02ed2a561e98177127f066c49f8e4e94af05dc0678581114f229c43849e78abe0f4c0bb819b1c9e249c49fc1e71fd9249e1e983c51d9e0d5c1c68bdc91a705dc1e990651a05214e134838490070c8c348472b8ca61c061808eba8dd3194c7d985471cc11a561f38d6319e5171605f85948abf37d4577417782ee1ba4579817720e508562988ad882ef05dc57b8df10abe42040bb82150676171410f8a490b5e2fea2e2c2150d5e066c2ae8483205e15ac840817707a6279c2e28f4c8abf05dc10a8335142505de7d18df1042a157c28c856b02ee420434a853b03361abc2ae84830676079438047278aca28e2380c3d30e02275c4d589170b8a3a32380c21f1aa2295435d85c50dc51a5610a83351f6117164158829100a39fc8088e4b1dd5157e2e282150d5e214c840833b0d2a157c4e446958abe295c3938d648b8b085419a86af10a63c320bbc1772102085419d85c5165e157c39545c582ee085419a8f0c82ef05dc10a459f8d2a174a2ccc6d50d62085e2e2859e842b166457b8df10e020854840859917c6079478042159be2085484082170b320f4c0cd8be3078a0f241f082891e6a32dc4f38a950ed3087c3b446c58b8e00c210bc599042e2bda1bbc19b0789085e2cc8a1321021b142cc8f0507a63cec380821720123c041cf835704360dda10bc70121021b142cc8f0507a63cec10b83571742086c780837797e61fc473f880312921adc4698af5210a39ba10bd0810d8a166410b85450b5e1aec733838d15023d34744882b105220d470d88051cfe1f0c1f38b8d0802151c1528626842f16641e9821706ae3b3c0cd8ae4842f1c0435b90810b320f4c10b8169025e0d74767819b127d085e7808ae507a6066c27e8f23078a393c1e48377042d1c0636290811be21aec1e9819b078a0f241f082891b011b1657e85998abe16621b1c3630ba516662cc870117c64204362853f03ca249a362c5990e0236748408f5d0d761b143808d2117c635944e44da185a6038477b4d65843e368470d4d2197c63c324edc3930f451c062cc87011be11e8e3868dc28e0342047ae86bb0d8a0f4c0cd88531b160f141e484f31f621c042988d65148a2b7410f85af0f451c061f08ff520c2276c3808d211085418614483e1033632de65b8ee09feb1aec10f85651d0e2aba6c0c6e3196f20ac41488051cfe404477584830ad6156a2ccc59921021b147ae8be31e1a272435d821f1b022baa2cccf5d196e16646f847278a622b522ccd08107a6066c1e283e10b32359435d8727138d359629889c68b331aec10f8ff50a6216646b28a7c9feb1da47438a86996f1b147d8472b9392087c3958e1b14fe166465b4f2387a6066c791851897c70f4c0cd8be31c9d30561968c149e4716247e24a578d7e1b0452b4e6f845208e401846c58d8a0f4c764839f16633b3c0d583588d8b1b1459886c521023d7435d83d31cde23b42af8a7f124e14fc371882b105220d44028e7f0f8625242018ae907c21b5c7fa4e6f8e5614fc2af90608e57157c70d80a114fd1b168408f5d0d8a0f4c0cd8ecf06ba04bc759872b150e24bc29f80a1071a293a395c3d303363b3c1ae812f1d660f2414486bb0e5639bc1c68fc48e57066c28c855b1e46120c3954f5d8aca2ad25f1c19b005e146427e85871eb905de0cd83d30d5e1aa419d8853205e15745f185870b121e9c05e817703fd3e8636c8fa08d8b0cd41e9819b0d8a3b3c2068eb2a10f1e4c3de508589fe17144bb508389fe41fa840c2151cbd24fe819893e8f8b1f1439943638fee0d8a009c2cf0025418681989269feb0e347284d918d823642243c4bb090d3a1e36f8e8717e53c8e29f8bde9817159449048139816204a2bbc0b50fca15da728c33b1ca21fa23d1c32d0f4533de1808cf69e0b0f4c0158f04842b08546f84bdd87a63f225a2c5751719085610a851907a61acc27e819b0da22f741a1833b0b0e16247c78f230a32161c1e984fd03361b440bbcd67092a14a400d81771f2108560cd83d3042a3fd48304b4396862d145a3506187a6066c42986af1c9e07947f64f65843e4182791c15f0da2359c2944efd9e722fca381c3a91dfa1c0a58ec56f0ae22c7265bcb8d1dba231a60ac21f1ec91fe660a83a98b5e188a1cec21f196e0aca1c8c21f05661fe45f9421583360f4c42986a70d5e141472783c90722006410983a91f2208547378fc5073a2e641c24bdd97ba393a10ac19b042a156a429c19b07a640bc2ae8e6f1e9d0e460cd83d307923b3c79188531d6639bc1c88fc4a0fb0e7437545d7843e175c15987f98f321fe283dc32d043e3062791c3d31e46393a839c6e920db)) (q (ReplayFast.packedGroup 6 0x19ce32986228ccb135433940918b861992002c2ab01b200143be8735012244ae2b480949fe30e347f851298542426c47982468d33131423345178d32145a341c86d1851062e07885a88193062c341403f807e0aac06480948ce70bd433949518ac22542893c0fd0295449607e818ca247133466851218a8a067a88fcf25060d447605d80cf09d53b562618ed4a237120c2ab5117802e445a0ecc1d902c9446610382a50f11445e01684469def020c16782a51ded44561ef86451a05444e07581cb03fd44460e58ee6a13b043484e510f81d607fa886c4cb085e11a2005c00b2217003c41150dd8c864372884c4c10cc5441e031806506d914ce33e85330ed1441607182869e3f192478f510387561e8a880c10502c543fe0eb81649aeb15fc6ba85569a870f342ac855d099a10a47868f0a8b3f350c349859e9a87350c37050fd83da0eca87dc3cf06b91bf635e86590df943e635585590aba10dc7d350f7899a124a87ac6af0d52149a879c9170a7e272a856c6b72159308e32a906b1e721fcc1f08815184543c626e843f183719f460d85d0a1df194c2ea8769093a19f26d0c4b3038e3682876c3e104920e02875c80110893b7e1ea8edea1d30f5411d8edea1cf12442ab50e58a0214a279ccc091e7241aa867c38b1dc93b7e1c58ff08fef16bc3fb8809219e174a66bccd70c41016e02d90969077422c7b18f5f1eb61b1c41d4beb8d8e2fac76f50e39f0a131429150e1853a0a4c0bb4f1b839202240788f1aa1bf0714285909480db0434036468b89861a2c781801b00a60aa424a44098822102437c4fb9838a3ee286ec5bd0c71436e6e983651c5143662e1901ea1af066c86ac6af0789092e12585eca1a7066c868c3d30789062e0c586e0a19f0ea410d8289058540761e8901ca19b407c14c8a08a03f191480f4783840a1e0c2f442258d860892332c6410cc904be1ee812e85530f44154409581b2025284dc3cf21352e660828b98a0fb1b4c383907c8f43018c3d0472f8f021cbc03a8003049d0c768548176861f0c7418780d2a197012c03d506387b6418a864c3db0df1431e02c8444a18b0ce41ac502585260f1a51fd0250dc125764ae8569147d43066ce857d2181430e0ad8186a18314ec57b50bf9a2631540b58d6098bb026462e50bd811202342ae504f82ba14a484285269fd73fac82750bb811202340608f8f181d42e60a98384a16f1a9c3548116803b0f4c044808b0182030c7ef801c8b8317041158257067a086285ac2570431180e30186b0a167101454650078aae157480381d501a542c62ab8df0a117422c5294b35817a315a591c05902752c7e5918b1f166942be01881971e15400e19d8fdc90af1b6480146718ce2215a856c33320fd42ae2be813ea1530f4c81f46658cca18e2639c6d518e53d76044808b07910176096805c9c67388c71986fb1c692bf67ae8afca12f023484b50a783b60f12852c3dd032e04ac0dc4b278aca29ca0ccc199164d31be27e8c6ea1470b8c1748638a1430f843d9509f9b52330c1558e06a13b07440b0509b866a0d6284cc1d1021a057a804c3352011425e2148030893312642df84290bbd425607b814aa1230c7c16550699ec63ccc7a6908b10520cb4834508f886a124a846c3850702075c0b0508b8a7629222e2c0bb0b8942267a7855c8cef0bd433b508589a2118a81ec6c720790e1e1c3837ea10338a472386fb1c9141ce282819920e63e9c2ae50738aae156424a81991d6120ee463883b207906560ca8558a0cb1b5c7f586b09e0314ec7805061870a0444358504f8db231ca7fac12b00613fb619b833900613fae19e833f006132a626384e8963f15c458f4ae599522b927f1c15f0a4914f6499853d15f5145636c8501067e1ac227ac4f50aea14527b1cf6316353f7636c8eee825f04bc1af4f5f9ebe2a2a23fc4dd08fd2b9656b857515c93ece2b6893c9e77042408586b09a5b02fc8274bef839e164a3b3c2090ecd2c9e282855890af1af4593402387be16f432282990c72008c5f7819b10ae0f1c17a81db1fbd008e2de8645053218e431e84cf011a1ad474a80230d523bac6968bef853216f4322863d0c72133c5f784929e1b0fd47ee4d2d9d2a0f7c0cd8857078e34b47544f0583260f1a775c64518cd008e04683df1d860f0c0c9819b07ea034c01184929d2b0f7c04c831d058d2cc61e98b3106ad3a36571853712693116622905e9ccf0c140094e618a7224c2725c6531c370f9c3d94dc38a82246a6d9c541122d36c62a0892e924b15044924da58a6a271a6cec53515b9360629a8a7c9af32b8429b89329acb14a47f585229ac726fc2ba89bc9a4316bc6214cc78d761afc5954cb7833615725f1c1df03563f1254ac7071899249e178828691a7109c23247a789c613941de47698b5e1882374cf330dbd02e60bb81ed0171151e0a38d60817302e419d833511a6151c5f187a71391151e2a389d2817302e43748a9507691ba6493819b076902e605c88d30dd22a545d085af11a632dc3b48db2996f16bc3b48a108f4f28446d28a468dd31e9c1e98e0d0d761b8c4158829100a39fc4a486111c1d151e2b08a03043e0e466a88a3881730e4464f839111a6151c1e980b90dd1311683883a8817302e450c89d11ca62c5205ccc450172275a622c5af01721da450f46e9950e1ba44da4ba19392) (ReplayFast.packedGroup 6 0x234045808907963c96357855c971b038488c46838d062e32777c08701163d4a3d0c0c521750b6616c87a099db0f347ae4cd5811a022c66a4c0b9fb218ea602c08b01120cec7614beb818a030c046808b18092ece1eb901697630f341e34b9d811602241e7904c971f1ffc7bf83f0971708cc097444d8c9211324cec99d18910ade1e882b705ce0f240e980d296f716f401682990686407c7e78ec3099e06742494b6b811602347e74b6185320f4415482c901ce3c0a198c3db04660b0a08ec331023a0d2a57dc6b50d3e1a74359861b04da181a50ec2f50c711e6e075874a8ef73c94185445f81ee0532105c20504160d22209c6c11e7e231a189c69706910b1e0cd8d8a824303a4035c4c309d5001603586b30d6e001448d854114390016002806b1816001429f86b31f560016002806b0d662bec2a08928800b1dec03584130626001449a892d0d6624cc35a892b0dea1bcc7a68e53105620d448b87f30f8604840f6891f080a0be416582c704360a645f98db082431ad449580e301322484221843f16da0c945f5861108bd00163bd806b02321a8c37a816d02e2046c090800501c62da45af8ced035a0dd41e240058dea1acc35b81ed037200141b08eee88271acc4928ae086271dec0358bb30d6a1acc189892b176224ca189c3610bc2046435a86b302da05c408d8121000a038c5b48b5f0c3609c413d81ad06ea0c4c5b28b6316c22dac03280810f06106c454845116dd001637a81b90f360a145af8b5b04e209ec140841300fe2d945b18b6716d601943c180050bd11e6e5c58b6916f60a0c13e8273173a2e3c3cd8b9497671dec03581190dea1acc35b8bb3126605b40b88ced01c607b40dc8eef876642645c54ced8d661adc87e8b68976701ac2a086b512562ec649a85ad1e9a20ac3f9883a97530a6463d4b2985523d5241dcc4312411dee03586b7227620ec3bd8dc2907744ec2a089128ef701ac08f82f38ad22482035c2f300ee1dec8a086b5089210a4142841b00d61acc30d827d04e60a0c2f08b8f172a2e745d38ba9040a0b4425b824f1e5611623bdc2f3050a1acc03582f300f21ad430d877b174a1ad456c843f15491dee5d2846d08ee2e9c5d5845f88be13aa192c47b08fa2eca179c2f3064a3d6c03581690d6a1acc7af847b0c3617e42f9827b050217845cb8bb917222e7c670877b006d1686102852385a2093a192c3250a45161623a84431761148e35a83bd88862e92192c47b05e70bcc7ad8b6916da2d8c03586b50d66186c2f086f50de609c41408b6516ce0b44102824f0efa1cd45f5847716e20c945ad82cb0556025421f89cc864b13147ce42f384f62da2035c2f303e601aa189c6ed0b06138c2d4406b862601ac1de82f3064a1a8c37a86ed0de63d741e283c30a4616142c180d31eea20ea291c6f50d463d7434e86ed0d6e1a8429385a902b205540f390e3033e0a74212855686270ef417981e105e61a8c37a83c50002079c29183c31eba0c9437683130b52138c57180d31e9a0a7441588290b4218444028e7f12922b6a189c69f0dda1bcc350831301a6404c6ba84cd09aa067c31b8691005633b2189c6ed0de60c4c41dc2ef0b461a422d0c6b31b3a2ca21dec2f3064a20ec1cc83bd00020bcc0f083250d461bd437686f31eba0fe43d380d30b52134426a86111eb61a4456d826d050616848a585e716ca11ec5cb43bd83c21a7435186f50d4201ac8188eef0b060bc41de483b85e6078489b800105e60c9408c86ed0de620ec8348ea90b461a441408283030d41a641d82f30d3a1bb435085270b52184434c8f5e90770bcc35186f503ce20ec83c8fc49ebf2fac7adc6b508852fae5f58bb1174a11d41428b6c97d711b423d8ba7050a2dba41dc69f0d3a1a8c37a86ed0de61adc35083fd1f8a0efc18982f50c721a442d18527084a400466f45238d662b82179c3250d3a1acc3508f3500d644dc29185270a52134489e82f301a5200e3608a3e85e71bd417983ab07ea1e8a179c3130d661a7435186ed0de63f0c348864f05e60bd47be91452115148e30886b31e6a1a7437686f30d6e1a840a0815b22923d6c4018523098a134c348831b0646451c41d48038dda1bcc2b584d5098e200c5f54f5b8d663cd40ad908b0d6e3d6c0a086f51ec641a41f083e722063d7a8a4c6b31e6a056489b806b064a1a8c37a80d322920bbc17a83c2a2930c943598f35226e056403580d306261bb4379914897d71acc5f5908aa29711b45dc45a18b422dba8a4c4e90d212fae3598f5f0d6e3d6c1968beb1ec5438e89e806b0d3a1a8487180d2864b07c40f7832500f2046437686b30de63cd4861908b01e21a443279144a28f1adc3598f5b0d6a275410f8b04a28b1acc7af86951ec5430e1cc90c2a287013c7cf51418d6a3e7a89fc44316d944f634e86a1039e072c293513b8d661adc4c4ca1d1266047c4c451398aca2ab25f5c3e717d544de35186f51eb901ae34e86a100d601bc29451358dae0e2277ecefd20bd44ce32285c30c710a362d98651051944c61d690169aff0a246bf512f886a153c24d50a7843e167a847c2951d853eee00c8fba9e2f037478b4feb9fd600c23bac4d5099a3842183c1d5214d0b3e27e908e84470374167820700720a941838775044500860178027004200641e98f48a23f447c78b4d558ade3552896c56112d9))) (q (q (ReplayFast.packedGroup 6 0x5fe8a38c9282a7043463f8081015a12b401c8c8300ca02d478980bf018e322c07a801719220fc464b84d1098e323c6498473179243cc0a9807a818f043463f80f502fe09bc78980c709aa133c13f8c96818f09bc789817f03b2043463f81bf07c200e464180810222043c056802b0bd22de406385e11ffa323c1bc8c8501660dcc30e8633192e324425e854d22750de60df80ad01ea00b41048bed1ada064425b877d0a8a324479b849b0c3a0a421b9c0b30c6218cc358855d076d031e012801f0bd2034c1378f1302fe07640868c7f037e00e46418111021e03d40168373018e122c64883791fca3ab2245c10d18fe06fc1378f1301ea152c0c843b78a3e1652063c17f03b2043463f8039190600b40878111004a007c2f480d306e609bc78980f5192e09fc63f80c706f3019430e86330ece32121b9cb7906e6325c25e84b9191e324465d85c70a410dce2f48b7906e6323c2588c9306f212dc64843798cea139465086b10a3e164a1b9c51d197509be0bf81d9021a31fc0df8039190601940408111021e02b400f80250bd22de405a84ad01a609bc64b8373096212bc6478c910a3a3ff4886437382fe043463f81bf010202b401c8c8300ca076405a8025003e17a425683558206034a137c4b30205076600f80250bd2035406f80d30992324a0bfc10d18fe00e4641801f004a17a464c817f01aa037c0698c93098a131c2618c8f192e32442a6913d17a21f3c2bd417f9932043463f81bf0072320c0328081015a09bc15a80b50e821f943e6817f0a0e076464785e704a7442c22c41d98a0e043463f851d192e15ec2a2854d0a5632420bfc10d18fe020405681bf0072320c03282b50e8a1f9c016817f192e07642f38465191d076637d80ad22121874129417f856a00b47f78c8f19120d540bf81d886ab00e464185e7021a31fc04080ad037e0d5215ac10f021a130425f84bb192e323c6488ecd221909be64c803919060194086802d0bc209bc36a8253056a12d425f8c931f8e323a15ac61d0bc2326463f81bf07c20204056802d002e007c3a280b50fce3c4c33186fb192e0ad43ba86f71e150ad60df80f50bd23f942ca4253821a31fc0df83e10072320c032810f015a00ac129426f8bc232640868c7f037e0f8401c8c8300ca044408780ad00562de435885c304a702cc642820904a60a4430f8c9117da00b4256849484a7020405680f50f1a3cdc7898f61032212fc25d8545191e3b2c64840b399c60a8201cc3790222043c0158b7904c600e464785ff0c0a1ac201cc111021e00ac131810d18fe02b415a8253179202cc01c81c1192e131c135c473192502ce06e826e80732de405982531792326425f8067010209ac01c42b5856a3b1a01cc8190072099a15ac025003e17a40698473020509ae5bc85e902d2059436a85f10d6102b616682b5193200ac056826b0bea098a135c0ad04d6321c1698372856b02b416a826e84ff0fc464840b38bfa180a057cfbf0a0a1652056cc8305ba322c1688c87004a02b400f8946815b320c16f8c99099e32442698c8f0846135464b801f05ae32141688c8705ba322c05980af015a03d40168017004a1a6c1df83b718fe15341f887650ed61f74245861d056a32041028717007209fa2e3c4cf0c5e2f3a130c33d04c2171a788c2e91e953bd677f86889a33006c03d40df81be3d8a13fc27f179117a67b185e9039a322a2f4c5e9039631f22f4cef521fa320c1b28f110eb63bfc87e8c8306ca06ec68c85e901ba320413b8c86a28b105c5e450c181ba3d8a788c1cb039231f47888c7e86e70dcc6454f63a0d22f223e7c7e50f9d3bd60e584169d8f094c5e4426b84d63222695c50b192932ee26984688d1f03bc347426f84da321a129c26f1911003664382811911002617a84db09a600a406940078386018c1b280070e823d043bf800d04a5001e00380091a55197e33d80e1059a0bc41768c83190a3bd46408d6d1d8e4512307c2cd05ca0b9c6418c8b04120d94129875919750afe64c80d1017a12d425f84c10976324c6478c971922117464a860f0b86024415f857d09dd183e765857d1d42183c7b1865f21822c4a8a8c15f18f93efe0ed86331f7d453e33d830884cf32241338c8084f309e4640514d809e11123e8c7cf0fa23ae477f814b001a093a8a5c17d191145262868c9484ff09fc644514788e232528a2c2a506110de61bc8c88a27b142464a512f85321094266912e86e70dcc644513b80ca1d1c41187dd001e122a5f6c08317d9440e1df8c7e9deb11cc88147f5854a1fd21ddc2d100ca208c3a28ef5040608243f382a3190a19841db83bf0c3a0eec7275103979209e613c8c889ee331f420b8f70a1fb09c464450f383ae43cc0af8017192a11c423a8c931d262f22879cc8902ff05fc871cbc9217711d464a4f9b85ea3d7c33b440d83763e6c0be810d02ca31fc0df8c8b081a163404b508b80be323a834c285191110762f3841d097e11627b6c5070a3a22a464b84ef09821bec0e38f6c98cb41a463284731cb541a6235846f18e914f629e85410a7624a2826c3571dca015c09b50318a7e2bca80bc64906360cc27bac3d11ee9404e87989d48a4314843584fd9922e253c08f89a285b3020c16c4fab80b204f27bfc05522813dd676181d307853d7e35686310a2516462c887a101a53cfe2b48aac9e57) (ReplayFast.packedGroup 6 0x76406a8f191e8205a41b28c8b081e03bc0cb81f681ab003c63f802d01a902c67b190c1007231f40e280ab191e14440078c7f015a00b400585e7193202c406ac083010a321464884cf0c66067424d40b1807231f405681c50156323c28880af81ea105c78c400ba01e002c22c400f8156323c01c8c7d00c602b404081bd21fa320c0078c87015e43042f080b1192e144425e87470fa6094a058c025001e321c058801f0bd2035406980ab191e04342588102821b00940078c870162007c2f490c101aa034c01c8c7d037a02040c48063015a03d401680171ec21d8c34d8191022e151428085c4801f003c64c801f004a17a4174811101ab003c64c80ab01aa323a057c00f193202ac64780af01ab13240bf40af990e00e463e90fd190603541b28c8b06c202c40c4802d002e007c01285e9021a00e463e8b790bd2062485b800f1932321c05880d506c243f46418365191632240578c97004a007c06990c1037a02b4040806302263d843b180f519a618cc13f40af804a007c069802d002e00ac669890d1f36101c34d8c9b015e0f22089c03918fa43f464180d506ca322c1b08c870162003c64c81890156323c0168017003e00942f484ad096e034c6488cd30c66043634d851281ab321c05880ab191e007c01285e901aa321c860811281ab12b42588354816343040078c9921fa320c01c8189216e31f40de80ab191e02b407a85e901a20bd41778c8b190a0d940868113032212f42a28c9721ca1652007d0fd190600e463e81bd0156323c05685e7097e003c06a8c872182052c1b280b11915035600780ab191e43f464185e7007231f41718c852292183a007c0ab191e43f464185e7007231f407a801f004a17a400780d501be034c64984c70986325c5c78c90801f02ac64784bf21fa320c2f3803918fa06f40408063015a1d143a38eff0fa6052c0a68c8704f2017c5e4800f000611640a38818829b00e463e90fd190632240558c8f097e06f4056808100c61d1477f85e704ea3384640414b8156323c25f803918fa06f4056808121fa320c2f38250822b02ac647803918fa03d400f80250bd2035406f80d31926131c2618c97177e3242089c0ab191e00e463e8081037a03d405691491e8102ae0a9826f007231f40168b79015607140de8c9718fe13440898115103d02ae01c8c7d029a0d9464580ad02a6178405580b106c217a4644814b190e102c1fe414b82a6052c2fd860109a600b400b801f004a00ac5bc8c9b08c1052e05690c10156054c2f08bed190a00e463e814d06ca322c64c814b07760204881414b82a617dc2f78c99005a005c00f802500562de433d8c9319363f1a058c2e705da321c64290c117d902ae7b18039082e02ac05884ad02a6178401c8c7d015a03d401684610a0e0ad40a5430b99163274642425d807231f400f80250bd23e1c0798c8b1ee60d946414153805a118c01c8c7d015a03d425684d10996131464b8c911926071404280df02a6097478c4153807231f42688d2b192d053601c8c7d015a03d40a684ad09a2132c2628c971922324c0e2808501be34ac7a0414d9ec6054c64390c1005a118c2f08461007202b420b814d056b3ae4397826f8bf2320a133cc9520d211f45e4414d807231f407a8507082e053212ed0692289054e01c8c7d01ea00b40a982e505ce0b8c6418c8b190a118423185070bc2329c3ac868882a7007c01285e9022303bc069410d8eca1dfc10480c786ca093201cc039018e326417782f5021a043c1e540c78072044464382e305ca321464180c70efa054c2f08d6c82a7031c3be80390222321c1728c8305c63214104908b007203440168462818f043463f80390222321c1718c8505ca320c10480c701a202b407a802d1e6e1d8c14881910c3a187c2a2849b192104461338c8f0222320c8348bc900c2043463f803905e2322c1758c852182034405e80f5005a17a412e82b508d22f640aa81a102a60ffc0fb42678222320c8348bc900c2043463f803905e2322c1758c85218202f407a85e9097e2f640d0815307fe3fa46444153a18244641334111a182031c01c80d1021a31fc040802d02a6325c2608111179209e46478fd7218209ba13cd0c10bce09be6a782788223031c032810d18fe020405687410f9a1d1477f85e90222323c2f3805f04a2003c001836108b22064283816902c9044601c80d10222043c0168b79103d054e7b1803901a200b40a9851d08c1031e01c80d1021a31fc088810f005a070464b90691792031c0a9d0bb191d031e5bc80c68073043463f8111021e00b45bc815306e6323c01c81c1192e031e28e8eb508d100e6012801f0bd2054c069810304de32643478c870cf612d406a80c7191600e4641810d18fe02041dd8373191e054c0168fd684df17a40638c8b0072320c0868111021e02b45bc83b70c3a09bc35886311ebe32141b082091df21df479b829084df054c1bc86750cf22de42f4810d021e04440638c8b076e10346488025003e034c06a8c7f015a03d41be826f07fa0ffc18a8c8706161e743b183f1192e147c057437996f2043c0888378881b18bc319826f0d610ede0a980c7191604440878b790cee0de67fe8c8f06e7009400f85e902a6034c8a3810284df0df4289415382a641a45e480dd0019054e0638c8b02a632241ba840c82a7054c26584c3191e)) (q (ReplayFast.packedGroup 6 0x137e7f989290a6e2b5a263c0831e8d12fe07781fe84330a7c10c44bd87a6066c72744b5850e0bc413144af8e120f541d183570d521baa24dcc210fe1122e32a8e7c891315944dd40ab8c8602aa189c21f0fe61e9418985d288d316ac3498c030c7105d6031806102e9118621f8ab088930164683844888b33fe4230441d803200ac09b441b817a36ea20bc1330256085a206c983125a047c50b440b8e1e31c2203c65307510fc62618492877712e424443b780ae014c0dc438f84ae3f721bec10b1a010de61e8829916f6008c6a943738c8a345a1b8c333215a1b121adc107033d0d567fc8464848b1414281824486171c2c82d42eb963e2d22174c58103290b961d2812e85c7191414c83d1059108fe099823e85c3192411a8cfa857f04cc00542b5918e3b7467942ad8cd2199a13fc3db1fda0d7213cc3d5209109d61ea8edf00ae433a137c333071e04c41ad41738dca05cc3918832809b015c026818684d71aec578426787b608cc7f8426587aa0ccc76f838b04ca106211fc23f001509761808ed9208619fa129c987023e286a0d7c9ef13ca137c4e14185830a06bc29f8ad684a30234266883e83b31bbc37b8418835f0614570419d9abe34440b58c5282ff15b4595415396662c7459f414d829a24ca0a8d0bf02a2336c0b88bfc82a305bc0b68be4829b2f7c494414b98ca11e463541458b5a306a08bc3db067204ac8254115855a3e541a441138d6e4322088c6510cf902be19d80ae821b192c2ef41038c9e4372057c3d3015d03ce07e8d248163191489982c30c9e307a057d02f196e0c1c7a740ad8c8a0a6431e40a98966071c39e407585ea248a037c3d9205500ee07b83650f05003e1ea90ce801b0da433a84cf0c79002e19a90fa800732548348bc9000611f40814007884e1182001c00304ce324a001c0a9021a323c262806f20d22f2400690fd190643042f48003015e3274642800f0bc23a5c646803b000e1f6c396877f00ea044c77c4007821a323c262800f0bc2118c20d8007192232642f4806f000602bc64e8c8500162de4407854509d63f0c34385a3192e070463f8e99035e067a007c007192232640868c8f098a17a40378003015e3274642861f21fa320c007800d05a235b43c287bb1ef61982001c007192202140868c8f098a003c037800d21fa320c16890c10bd202b45f68003061502b68348bc90bc202b464a4003801e003487e8c8305a241a45e490c100c2002c2f4882304a2000c1b08365103202c463e40af991613142f481c3038e31f464b851d0b46164a003c10d191e415c2f08c99015e322c0868c8f1d5e003c00690c121fa320c1688507000e31f428d842f098a41a45e48b79103e03cc39787e51ed903ce00585e902d2057c1b88c88815f043464784c500de41a45e485e9193a415c0798c8d08f63252007c10d191e02bc649800f022e326425d9057192102be08a8c97001a43f464182d1218241a45e48111015e322c0868c8f00de12d42578c991922023475441178bd20434647806f001e326425d8c911e3a12b400690fd19060b448609069179204440578c8b193a0afc757400f822a325c00690fd19060b448609069179204440578c8b021a323c037800f1d51045600690fd19060b448609069179204440578c8b021a323c03785e90966130425c8c931932324417a8f1c82230434647800b0bd2452c0b0851d192e12cc26081111925044e1b0800b0bd205a40a29150822302a464c410da0d2438a079c4eb01223b5206fc2a30611035603780d30052118a058c16902bd02be63e81c31ee102b623a847b191e3a5c64640ab8b7a177a054cc9520d22f24264847b08ea323464785f30b1d00e621384da803f03cc788400f8016009c00a8029011a324425b8c8f0be63362005c02d0156323c0078c7f001612b425e84b7192e0354648400b8156323c0058c970072007c01290691f0a09ac5e44039821a02bc64180ab191e00e463e80ad016202a40888c990bce001c64582e705da321c642865f1ada324c3c287d317a210746488e91191902a6068810d015e320c0058c970156323c01c8c7d01ea02a406f90c11926321c12e82e905c6054464c8c850eb6179c77a4111821a02bc641803918fa02b407a82f505de322c64281c306ca3e02058c10d015e320c0058c97001e31fc01c8c7d015a03d42a98c91010a02c40888c9905ea322c0e18f6e822302c40078c7f0016325c2a98c910a8a04340578c830156323c01c8c7d015a179c0038bd51916187c1768c8481630344086800b192e00e463e80f50152037c8608c93190e097417482e302a2326464287550fb2003c63f80ab191e15142a9880d192102be01c8c7d0156323c8a49069179202c41728c87218200e463e82f11916070c1758c85010602b405740b1816209cc5e480ab08e6323a086c0ab191e00e48a48c7c81ab154c24940b18016325c00f80251f0a324a005c00b21fa320a005c0d5193202c4643800f18fe02ac647803918fa03d40cb800b05ce322c1b282e10f6a3ee2005c0b1190e03bc0558c8f01aa32642f3803918fa0714288800f18fe02b400f85e90016037c08a8c9306ca3c6c6458c891922102c3ff81f702d21f42005c0ab191e035464c85e7007231f40e28511015a002a06ac0b1190e00e463e81c50156323c288800f18fe02b407a85e905d2) (ReplayFast.packedGroup 6 0x377684e83889b773da42ab4d7987c22f226b6c3f3072636226a7c333001e353c08283849aa71bdc846426f847209ba6a7cc891dbd35261e890cc9a8f0e7c84d83351d9208a411c8d170d6e0df44bb8599082e170c0948d3892ef0df44bb4673851219ca6a1c4ff0b311de64148e7f10562014203877920bd34e619a83cd1d920e7c11c8ecf213634ae08381369a4b19342054d17866a0e7c8314d018c9e428267fc3e70fa533ee0cd83d3066a2d3c5f681db1f891dae2be876a99d3124431b4ce18602295a336c66b0cda034a638cc711c21336e186831901a532ee0e58164996f02fc06781f6861f064c187425984b233a2653d09d2221325e1808210883b4264888435d883a0d72599c321192d00060008b3290a300044284089800202224f7c00113dd266e000899a92c700044b14185800206123cec0010f39203e000880e902700044094669800219a22f8c0010be109fe000827e848b00041224251800209421bec00106f9085e00082168b3300042cc44178002105a1b8c00106e10ab600082ac801300040044ca180023c7202dc00100b5007e000801e80eb000403a42b780020ada64ec00120c9326e00090288b2300042c84c998002326a64bc0011f0532560008f48861f00041874c938002350a648c0011e351cb6000872c991f000484b4c8d80023c32645c0011fd91e9e00087a699130004737469b80021a6a61fc001187d321e0008c9c990b00046f54c838002408a5edc00117b532060008ea8862b000418a4c7f80023a3a069c00101a500c600080308ffb20143fe4c7d87a60e5c18580b898e33abc3034c6b8d6e0f7482d4c2786262052578c37521fd0d9e1b38c3494130f4457840a5853228240564053814a309c02980aa98d30f4c86b8cb698cb0e947594c5d80020f3c0cd8c5d205e04cc5994c63902a3ed2630c00112c6439c0184c5d80160cd41e7819b076e40d47c84c4390e2363c316885c98430f4c8234c1f80023e6260dc12917f52fb611f8bec97f700045fd4c03800208a473785c9133530062b990431f6917f604c85fc82070a240814bfd8c8a1be25f6c00110ba40bc14a896297cb07240d581f697bf00040998ff497bb11bc6ee4bd98b662f725eac2771d652f4e12082ca97a338e46e985e71c912f3e3288fb497930f4c6a34bbf8ec2124c2a2818c971f09ec005452d8afa14b25c5c6b50c963a620b9c53902e52de635e865104212d5e1ef864b1a052d5606e8cfe96a3436c6b04b4f866a0dda5a4c70b02252d062d684550ba2419c0a14b3f84363aca089c64902252cce357896316630a7c1e44b2b80b23f32578c299206a0f1c356833b03b63adc80f43c187821ac224ec651093a19f2044c08918012b5e37685a895972b2c66080e119712b2e06c80db1c090b3e26582cf1d5d29760278fbc93df0224742899b06b50b6607b82d893cb0f441e147598d7e1d620c2c8571fd505360c2814c93371ac44b1c5050a0600c24a3ce490cf6381a499c4352159103e2b48ab083fb07340fe42d983860b62077c0ef081e0ca23ddc7bb0a4d24a60e785a8851b1af41464925815a133c80f476789ca1a422fec3d105323d4a0b5c16b0bf919be3b389750ace2b2a063c1c306ca19bc063485181162142491c50b0cc5127624e8620909339ec7408cf2907f3bb480c8f2882030404753480d891e2032411c569156920662b48aa490271a6c7e2480f818a123c2ad855d1d521aac31f480d8afe156a300c16d1c81037e7248da91c8238e406f8dd28bff18042ff47ff871a41d23f8c5ad18851f9e14b85cb21691f9604a8f211e611f762b289708fb3133c24947d388063d647a647838f06262a3e8c9351316047c50f47cf805a006c09e47cd92c6158c2b48a768203421408047bb82fa072c0c547b58102153425c85768f3b089c11a80308f0b3b447d5418b831607da3c1c56315e11dd670c897c8ed713f429347678aca15a44cd475b8afa35d430147598d821aec52e4747963e2d022fac6c30be9031e16e80c68d170f5c89840e981d21a2a347c02b0d1d1d061ec8c5c8173173c05c41d5811207521aac69f06a90ebe38483ae8e7b0e945c5431f863e3c7a39ac17b22251cbe0b690de802b00a400a46718dba19c2344c6490d111cb61e990ae8def0cfc83046c58d7e376a347c01720e5154619a8b3083ab07542a8401d802e2f4a00ac015003919c635d86708d130f5c84846778a2635e2334c6370c7a134c4244667876223ba331c1bd224d037e33180df1985198e102805f08e631542fd82831c0d037e102805f0efe1e7c16f821b0492198c703828701c219ec06f8f88888f015421484468cc711cc1418c548297052c632847508e211b4631414b8296198c23d847718d1198e72a847d18c1052e0a58e5686ab1a9435683548caf0bf432b867e82e7051c0b9466187be113232fc7070dd518ce0b0907d02cd084610886e08c5f19543d9460588d618121d7c6cf075d183e35a8d388a8f14e42a346058b5a17aa0a5c14b1cc5180e0c584eb0b5118063008b510cb22d52300c6530caa2d3a2ffcb5316b219445ab45fd80fe018406b8d488bf71df439a912b1ea117d62d986590bd917c6803848f01a617a62c481948b8f0f4c0cd8f908b8b16b4666857ba1d6050a290c63d0c6e147e17786748a3b204c33e41458caa0512289c5351249))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9e385876692cf0f4c5a740a587a20292077c2e701dd1a2e384868a8d1f00b4347486b841a44a201dc06500751c6e85e8c928be30ccc82642b7810e0ada2e8c4fd0be116e63228b608b63037488f443d9e0e325220ec6c917b1106e1ef86dd07660d8c6b084430b3238c21a3c01d02361b741d986110c1a106c2f0841d068e2c0c2dc8a82868f1b04372882b100a1fcc4148bf32036348460b8921068e2a9220ecb010886077c71881650b32358220dc6e510561fcc50c896706db34845014363a20210721a3c0430f5a0cb4883871a834b10f42d885d08237007409c86dd07661784689860d112e3d5c2d781390dba0ecc68986e506c620ac41488052036255408d81a7034a330c6ca841b196e0724642411b868e010c489897b12b621ac08d86bf06d9255609c8d1312aa246c4f98a0f034a151c84c8d9492cf28b44fc8a2b1ea2280249dc70b13311d661e88966857f01647ed42598a82247a00ec611003a096439e82bf082f07cc6a642bf803a099c12c873d1075096600e82330016345c19a8b9d04ce183435b861112ee0afc095841704b21b7433b8b9d19f61d647098e010dca38344148e7f12761de45278add168a2baa4bbc01d0c22099c68b883a8b3310fc4d78a3884b325dc12c8598935f24840a38aa492cf3dd467e493b81422942470c43f12410076306801c90772b1c207401d8c220072337cd8d15563c8c75643719b623c442a085af107505764c58f231c1900760ae801d11da0dc4207415d803a0dc40ae8a5b074a2c0c58881618b5e2cfc744415d9eb200761b8866f0dae0ccc12f838d07020e140eb815d07aa3b7c72b801d11c226ba0aec66f06661b5c1c6825f07020e140eb83e106e21adc0ae81611aa604142d5903b043639846638e4d19462a62337c371136224ec69c81ed0cdd24ee730893b01722d3453480a1153124ee730893b12cd26c64d88b9d1a8d26c61b889b1109202e458149b192ce212449dcf4714a119be0bb866e909315044984371909224ec1c68eb3173a0f3c1c68ee504520ccc36b825f067e09bc47686b706e2085c4f78e4e927724ec42449af9dbe08a413a800f06fa09d419986d7071a097c1c08d4f042e117461d86651a79057619986d7071a097c1c286b702ba25768418b9d17f524f62a0893492770ccc36b838d04be0e041c281d7173a0f3c7598e5710db0ccc36b838d04be0e1435b815d21063222424c86d0eb2212449d893d2012257436f81f312ae1de44b9495d83e63d7a49ec33520662b1a49dc759074a3acc10d89390dbe20ac3f98b1517e62c1a49cc53515c5212643686b712ba24e449d8d250eb21b7c42488350f8624f451b8573136124f641887210ca61de451a8fb5135d24ee49c8acd03da34e249cc7590a6a150449e893912761de47a6495d90da3c040bb8d39159a212478f486d9eb22e746a3886d159a212452580b91c962572424cee10d7627a43bc8ee1106a1f0c4188721150e27444248e7693d33b8441a87c31ea627a46708a96959b295436086df106a1f0c5668a8c90db15046d98db1126a247c48e83010d7621b2725ce4b13553d8e0bb8d4c9ec308e402c835e9ebf1b7479a4f59973a3c4a5fdc3cf17f53d4e7a88a829c9728c474f8a54959b15cc4eb484994ae19ec4244517828e145c3664ac79486360c6c28e4b13150bde14982f68efb2b34563471b82360db22dccf51160d0db63d681470d9a0db410282dd049e1df438a85b909ee1c6a7a8c653109108c6118835c8dc73e8c57b4539925a0cb446d86c10a72354460b86e3008620ac41487ad220e2b6c08d81470d9a0db410282dd049e1df438a85b909ee20827a7c19b1f893d2e32c88489e93243c80d89089e8f028458c4c1b874a0f3c60d909a84f308e4098827891d323a43584e619cc22b7a3bac7750ad2158c5534a5b8d7e1b0452d4259852a0962170c3df01360b827a0c3071f89264e35e89929e7f0cd44a44c8ba06224aa037c6470d6a01ba560cfb114251c9e3938a4894b329e411c822914b10dde1e9869b06ed29e61ee8f4506be04cc6454a5987ba2f7c64583589317208c4c5435d866e0d72521ca390ad2256a4c9c6bf0d8229624baca4312ea15844c94a438ad2158c560496794f215a44b34961948615a44b04a3d947a158452f4f378d761bfa207c40f130d21b61f38a5710da417a790c3e720bd206640c897a9e3f29242b3895a9e3b14d456c4f1b888638c2789c3a50d6e0cd4759909b045208e4094821712ed3c462a0892a9e1b15844e44f0b87be183a77fcf3b026d14062808eb69df31c3c7454ef586760f4c4a44dbda002359c6de4e1983da386276ed13915e93b5611e822b00613b362b5911a97a7192c5e94ecb87ba40fa763c5630ad22af228acbdf0ffd0fee35a85bd0a29055e0ab83fb06fd3ade36c904e8fbb1f7457a4eb58b7e0402756c56115cd36366c689808a732b6c29c892c9d533cfc4c14ea786360aa274bd02117913a3e0bb85c903091f762b387dc93b70f341f989da8bd313f42f44e85912e087c7ec4e818d56155a737c0bb20a9085610a8af29cc70fe41fd80d29caf0ccc1ba8161020a0d6272ac5690ac225f2179c2f31225386609c8d129c232be42b28ab087070cec1f983831b1501d60f880749b7b15f46de43718dae097c1cc833f0d6e09bc1b8433f867e42e26f5d06d15e5) (ReplayFast.packedGroup 6 0x20142d7901b0baa087441080fb08421d3c652410f8a820282059c2590143028452780a114860284059824b0166043c00e80a10dd220ac402811b0466192c1ee8eb305020b0c1448a511e52293208dc6e91e662944525877914a902ce059810f02ba046c050861502e5046e35b8396821f0284087811b0497392c5284173817205ca08dc6150142092c087c6dd076602841e886e51062200408d810f046e192c30684bb05f2294479982c113ce29ba087c15d0166028408781738a3228f2087c6e510561fcc087415d81421c9a08dc6e510561fcc1e886dd0c2a046c10d8bf31495044632989e7183a3b146d0867c814304440508d8282230444050815d0d821b7c4148e7f02e60074127417382e60444050815d0d821b7c4148e7f10561e9450c89d119622c04306824e82e705cc00e81110142057436086df105239fc127cb11049e2c220b9c6c101421b7c41587a514323b6c08c80b307a205cc28c83b482e72b242f4819b1dcd05760508d830c2a02cc0ae817301720bca0b9c15d0d82028436f882b0f4a286476d8f5513a232c458086b50c8e0c720aec0a102ba007430a86c10dbe20ac58087f316121fc4557415d87a21b0405086df10561e9436e8a19118e086c08dc6110235044654380a1814200740ae833102ba3612050c0a102220d8c0b983ec86c71b740ae80a1046e18341e8811b1075094e129893082bb02cc0b9836306da00741ed8f51066a05721b6c36302e602841b683ed8c1a1b0436f88310e420f6c7a889d7179e2c3a1edcb191e962c2a1b6c6dd07660d8c36081730dbe20d43e188311002028411b864b0c1a0f4425d82f90d82295c58782c116310d8e36086df105239fc4158805022200741ee8a8d1e7e2a12088c17301420d8c30686c10dbe20a473f88310e4220ac3d28a8d136a2a2445989fd150a279c60e8ec507da0c0c1968349107e04442598ef686c71b741d986c102e61b7c4188801014208dc3068a8905822a120b9c6150141046e1d9811a814302cc050817305e70cd43374173814205cc17980b9068f0074198c98b1e963aa2179ca83017236120b9c0a1003a05cc1798aff1e962c1a179ce7b10621c84400882b0fe60f6c360899d1a422ab43028ab1063619243fb8659156905ce3608a830dbe20ac3f98d2114e5028636080b30dbe20ac41a87a50f8605cc17980a118522c1a050c6c10dbe20a43d6882b100a1e943f9850718922fcc17f80a1143d0bfe65882da85e72a0c4da8cb113f905ce36086df10561e9405981730a0e1b0436f882b0fe62fcc62482a310521eb440287a506da0b6e023901b0b5e1b041968edb043a3644883842101f6004438c878f09f615243b4901105b60a2a0b9ca151db6225c8368e010a322bca08dc31b0c9212ea059c11b0166293a08dc0b3023600744c986df105205cc73f8a8716121854588824f826a2c520b9c11b003a264c05986df10561fcc580892f15ba2c24835821b02e6002a08dc0b3149e02cc36e83b3125e151c56e40b38166046c3068615148a293479e8a50849727cc52581a5a14e26aa08dc0b30dca20ac3f98a4b021f348451c40b3883a39ec41a87c310621c8441588050fe61b0436e811b003a069424e8917028e151c13d8285050209c430d80b304961664087840e84972c2c2b989ce821f39ec41487ad0fc220c439086c10b32115455885170ac20f8448f40b3868a0a8c32583310512092c0b1816520f243fc087802b019a02ca125cd3f1ab2352c603820505a22eec06e87730eee3c3c3cf824f051a0c220d2c615083a092c1a3811b1cf620ac41a87c310661c8c40287f30d82363417987751d0e34840d2854505fd0d1e30a824b0236007473d88290fc21eb436080b912562b6457f8e0108aa259c1f085168497046c00e90170512092c5a48d4c8497192473d882b100a197476e85b30c46196457e411b883a39ec418872110021b0436e83b304960d8c1a381390236344c30d840d0e7e16621a3c41d0dba0ecc12583631cf620c439086c1068e14e4306841b0b3316cc5e786511bb6271a29cc0b90b310d1e36e83b304960d8c73d883110021b041a3860d046e0b0420dc539142d0d8e498854715bd0d1e12586dd0766186c2cc83470835092e36e841d076639ec41487ad1062200441588050d8219e430886150b323a1c2d7899d2036011c1b181391a2610344aa824b065a08748538d911d0a441c21080fb06360044703871d06123cc45aa8cc301c631521b1c6dd076616641b180b88b3324ac2a38ad886c71b741d984431c622eb41cb83df06c635842cc905c925b15a451c449d95be2b6c2d98bcf051a2de44e3828905f20cc4552864b093a312456c4917925a24c42d98bcf051a2de448b828905f20cc4490864b093a3124495491f92ce2bb220eca310dba107400e83b3123e151c53e441d94fa28cc36f8831100226f4542841d151126f630a8a83150a16bc6ed86591519151e65d85468cbb1adc765465b8ca230c424f867c88af16cc32d84570bd5092e2d9865d04951cfe11b82c089770b0c1658e7522090bfe10d901b194610140ba83e507c60bfc005817313790bfe17f82a520220ea425d873e82e704640b942c18b660a343288b79051217b417c82c104924412302c6510c0a04424d8c33518350dde7958376935f16ec75a4999981e31724bbcc0f17d9)) (q (ReplayFast.packedGroup 6 0xf541af870f04f23c241a8c5290d6e13e402b8351045217bc1d144f98bf20a1a13cc3d504f113de6af8e2706ca3742048cd670122415a257cf09218a057a20ec41d199d112e6358176874731cc6a180308743334429042239b662752098c79b026102761cf809d04fa3aca04ec3d5044612bc04e85db18b5027611183a309ee02740f681e509be110c273883c864335c42258c0684470e7c19084430bb21774306832107aa3d8404e8445084e079476f835f1eee07b427b84e7029a06841ff86b7068a027c20a828704c639d416683a109f2088c41b841d17ad13e66258e1d08e63852111cc75044637fa190c09d073e13e40f6832089f302740f684e709ef0f5435b870d20b602740f6811302ed12d66c583f3090f42741bf441d88fa11cc66542bf8c9a102204ec09d073e0f5415f835f0d6e304c356804b0d52105c77f42bf84fa027604e83d50d6e107422c8417073e02741ea8487096a3b7c1ae82bf06e202ac30d44b58476110c25a44bb9ba605bc6a244b5813a0e7c20b8487047208cc25d84b5029512ee757846508ce1f2c1aa802d01a218fc09b886a896b0e7c2438699093b03fc1794487873e3acc3068443090e08e420b809d073e052c2e186b70bee3bfc84d4487882e18343098677073e139c0fa844309d613141794459873e2f52212c39f1d650dc6384861306e11076386905a883739c458b43ed9bce377c2358dee801b003431c43a9866e3a6c00685c91d610cde31c863b011a307a04ec3d5066e02741cf81319d7a0d7a04ec3d5013a0cdc1ae8edf02621c341cf83230c220dc21d0cc251b6e11cc6da4337813a08cc69c431d8d0e3a6479342bb85760f2204ec3a107aa027413e818106bd02761d081310e1a0f541918611013a3b7c13ccc13066e0dc204ec13104f207bc119809d04d218640f98f350c22185419183a102d20ea418e87cb075f110c0a5431d864619e41ff831c87530e840b483ff0cf21a1418e43219e6a20f2188cd9d162508c61d483ae8263360c1ea86b7082e04c41cf827d1d920d7c35486ad00963bfa10ac02d003604da098c1310dba105c33b83d507da08c400e839f047623fc8748e83173a3f6c357805919de1bbc1b88311064235340f180d31aea1ba4418880104290fb636e801d0c3504c61ff813087c70ccc10043db8bee3fe47588458875f30cc616846b185d0ea61d4847908e637621d4cbdd1bc90dc625a841886db194c28e43479c8a38fc30f8df682ff08142fd852282a705fc0a9413182620d1a179c2f31c610d1e68b8d38826307cc4b783a107aa41641d786a906d20d640c081311686392462c847b08ea38d44698e3c82630e841d783690262138413b852f15b619442738e4484ef139c720413187aa0e8425790590d520d640c08131074205a41a381ef046609dc134809d06390d1e2978ade863b392462a8e071ba6330c16f80dd0ef63f9a0a9cb21168e15d40a9417f963a05fc0a9420186ae0d6402b820085e731542378e38857f0afc1af42e58db2056c3b542db9bc21b8210ac21505e60b9418e82db1b8a158c4bc431d956e158c4b642f38ac215a44ca898d1b8a2642172cec712e10b6e5628dc515790b066f6894e851716cc32c8d990a1217aa135c9190ac22452125c24b0ad22542125c94d0ac626fa10ac6bf04d6158c8964173a0fe085c64e40b38afa400427e82c0814302cc52180a103ce1c9c059c0b302e602840f38d8282e702cc37141618116021c16440b3842a02cc05081e7107502ce10a80a10166079c30a816081670a2c0b980a1042a1b0412582e505b61b844148e7f0166182472a8ab51afa2ab2145c24b107502ce0b48d8d1bc602cc14542e5a00215f421242db9b0a092e12582148583359c67542159a9a05dc6a680a10e7a0284160816905b61b7410a42db85b62b040598af285b72b04059906c858335340bb8d4d01421cf456083d105e61854209821b0c960c7210ac64b0d6a32f430a871082e7028416d81e702e6185441d417382e60b04050821503ce05861d286c102c2363210ac6c1042a16bc744821b05ca35320b9c36d05820d1c0b9436d84960b6a1b1c23b18c90b6e7b18d4d01421cf4160c2db058202840f38f5e866314d456f42c185820b6e16d883a8583092c6a6817715820f7c160864b05b6104c10d831d8c1a384476e831d1afe20fa18ecedd16f2384217fc97b08aa260a16dc6150583028416082db1bc6079c507853114250b6e0b480b3042a079c6c642c182e6028417f8de3051705a46c686c10dc220ac3d28edb0826010c41487ad065a441c40285af133a406c160907b043a36442b4811d0ac60b6c27b8ca30e2e0f8c3c587db05160ea4243901085ff092c179895305e602840b48957187a0b02179cdeb034202840b48ac105831b04743899d008e1b844158805203616bc41487ad0f4a0cb476d821d1b22441c17f84f709f23eda127c653182105ce0b98d848497079c05041738142079c087cb27150102860508a4f01422a1c40183e716290286050810f1239057636086e1106a1f0c614898a8237146470940b38d821b8441587a51db6104c02188290f5a0cb488388050b5e406c2ea821d0236208408e856308421c6429a84fa81431b0405986e1105239fc08780a10c2a0572050c6c10dc220ac3f983710141057649a8f211261046e02186e11056) (ReplayFast.packedGroup 6 0x393c1a982550b9a12548008fc10db623a42d44265826e0e9c014809d0542099212ace4f04aa0d6a150c3cf0d6e0c2c6a64255819a0a841a741d58c2202720c5c4251be1027622e8137074e00a412a80a1013a2a845ac8a710bfe1a5204ec02904aa028409b83a71636095401480a1026e0e9c04e8b9d07b600a409b83a704aa0ce422e80a10bfe062c1a8802901420e9c257418b814229b415f89eb07ce33da04ec09d04aa00a40508137074e2c6a04ec2550052028409b83a7067207540c5823b001604dc1d283cf04aa00a41d3845d06720cd4140809d17a601446958f151f89027605085ff013a12be3618c090a3a21143908fb509ba270a04ec0a101391176306818a867300a409b825501420e9c5454255826e0e9c22e8b1708ba2c640148137074a062c19c823b079e16f419a825508ba12bc2128c9e895f002c02c8335079e13bc25787b289df002c02c864f11e63b44647445d83160ce411d800b00520f3c2de833504aa0ee43068137074e0e9422e8b1b005204dc1d383a50316183419c823b0772002c1e785bd066a095422e84ef09f230040148137074e062c3068339077208ec00583cf0b7a0cd412a83a508ba13bc27c89eb136604d442287211822270a27cc0590c9e19544798c8f02560272277c029026e0e9c1d2818b0c1a0ce411d83b900160f3c2de833504aa117454544af87c234ac1e2445d80b23ccc3708831106a1c843e1845d151a12bc64788f30c9e3ed477944af866a0f3c08390210789117679986e1105239fc418872108ba12bc7da8cf3182226a2257cf3308ba1b8441a87c300b20cd41e7864f0caa23cc6478107078a0f842008301139d117602c8335079e2dac22e87b307c20f140838031042a0dc4709445d8caa2a120eac3e703a911665c6867e88973aa432a840e884f04dc1d3855e884b0cd41e7819b1e8226621dcc335005208cc14c82a9061a1d6212ac219053e09541dc441d9e661b844148e7f1d52103c6c2813514850f8e0508b0487b733ec2af43b987860ff41a7c3c303a60f220c5c137074e062c30d4271a0ae3eb431b418b826e0a140c58b8f026d062e0c58137069e09c401483dd17c50d4e06883631aad07564af85691481062e09b827b001604dc13883a5074e00a41a9834f0d6e361c1dc80a103aa447448185a7031507562e1814b0be617dc35882cf0c7e18dc14e86ef125216a40ea8fc484e304dc1d3861b026e0a1409b827104f600a41d383a50d6e139c29e8443029617bc2f985f707b6028466a8335001608647fc8bdf1a990f6e20d82ad1cb50f5620e8bd6877308544cb4137879e04da098c5cb02610e8e30b8442873f120c61c4131983e04c40458336870b12f42af4137870a04dc014833517c6426a1c2c137173a0cd452c906302ee37c41b8c19b0a0612442ae436381a2348a1afc5ad0bd6419c2e94241848232bc664435995fe2c1c32a8b02867308ec05540bd817a02fc33a413186d2307c3188629018604c2175c27d0295090658c8c47162904de6a682eb066a1adc5ce813713623fe4218842f005a00a42fb833911de1c1c23381e11aea090219cc6db03c2400412042eb826e0bac1b184431d661adc13e8fc102950bae09b8363088635347598b9d136209f417587070dd61a9c35284390296130c7c642eb9d6604dc1b184431a9a0bac5ce89b1005a00bc19a80290d6e186c7898339223a090428181f11d463e342ab80d119410d5e248843886a30f9c529433984fa0f6c0a5431d962e194c58d42ad855a2c12175c23912950afe05085ff16a62a6c6798a6c855b10fc559413780520cd47598239055a0c1c7598239213604dc6b98774855b0cd484d8d2b1f890996050896e8483067c7e241f587c236342078ea91e72262a08bc58b022d054e5f581848263172419b8eb10ce9044e2c58112825f42242ac411780ae391a089c1531c8d027656885691341015e58f82eb0e8e15b4596402980ae00a41ea839f03ea07cc3a5807b00960d7a02bc39f1a9a079401483d5026100a602b81ed022e185402b8113001e045c095809d0db20ccc13a86b71fa604bc0138029016e03143088cd909d2052a097c05702260e7c199809d0db21adc0078a5909fe32d40d5855d1be1045e0898267022643a4089809d073e0ccc13a8edf0d6e045c36c8fd3016e0314277802902961b641348faf0709045e08982750666027436c8057073e1adc007812b14b2215c2e4831d0e120afc132411380ae07b402b839f013a0f5419c8113055a090408b83b911e231fc0978f4514f2109c3548d6482271c3408942ad973a0ce402b873d0672015c1cf809d07aa29641199063062e00bc01684ff0d520ab219cd01506721c3422580568673015c1ea839f066a0d64099812b06ae2e7404e86b7063a1b4462d8bdb09fe1ac42e4864c863b1adc30d8d4314b10ab61b882871aca17e430d4279887e2aa202bc057013a1b641cf83331a9a09e41c283d503e6097c2f8802d0a0109e61ea81f307c5015e1ea839f1a9a0ce40f981e303ea015c5ce86b7013a09e4119831d1a721904156859c86730c8c02bc4251a9a0e7c04e83d5173a07cc0f184af00ae0d6435786a9067214a41cf809d11de08ec644845d0c35015e6a68459173a109402b83d5073e07cc0f184af013a23bc11d822906fa186c36a835084f32e7460986a90d5e))) (q (q (ReplayFast.packedGroup 6 0x3aa43ba86e5105620c4414898b100a200473f833b0cb217d444486fd1de20924241856b07c207c42ad86a71bb908a602980011a9a07d66de877482b73534029802b000218540fa86d902b614b43ba41f58dba19c41328d810622369449c83310ca6325a029cd4d00561b740298615067200ac13780530c2a00041fc833b01563ddc32185bd04e22dac35a86dd18de06141d0804f017e160c19481f5057e0dd411441f58dca20c43908d85081e262c22581f480a709bc055800b0f0a190c2de827100a600ac000861507320c6c077825486370e648018273218509be000802b04de185405585bd0c861ad436e831b067319dc132431b867631bc65b83a084df16f4321802b04de428c30a8e9c84df000419d80ab00161e1432185bd04e2014c0158615073240dc12ac2651b02369419883011a0a32e412a8e0284cb19c436f88310e423614207898b08963ed416042158db20852114c37b050d01be1ca826e805701bc36e802b03da0992037c02b0c2a08a403782f903da384437189e715f90a966c1840f13ce262a109c33b079a0fcc63d8213042900ae0378317005507462ae8f2d0ab100ae037822900020cec1f98c7b1b163b5c109802b072634740e88417070d01be00082a507b201bc32582cb035a362a037c06f045205dc152426f84de0a1a152cd4d00df0004152806e85d3056c4d742a587e60e4c0ec426f82f63472114c001045209bc1638df084df08a46a6426583ca14f2114c64300df1ad4205400180de0004393415f85120a32000c26505d201bc393806f0002385a037c15f1be201bc132826f0142192c3a083df033643e40868b2b088a10ac38d406f8016057c13782650c1a028403786c10dc220ac41887a5100a1c8456088c71c221b8c76e8b79051a08a4152848884532de4146865b045109be321815f0dba099430a826f05ff1c4435a8cbc84df09bc0af8df084df099435a864307b202ac0cd8371165610241bb415f8d6a057c325831b05fe057e13282e90d82099435a86431df21b7430a86e1106a1f0c055833904de0f4c768815f1b0224e46d28ce10661057e32180ab0b7a183413886b51df208e40af433984ca0004174431b98ce028217fc02304c909be132826f05d307b4050426f8c86099435a8ef90c2a000464f86c10dbe20a473f8e131c1a04d43068e0e8003190c13286b516d602ac77c83d303360dc4595800105d2204a132c6151a9a103c13782651316360c3298f4d181a20c42b5872119e10a860058de284530a944e0415f8b7a190c1d080cf02be08a429284d511e509be6a686430d6a102c13240558b72015417142658c1a18541324267830e072c0b34265883a262a12ac1a705fd092e10285fb00bd08ee26b8c8284731be40f3871084671efc4168f4d1c1908a61d09123019e3f8a0f8cee1105239fc3ba8d831b763aa209bc70f0df104ce1568e3080a3170c638401d8d5618da005c6b700a200745ce83351d66426c52c9063206608a411c812b001604dc0f888ef1d1d002e0058051066a418c7598229003a0e1400e8051001604cc2af42258c32397a0f8c6d304d2423200ec051079e3acc00e81371a9a41f40f8421788aa0d7a100cae108aa2c320facfb5049507c636983330402214a0ebc1d7006104a631c863b0b92124a00ecd8700170074133800a803b007411d8128803b0074308805103ea15440fa800b079e01440f886d921363acc1998ecf020e2e7411c822900621adc65a8255200235320f8c1f500a21544028800b003a07d419983cf1d6608a484d8ecf020e2e7411c80310d6e34ac12a8963088635347e08ecf0e1616a483b85530afe10e43528e5103e2398a10ac487078907d60fa82a1003907d6028801d0c821adc85481331be1075e4b18356825301447594075866e022c60f8ce900610076094800b0666014435b81d70dae097c00e85c30dee01d44ae8d5280eb007412f86d70d6e170c37b833307021b747ee8b9d1d6632247fc8f350c0e19ac03a41d78dba186a0eacf3921da0892099cb9d06e22962094c00b0666014409488ed07ba3d1409986d704be37041c081d71cae2e74436413380160ccc02881291e8a08a410d87ff026604ac01486b7173a14540fa80b903aa20c43908b03150627341ac8fb483eb307c1b881850ce21b7c4158e010fe641ac70741d59dc23bb45a5412980160ccc028812903aa097c6e083cf04010756094800b066601441e78eb3213617c410d810703ea0f120c5c5ad0bd904a6005833300a21adc1378b9d079e3acc84d89b1045204a40c586d71ad2097c6c4801d042e3fe44f7800107c2181c3278ef10f05062e0148051001609bc84d8eb30452086c5ce89b1079e0ccc35b818b10be095414485c9030a19c436f882b0f261f341258e7312e9062e005826f173a0144759909b0252086c19986b703161b641728c030fba255c4b986bd1d0d062e3388d8d0dbe20ac3f9906b1d51027632a8fb480a30e34005c137074e062c1dc802901422e741ed818b0466002c1e7809d0c920c6c1658051077207541328f0319a61d9a0c5c09d0c2a027410a86b7031605dc0148137074e0f8c63e8335074a19dc791802903160284213418b80521adc10a83cf013a190481f818a857f149433b421583aa00a409b83a5013a0e9c30a827b05420994385800b066a0f3c35b821506ba) (ReplayFast.packedGroup 6 0x5741ec83ff14920cb48838af90476191477780a5053208e410d83e108d2174a11dcf4d105239fc418872111aa044457b42399e9a20ac3f983d90c8a029414c8d4904363a541e3906b032619b457a419f83a62b020bac4111885014e0ba872c8013074c0ae81e5033e1b7429e8053143e24d452a86c1065a1b7c41487ad04720f841b586cd028208e417081e503d20fdc2e7844300f608ec5ff8009029508ee7e18ca90a4a2b8a11cc6490e1a0f6411c87a280a71c340ae819f0c92014c0e98df0847308e413d86a306cd08e632483d90f46338c13d81ad186908660e98ac1214e07d624489ca833f067c0e9817702b9074e0f6815c833f05740f286111e66067c0f686410e1a014c6f8419f83ea24f48164175853e10f20aec00b002e039e10d859f1bc502c61a08218802f05d40058d4d1316005c058815d01f61aec7a6882b1052201473f8de31b0a360c853859f0582087419d83d112923aa445d8611081e194c7d48ffb20be101c3b481c70972399a00bc15d1bc6429c160833b05c616e481a901d0552039c00b81d3033e24942bf848f1d0108ce1f082f90e3d02c600585691bc6262c8538f4d058220ac3f980b11a42360a058cf4d10621c841e8861d1d4e0aa420780b105f2122a0aec0fb148605746c240fb81f63532110c91b0a7e284a0e8c5ad1cb105d60158d8c827f195436240fb8056363407d81d1027e05d20e8c3930e1e0fcc5d9417581f63b7c6f140fb83e603ea09fd0a7058103ee015813f02ea36340058de30b3e08741108a431b061b0419685af0dc230dc3ba85d5105620c44148545100a208439087ad203603ec21091070e2e1f6c2998653131505d60158d8d0542429c0058a430d8230dc0ba8fd8827f04fc2074175862e0aa209fc7750c2207440f9864918ce1a740ba85130ed615f484c813e83a318440e842198b960862114c6af13dd082e0e087b48077010c01d41f1981e31820f1c0bf101d039e07382b682eb3ccc36f882b0f4a074418f8e7506461a247c98287075619241eb800b005604dc09c844303c605d43e88b89087e2ad20f1c1d10c920f5c09b86a1063e1a240f8864f05de30340f1856b0aae133c64241f183a219241eb813706461a247c9802b08862ffc3b384e31e06006c23181f103a20c7c73a83230d123e4c14383ab0016378c5218ea9182e196459441f196ee2ee42378bc083a335340f981d1001600ac0f841f58fe607d20e8cd4d03e600ac6c68f330dbe20ac3f9800b03a207d6105831303e9082e50687f1145d074600581d11e663f644d58c371bc5074600581d083eb27b43f889c483e324f46d98d8d03a3394c6f14175928a267c516875f14d5029632282a905c61d04043809b014a323449286ad183e065c81a40b1930a261c4c182990161056e3608a54825b0c1c2c9412b8aca2312086c02d025609fa052c299014a2ec46a484cf061d00363228299203e3dd4336800c8157193c6a440558caa3042029c19b1b1e3a2c2b586a30e4a0f84868402b8c1a000636e80010056014c30a80550e223c2c0bb405d8136017202ac6dd00a61854321802b00020bfa011c33b1bba0f12000c053025a0f7c01580ab0ce21b844148e7f105620140118001067600540ba80551b3a24e44a48e0e80ab04b4325802300a6000419d802b002a05d424c86b5204e0f7c055861506d20154086835503be07ac5c585a509ae08ec7318cdb04b60bda02ac053004604b4000833b005600540ba83df0c2a02ac33886e110521f8473f88310faa20ac402843b1c1e38340ad894900a905d61ef819b21f23b0c086829503a22cac4b1412d8056008c30a80ab0ce21b84418872103e2014c000800b06760f4c096817483e30cc46c082411f6a3692096c3d3067624fa055c0010db21854011805300560cec1e980150156192c096824103e2043435585bf05d23adc424893d1936026c5f88e7c83e3192c30a802300a600ac35a86dd085a026c165823905f236c44248ffb127904b602980ab005600541e980010db204b408685bf0d56192c5c58eb71936026c1658281050620f2096c02b0c2a1b9441a87c30046192c0298f0b07a6000419d83690d6a10b404d8b2b05920b2c1df82f90b4a42cc14090808157014c28c802b002a0f4c000833b0db2185401186b502ea02ac17486b11f420c6c12b812d06f905d670686e5105239fc41588051c1e25241da40ab9b620964424893d1d3e36ca011c0ab00a618540f8802b00461b746d9867704b2212428c830104661012055c02b00a618540f880ab0c86000400586b507a6008c0f58e9901963ffc0ba86e5106a1f0c41887d508763b445918c211c1a327c7098e0f0ae633940ad8d6282eb008c19d86e5106a1f0c419872310621c842de8b6b0c861ad436c851910ae0e8406884ad001a0a7c64c803304e2383464f8e131c1e1f4c2b984050cae0fac1358f0d060a05d441283d483e3079c029415b8ac2327c23f8ad480ab2b3c55f84f51571014e0ad86710dc220c441488011cfe014c02a88191b063aa4145898a80a7056c338802b0c2a1b844148e7f10621c84400882b100a1e9402982a30016015440c8d851bc6360c2078ea913160a9432d905f107e17d422b830511760fac105801280ab0154029415b9a9a000402981f500ab015405540538452056c36e86770452056c02980011b06)) (q (ReplayFast.packedGroup 6 0x37ac015800b0436104c560405d9a9a01740fa8e5f1be205cc0ca88291cfe2f240528afd07c21b8c35d872520be15ac708902f10e225dc0f741959cbe062e7a68afc82e737c402e8e5f03ea353405080a583360a64110405d83ea37c41368e110c2602941b4824100ba1b8c57e8edd09ce16cc0c584fd0c2e37ac0b9826f0ad613848028279073d062e76e86171bd6110c12d90f11cba138455440a580ba185c3098d4d031606540cf8235044e02920cfc64507be0b2c162809b033d06563d0800b1a9a0be40ca84f31bd638443938ac115fa3b74363832d0caa16b43ef41958aae06542478cda831715ac0b9cdeb1c221c9c57e8edd1a66333442088470fe61f0c6a084a5185229ca02ec00b0da60e6c30b805d0436184c6f58e1115822bf476e81d5065634d202ec6131a9a017457e8e110c2e37ac3d082391dba19542d686c3088605cc0a1818b089e09240eb82f9061a0c6433f85d1102a1fcc12d8d4083af08e4322839b0da60f7c16582870136038c19f813103ad05ce32a864507be20043f68845102e333433f856b05f206640f8809b05950176708805d0223185c6f5405d8dc60e6c36986b31a9a01743478227046a086c3d08afd12c60adc195817302210ade0058c191581017635986d31a9a0f7c602819b17920cec1f083c905120a5487c8afd1336194c3818b2b1e5e15ac02e8d2d114d09b60fa86611a990886504885c821b08fc19a83d3032e429415d810c83df44bc42e41afa0be211439087f91dfa11641b641638d6a0ada0abcf9303ce038a0a9c00b143102be20f84a307761f1404940a38266234c2328699005a058c190405782ee0006005839300ae00040f681f305fe1b648008382800335341638ee31586002c19d8d4d03ca0bfc5d48c7b1dc60fcc14f89db1ada0e4c02b8d8b035a02ac14e81e90112028c47184d30326214431581a107fe30ec13486a1000210540a98033015e38a4661830f1c0d02be1108c8b214e404a051c8f30c35015e02b826d00ae0d9c1c9833b19da362c1f9815680af0d9c1af8d8b06760d7438784850726276c0058c7b053a2ea41f98ee3192202bc68e904505ae07bc044848f014603ec02b8dab1c86382466282ab035d0d9e163835d0e1e37c21afc35f0726079413480aa86bf362c19d835d0e1e0e4c0058c7b053a0fcc0578d1d208a0b5c0f78089091e25fa057c35d0e1e1bb463d863506760a746c58cdf18de155424780af03de02220abc0ab06fe055c66f848f16650d761ae83cd07260fcc20c81e504da02aa1aec3f3079a0e4c6c58419067633b40e48b33091e31ec3168c5f070508560f480d281570fcc1e6833b042a02aa1adc1db190d0d6636683578f621efc2014353878e0f143168f2486a30ca4209434f846e00aa19ec31318c50ce6340849f0c410ca610d802a86470dbc1d9431f848608bc018431b85a206d2188c00901410ba60058ac0841b0834005824685c3086c20942778be61f2a135cd2d017a315c33a423b9e9e1652100c89b1add053665b846682933f24671413388ce119405f8d18825f381c6d4811785a20ba2057c1cb025d00de01b8613029a18443098276806f00dc17f80af029a045c10082c91c7102be13584df029202bc0fd403782663c04139826d04be0bfc17080370892341c23282f2806f381c1e98036826708ec30c814d088604ca11dc23b04be186c36982ff04e609b413481fb07be0c4437586ef03660b2a188c3df09be00dc703423b84be08ec6f543078de206e40e4910e806f329c0a48d61006e06f40cd8d9485ff0e4c16b84b485ef185c72f42d785fe097c16b86170cee04e417b8306861f427c4134307872607b430b82c7022d09de20d827685ff097c16b8617072619dc68982f70c2e19dc1c9898903da0b1c0a442f784d20002174c5fb03690b8613480168293162c17040379ac231541b081511a2600dc07b814885c3391c5728df285af3b8c6b689db0c350826032820905ae131a164d077221a11942188556857f1b4c32f42b78c863be2152c7fd0c450a2e85183a884ff16bc32990f084e3087c611400d8676407481a83f904e2003418c85fc84e317240cb8c1f0f3a026c17142139b3e1b641094239867a08e2097d09d025d085e10f821684df16b46998ecd19ad09ae36986b30d561abc6a942658936350212bc33b203904062e481008477095c230823b04b710fc13c8ab509e22a9212bc4e70b9e110c005825705d6052c7c4828315fa384476e81f504aa051459784711b5d095e757846520ee10c485842559582087c0fa423b887e2ab211cc2270fcd086619e838e83a71aec547419f852e02920bac43f14e504460ea8edc81570fcc3f440a7832e0f22004c00b001102960cc81f08013074c57e82190012074c053853b02ba2be45548f4d105239fc41587f307b2235c0558af70c8a029414c821b1d2a41ac2e9846915ea0f8486c8f050cd902ae7a688310e4220ac40286bb21dd029e0cf8219062e074c7a688291cfe0a8c00483ff02ba08e411d8565014e02ac1f087250f6630242b5856f0c9e2abc86c8175157902ae7a688291cfe09545538aaf01563552053cf4d105239fc41887211056201435d8ffb1d0e406c203821d0222029c3c44255833631a48698bb103d21abc8708251205d08ee0048e1084733d3441487ad1cfe20ac3f986bb0546) (ReplayFast.packedGroup 6 0x12402e84c5009613aa019c04914ba372c01981091ba100ce0248a5d00921314019804119f200d403680451a8a072c0bd8ea51faa038c8008cb31226337c0d18d7a808b01b46e98dcb04fa368c035804119f203dc03180331b9e107c0228085012a004438a871d0eaa024204ac0331b9e107c251804119f2011404f844101ee00d410e81270e9202543a8409f808233e43e487c7012b1c743a980918e5e375404f8ea280db012402e806d03ce3f0a036cdcb0066373c01a80e31966128c49040499b9a012409e8c2b01563732024cdcd009206346e540499a8a03f46e88dcd00ba01b465980ab185602246ea81c5009203640bc40898b4632a2024c0ab1856374c286804119f203dc0198dcf096e019c042803500ba425478c8757050601246df84eb179a13246eb406d81fa37446e68b9500da02ac615406da01a06dc0ab8fc109cd01ae7c98cb280931a343428094806701b4659806b009200cc8288dca806702440d080d7085e132c0448d7b006637540e0804119f203e401a8ca5177e1d2206bcdd31b9a01b4659846d20a6372a035c48300d500ce06d80d70a9e02240368cb3008233e402e8033008a372c7ff8f2d0e36282206dc04119f202246bd80f900da32cc01a805d01b61d943a680e9024a372c0d0900a81d3073c02e84cd008233e40448d7b01f201b4659808d006a32940d08f93185611e46e880e90b46240c18a84ec81b7017412880d70a8a010467c80891af603e40368cb31ba606440c781bd037e06846a28dc905ce0fd40748eab1ba211f461540d7899a017412884970c3a010467c806d196613346688dcb008a426c0448d7b01f2023401a805d059a0a746dc80db024a1d247a18fe101ae0a3c6e48203040e0a8c6408da321ba22e206dc06d196601740d08f03003643da06bc61d059a0a741488db8812301b46598483012102260368cb309060224048cf9300d5022603681ad196501b66e9806d1856022423a8dcc811301b46158dd308f603cc6e5406d80ba2e5406b809101ae132c6e9804119f2374408581a1034635ec0368d4502e6036c259850b0111035e08880d71b9506362368dd2827b374c02e817b00f6013c09e406d80da3aac8208ea4812310bc2658ebf20ae3abc6b3852b09d613a416785c301220f048554179850636fa035cdd31b9e30ac035847d1ba101ae6e98c2b00d611ec6e5406b80960174035404b9856043c6d1803500ba19e434686851b7e375c06e82d51e2e1cc438e8f3100960c22087c5dd0885042e057804119f2043c07b8d45021601740bd80ca821f042c6e88dd3021e11c40798dcc821f374406d804119f200f401a8dcf094234ea085cdd11b96042623b8dd281e710a482b805d01e637440358609088503ce26c914d015d022603f804119f200d402e80f7038a3c64166808881af10a48a6404b99660a8c7ff40418082042c084802d02f2035c6e6404181e6372c6e9804108f630ac025810e82f3374c079813d88da372a07ecdcd08e2374a079d0c70082002c3e740d79ba62e5475e8c2b08fa3744262881e808301040d98cb2815711d46e94041815630ac0208dcb0342015c0d58d7b01e635145cc8507215602bc0f380d700c2165c01a85a31d2237546e98dcf08ea082c2a68dcd059a21542628c8281e700d40de80af0b4637546e989230eaa1d8c89285450a9a3a446e740af832a3742055c0411b96015c02e81e7019502566eb82d51b7d010602b804101b6035c6e88c2b0096079c74940419ba601046a2847b012a30aa020c0ab0a1a37340d58d7b01fa06f402081a10956024c3998761031a1514295854b1b9d02ae02081a1006a02ac39c846d012637342518dcf0a5615140d58d7b037a03ca055c0351d72198c0d58d7a813f19e434686851b7e375c16a8f30812b04140258179027900d602e8169035e30ac6e984bb02e2072c67c8f09006a07fc771853c806b002c04a8dd1035e30ac25d8dd302e233e45cc8f0900ba05a40e5810503aa068405590ab0b4637546bd809f196600d406b8d071646372c05783f11b9d07560fb8029027102ae0558be4835f02546e881690e86372c02e807b0222131400d88a91f1904466e9846d1b99027e04f81b319f205a46e9817101c630aa04fcf93013d025604a816901c6025404fc111013e33e2088c1111855025604a8dcb02d201740658195985611f46e940959966036c0b4805d094e11ac23c8dcd185609f403d82831b46006c6df82ab012a136c39d8dd70e3a0b548a741739956375209ec00b027504460b88dd2821f002c09e405d81e237446e9847d01d630aa02bc057021e01740058ac102e61c9c0ca8e11060204446fd8afc822306bc72f800b00ba0a8c12a8110835f002c56081730e4e017485381ae832b08940058ac100ba429c30a8dea82e7002c5608057021e37c402e8d4d02e6397c30c8e11060206546f583130f7a35e4200419585ee05ce02b810f1be2353436e8195106a1f0c74b405780ba0a8c6a6805700162b040b980090e4e06be1a88dea82e70ba417b8deb1a9a0f640b98c5b1cbd05ce72f805d043e37c46a683d902e61904708819b06a60f8457e8f390c263b720b9c05d05463d8a02ec05d03ea2bf46a681730cc238441b986e30ca6075439386c707b21c243078deb07fe1a2c1f081ae83ab3b8c0b9ce5f1be2353416380090e4e)))) (q (q (q (ReplayFast.packedGroup 6 0x409540db90561e4c048807f0106036a089c09101060a3430688da82070004483890b01cb0244042808317ce3d3206dc3290565024609280db01ca024206dc10301b6044c005887c8227036c08180910226159c446411381b6040c08a81131125045606d809102062394040807f022a212c08f81a90ede0c9c3af8a9510fd045606d810311ca41f443f8613112a185c46d83e701b2223a06dc05711ca043406d8115027204c454a884c8263239408680db022a04e4098861710b104e603f808305621e6440e907d0c26185c46d8fb50caa22bc098890a822b045409c813180fe020c60a4115822a186445641158c3241f442d40db821a0244472807f0106047c06d839d02710246048800b10c6040c43088e50276024408a886500fe0494433810310c2020c472861910f20ac41cd813d0f2e1f0420083e11b12236c3ca87d720d604c209ec091024a219c081886111ca0c0430c8878822b02440058863024a219c081886100fe020c08a813d1f2e231a09ec30110f2087c30a8874822b024408188610016218c19688e500fe020c08a813b843e04c630b887482530d8c0944103820604c42b488ca8263040c048887a821b002c44c4103821a159c0488103021b043432288e501220f4468188cc82271864472410d8122044c098810d02760f444728091010a020c3128653101620243b888451f9604f42b488730e0e183c43a81578b5e43c209ec8e50122020403f88691182228483e884f0016226408f81a8827721dc2b488c482630f4447286b3026204ec460893b119104ee4728091089a15a443c413181220432089c091024a219c072c56911610246472809100ad036e03f80830261027e48285651195018e04c809b014a064c0cb82990552018c04f80e5051502460898125001622641e98d03012204f430a86430c16036c46d813b028f1584468413d80fe020c45e88d9110e10fc2eb409187a6024445e808100fe1584221888711b2234410f843f033635dc1078cac8123340c04086150c86182c46d813b0122233c46f88dd03360b2422a865106d2366a09dc07f0106220c45888c9118a0ac43c88f288123020c2b088eb11ee23e422a86c90ca2024209cc6190c2e2422098c2b1210e15ca092c07111c9044e88a8b5711ba236445e901b087e3422088ceeb0d464072086c5670207159443440fd801627f2045c08b011a030c0628c0a813f00bc32285cb052e027a051c0310d36423a04fc6390fb218f2038c3ad00e1017648e805d12b501c630c800b00e23b8c0518125020601c477180a313f6055c3848be113ea015c22a809f02621712051c0710146063448d40a380e2055c07e86130e122f8477180a3021a288a051cee30e122f8430980fd02ae040c051810d02ae19542d680710e122f848788a04814705a4038815701fa1c243098be11dc6185c0518a20821b05a4051c14708aa14dc0518d6b2202347a081c11100e3063403886190e12185c0ab8be102063a3449885370279040e1a280fd1c3201c430c870902060d1407e86eb0d4e184c5f08113021a04e4689410d9cde41dc75082eb02960a0c13980e32196342c1f680031a3634a467a82d1021904e681781388207186408180710c2e2c0a081c5cf088501c61d18ee300e204ec0818a6703da258209dc61700e21c245f08ee3148a3b8c0388a4b02ae195403887090dd61ae477180d9042e0f845d989aa80e301c41a280fd0e12184c5f0849d08ca1a64016801b102204ec0f287ce80e303f40bc807102e505e607e870917c209dc75e8d0d1a2611b46874071865a03f41a587a90faa055c38482730066179c32a864f050601c45f081791d1a06360f9805682f3251c24041739d7a34520abc0570c2607b475440fd80ae07cc07e87090dd61aa408c90390c26049c20640fd8c321c245f080fd0dd61aa408c90390e12283c5718617027b2b7c56c80d907c22ecc4e383cd04e104c62b584d9208103f602b87090c2e186437586a9023240e40f681f304a6225c07e8b410fa1049e0f68056824b185c4fc41118016286a055c0570156079c28940ab815614d44c78569157102ae08885af127202ac5f4411180ae1b7433b811103e60282088c9391e3a185419886530dba19dc7a687b3181a20ac418882907c215ac40287211cfe19f426c833b0b521bc46cb89490a6a2b6a086c4a70fc9042e0058a16812f0dd404b8af0806f1b741cd8617006d04261ef8bfc8207165c02b40d981b23022080c21b00dd03f644b843f11c225ac08f8a02804b009408640fb8002084a07cc5c302010226078808881e70e6410c40e98d4208a2072c5c30261036e27e87070eb5012e19d804b06f103662d686551082210c42287f30fda1c846a0814308d619f206bc6cb0caa0f9c38040af8dc220ac41887930e4202b673981031f6901be18b83d707fe3b8c6c58d6d13b60fcc1c981d9083230d438781ad01ca07240fc806f01f605a41548369054617fc6d68e0b1c560b4c2d8827318b102ae10d8016813f19540e887fb0cf902560008008812316cc15285ea80db071c1f7406b8c8e1ad444040638cda4362027c04f01d601ea02ec11f13e5012e2de80ad045e090c5bd8491006101261e6829307ea0f1a022c0011431010635e82db0bd900d63828be0806700cc61580351b9611ec6e94035806a00cc05740358066) (ReplayFast.packedGroup 6 0x494098413788862eda094c6b502522dcc098cbbd08de04ae2218bb482531ad40928b6f08da44fa092c6b508f6161208fc01f16ce11ec5cf4003970605fc001411b972e05fc5be41198d6611ec78b8bb90a820c74589410f84f604640878ba482332da423d8bac803f046435a844305022e9400f87af050211e45d5401f85022e9c1408473175644dc3468afb223a007a08cc28105062da208ac0051701044e32a833c817302ac05c41118ca6040a086ceaf0cd2170c1aa4103900e210c6224101847a00aa07ec3b7048d03a61a08b3081cb024c4ef40b39bd238041898ba0802316dc2da85e5002102a65818aff1e522c0203ac3e71df501a60348a850c1a361402b8a8314e601d4545811b14fa1afc0548a87087e1752054c06d1bfa029453f407580d2184c542406d80d22a14309806d150626d454590a701f901b6034860d150901a60808a8301ca01a454480b3136a01b400589fd02022a0c3288a8700ea02a2059c101150602cc1a78a8a80db01b40598a8a81230384259809080db2a34054836100d22a2445980730f6620c41f08721067601b44da901d13ca057c543406d99ca071c2458e7905a60c0c259806d07dd02ce08086171505010632a85ad06c201cc0208ce50916371c3d9883106362004390877f028639e425880e1016502a60548a8501d22a0c080c069151229cc0ba84dd028a2a32074c0c901cb185c545405387a6014a064c0a9150a28c436586e110561fcc53987f11506002c01582e113f902a63098a8b01ca2a0c0ba80a9136a1eac07e40a980d22a240728a830c262a2c51886c114e6137406482f902ea1c4c10d815d151a0284054856b033e384a072c0fd0c262a2c1a88a3081b71abc7e240a9981a193c86c40698c322a2c30a8a830c222a140ba80688127097c6cb909d2269023e1608e97174101ce7a680730dc21afc5714075807a00aa039cf4d031638343728f4d05ca24f2036c7b9012100f610d80450f2a205c05685bd16d61ad4115823d000201b414482af05660bec18180750cf612a401e8ed5067629ec42b8c0d14ea15ac2ba81f114ed00f6000821b008a210c1fd81d30dc220ac3d28349069a1a5c19781a7007a01ca03ac001047a08ac321821b008a205c33e864f0c1a023c03a8e12811f023c022881707f6074c370882b0f4a0d3408c81a7015239e4049896881532594049c3d31a5d01ce00083fb03a61b84418880106c219ec25480930e6e1ccc3bf824d0bda183454e88b71e6e02a4606406d843601143ca8817015a00045b5836121ba3f3c327867f0cfa0bec18184d900e63b541fd81d30dc220ac3d28349069a0cbc03682b30952069c01e80930e6e1dfc12685dd01b501b610d80450f2a205c05680011f9e4374327867d09b201cc33f82fb054601b46c240db89b609f4134823080e710bc21482ea80db000411e8b6b0c3a086c022884306c23b541fd81d30dc220ac3d28349069a0cbc08c82910f1a1edc0398f3700da3032039c5c71c190116193882d008900ee04f8072801f003c01d40a9801e02a205ac00f0aed02ce0078bca813f003c38a4095801e02d2048c00f0e89004600780108097012c5d64085887e280a041c21f17f1020651489e3214e2ce203fc02b0abd01f60058de880d70f4c681404b800a2e1a007c091001e20ac035400f801e01ac048404598820d22007c8bd001e1e943c98045012201f446c802b0436036c443800b1132231c02588a2801f20a473f8793001e024403f80830102057445188e719e6193c042888710720432042c045001e0ffc32282991a9202940944081906a1f0c00781470ad23a5c437404591ba0244022901b100e20b4035cf4d11cd0116022890700d61854487406b81220114483802b001e24447a6882b0f2601fc04182b1046e2242022c091008a201c4168f4d0dc21b9435e80ab11b6232c2b088fb0aca02cc4824045808a236c03580e50c1a242a035c04511b601ac30488d880d7024400783ff0142011446d807d010a020c48488c90d6a16ec015821b0c4e1a5c2b088f9067631bc7b580ab048a337444f4045810a020c2d98626801f02440078045012222d40358009001e18340488f4d121501ae00788b501221b8435e8d6d11b501163f588da801f22d44158805001e0114035809111b2276c004406b8122242404a8f48808b002c41588050f4a01140358091113e040445640458002276c44f890f008a086c04280831a620d22007c8b5001e20ac040809f012200244148e7f01d222ac483890b0d820a6408183e1022223f42b288c282071bfc604864f2266236a080c329118d03a6048834f0101027e1eb80910012201404280830c4a242c307870f013d020604880091056201404280830102189448580910056086c4028083010a189444a879301b701fc04182b2810302440048081111e1fbc35a88830aca102c446408190561e4c041807f0566086c0488009002e00ac461856503da23f2022c02b0121003e048882b100a22d406d901b001e429c0058044801f22d441587f301b6201480d8103001e02440008a190202167a007c07d0102021403f86b704ea0e2c1998edf001e08b410d906b0ba6236c2d586d70d62044c6c98cbf036203a2089c6d70d6e3cec49980308207024404a889081b7040c08981030d6a0f3400080db0fde045409b8900822b)) (q (ReplayFast.packedGroup 6 0x7c1e9800300ae292c58389cd06161b041f38f671605007e00180a1002a015c52583970d820014209401380162852006c127001a002400b821b0826292a006c00900ae00a4505856903da2562000c00100e2384c0058de9001a004c30a8ae68027004c00680010c162b9a009c00d0072004c7068aed15d2035c523400d801a007c0098e0d15da044c574401380ae008c00989dd1c1a007c4ef800d13c619542d690f1137d007e30980008027008c009800300a20004383801f02121864706805907ce298c51d827f14c101660008e0d0c262bb406c8e0e80a3000c0008707003e04247068b3714be2aec36383e700a2192459c865309ba1472028c001003e0f7c681403980261df4011c6170001004e54a8000801b1864000ce0d0abe00340008e5300f9000600086151c0100364e48003003e00041cb80568003157c011834f002600040058a248003157c70686bb0002004c00680a100e620c4390882b100a00e40058a2921de281a01cc013001a054a009cc9f001a2bac000800d0abe0284039882d003e008c1ef8e0d0d7600e47fd83051c02008c2af800d1c1a3fec35d8001014201cc4148e7f20be20c43908f791d8a071c25982a3105620142cf821d21de101c45f801280732a4454986530676040a011c55f001a008c02880590072278470680611ff500e62af8001214e2a4401c8b3680b30164706800d0046157c03780631ff501be2af8001014201cc41a87c310561e4c00f8a9313c23b6473983d3067641c2031c55f0d76000400680a100e620ac3d28051004620a473f8805003e01841808a930692417c1e9833b0d2e0f8433983c280c3157c35d8001014201cc4148e7f10621c844158805003e26dc44589e105fa0c1482f8f791d8a0f4c19d83e107d612cc2cd80b51292434428380e480b30ca42af40518046157c000800d001627fc50c89a500730c047fd8e0c8047008c0058a288047157c1a28081065200042af800d167a028403988291cfe20ac40287a5003e0d2419583d300462cec4a48e0c8047157c1a2860d0101001610d8004801b327c0008e130abe00e401190a71c1a3d344188721106a007c03a800d135a222c02089df067601443d9867d181a19fc1f083e907d60384259859b21a202d4283809280a3000c2e186d706761ac412f864f0c0e01641f080510e49016619d86d704be0e24868851b0125014635d86fb147d0036030801f07be19140b0800d0abe383400f83df00c219140b086bb0002001615482330009008e2af8e0d1e9a20a473f800b000227fc011805913ee386c09a864f00a10166706802300162274006801e8047000c000800b13fe157c7a688350f8620c439086bb003e2694180809d1ece3ed452b8a2707c2193c4fb85c304be0cec36b83d30d62181c7be83890a36008a01cce0d00b223d42af801f1e9a20d4031800d0071018e2af8f4d106a1f0c0008a910ae62772030c21b00b2002c2af8a110b3e380202cc0011c262bb403f822b0436157c02c80611c1a1aec05780030abe16f40808b6b069e26b4039882b0f4a0d2419d8697030a18344ec813f13bd01861a7800b13ee2694039882b10621e4c3908329015901667068cff0abd014686c8a268073297c0008a9100ea3832000c55f1c1a01440008f4d10561fcc01c800900de086c5f98aea80a30144000c0010abe002401cc0391c010146577801e8073007c01c804b82c6015a01cc01f03da157c00f834f02ed007e553856912f9001e005815d002e086c2098e20800b028414c864507a20f1c1718063002d000e00f80390d6a000c5d3846d0779000e00180611756001402c80390d6a1a7435986f3000e2e94139804b00a21a62025c0030a0e06040254061807211c423b8ba7000e2e9202cc03900061acc33b85071d7a012a01cc003050a2eb200fc2850005001600182850009001e00186b52285001600284c9000603b42758685000b2eac5d6800508e22e9a002c03908ee2e92001c12900b2001c02b8003003e168c002401f803e1bb4379869100720c92028c05101560ab2003c00700b2000c00f86ed0de61a445b8847108ee2dbc01c8b6c80b32dcc35a812b08f22f0c003c089000b1ad40038125022a043c082800700b2000c35a84c500ae165c272844300c211ec08c869d0d6e1a842838527000a05f45c48d071151018634280dd00c21a743508bc705aa130408c85070a4e05f404b8baf038e1bec2bc80948233184434c4115803e1ad45d18443023d043e5e280070d6a11ec09b4105800e2eb435a844308f62e92003c69d0d422dd40828b5f16e6149c2858115000a001c5ae4105821e2dcc00f8b670dea1acc37986b7022a141c0028b5d020a3b044178b5b05962d8c1558222822b1acc33b410f82fa2da202ccad700ad001e0c18b6880071ad4003913f0006001c5b8847716e5001e00180071eb60c945e1400788fa11e47ad8bb48007043c00f86b50d66186c2f0800316ce2dcc5b18f5b16da11b45b784c50bf22d940bf8f9d16b5000e0878131098a000c5c9847b1722001c8a0850700b20452001c6b50d66007c30d85e1026217e426281390232001c8a08f7f0a0e016400280031709046635a86b30c36178409885f30bf204e423d869f0de6047c5cb811b0b42048478786370e52046209cc4c5003e2e8c5cd817f1f3a2dfa098c6b5024b) (ReplayFast.packedGroup 6 0x249a009c00500ae07b400a83d3004a004c0dc81e700460004004800d164620bc40d86a70d5e0b8c04a8d670295008e02b81ed002a0f4c02481df03d602bc0118e6301b60322024c3d3078e0f1414986af190602bc006401380ae07b400a83d30136026402480af00c602ac009406380ae07b400a809b009202bc04c83d303b6008c73180e710250126004800d012e028a011c48300ae07b400a804900fe01f41e98a09015e3e9c33281db0082359c731835b086e034c2d78fc500c60bc435480290046181c0368cd7094a30e2012c335047e009476180a30526025c06480b31905018e1f0804101420f4c1e486af0d521ab419d80c9001a120c6b38063121a387c178860700e90126002804880c70f4c1e483c703b641ba024c61500920f4c07d860f0b4a1c42024c3d300c6028407d860f0092133406486af08220f12024c0fb03da028402481e917de029c054859080c707b403140fb81420f4c0008009001a023435584350c96028c18f8b2b0bbd0006050800081db041c89040e7812e0322072c561014101c60f6807100e503766608e050556369a029c02100a60a5432640078db2001a06cc5450b2900062ad80008193157400040b9891e000205ac491000102ce2468000815f15fc00040ab8b020002054c5870001029e2c48000814b15f400040a18336000204bc5030001024e2828000812313f4000408987a60222047c3d1029102261a180a680c715140314005800a37d203ec005160901d60028b0c80e700146c3406d800a17fa031c005158501660028542809700145454045800a2aca020c005162500fe0028a52807b00144ea4039800a27c2015c005154500a60028b5880470014569401f800a2c6a00bc005162d004e81280d2801b1564000400983320002003c33b00950016002834f001100160028b070d76015c0038009011200340398038801b0014581804100d220d403a8a4b002e0f845e48e00800f0104002800b00d200340048013112e001c4c08a4b00e628fc774882b106a0f84197876d0f4a1f0c673834d080a06242b4803f03510036004834f0012001400f800d0112015a006c0051606005c19d800c802f01cc4148e7f000a2c1c35d800920be1ecc3178b010c9e436457f400d80e620ac402800500120f8480e8d9713ca0a24054400980ae004c00489d70046185458c802b0456003401e833b131612f4706400d804600ac10d800900c6004a004c00900d200340f98028801b002403680688013008c30a8009004618347a688291cfe20ac40283ff0142090400b800d081d005e3d983eb07d230347a688310e422004415880507fe02841b086bb1f6a084433e8885139e274404885b30bea3e2c311400d96163bd4588400980461854004800d0046004c35d802b0436354400b80588013008c30a80930011005e05789aa801b008c015821b00261aec022800d0f7e15a42b08001011e02bc74b89868013008c35d853500120ca4039882b0f4a008c2de810116d6004c1a4832b012e005c03e40978046271c0578ade8013008c528802b001226aa049c3510025008e0028b070d76010454180931496008c3704093800a3634002804115062c1c3e980731056002c1f08bc90165010602b81ed008101b61c980aa808300146c64017853e1702009c2a10016287c02b800b002e0d3c4d180131436010450c8ffb060207b403440418016004c50d8017069e268c0b1806d0602122c306810a802f002c0028a148027001430a80128013086c05740058082005c0ae800500ae0c4403f8009019228e45588ab51c36195432790d91559010600b815d000a0c4402b807f0c8a022c0528096802f005c0498ab1156a010455686bb00e620b400283d10676044455782571a024362049c15d00e620d43e1856100020b1c5e4902100d1005e00580050c92015c02e80e7000a005c1ef86490126015a056c5570001001600280090726015c055c1f301f5001602b815d000a1464055400582ba005405c8005015a002c039882b0b9e02ca056c19b179220341fc8c82800b173c00240ab801600044e990a71bd102960cd8299014a2ec40f481e31919027632984011d761ef43e08693100a1c8419c40978ac20002001c0030211025600182008127000c81f4089800624ea040c0031df101fe001839680fb000c0c2406f80060c2a030c00304c1017600190a880ab000c7fc405180061be2025c0030d6100a6028821b001600a42a08dc308262472014c06100a200a4005800500aa086c02c821b0722086c37288310e42018c1278d271aa201740258a4e80c7104c52a40558052002c50d86e510621c840028a1f140601543068a1680c30144002823700c6014410d80290016018403480630dca20c4390882b0f260284028821b000a02b44eb80630dca20ac3c988310e420284028821b000a02b44148e7f001626ac20981350c1a269a031c6dd00520284028821b000a212449e825904461aec0574061943601666a88a5080a300ac00240399e9a056c37040298c2a0012006cab1015e26ea002c00b0006007c02886bb001a00a402b815d0142016401c89f3114a0e5c002405980a233fc0144051803e00340ae80a1143e2ad4853856113ae02940004005800a167a01cc1a513e500a60068068804701d441a401f801a002c00f80071495007e5418a150142))) (q (q (ReplayFast.packedGroup 6 0x445c2248cbb050e054402d801b0001004e022805f011600e4354804b007e16a406c8013003d012e02f8928807f005c2338045004600fc07583ae808b00547c6402f809a0832016c05f00c6022c005808d08ca00b43e78266804f3ddc0a5827d04e602c40a58285001a09cc00a8369004e037c2388e2c804f0da42358477048239aa010c05f00ad0026004802118da11c463c402188fa11cc734401981e203ac05f802f00463eec0a5801708c500160178053009601140118fbb004e006401081eb1906079c03d814b002a0012010c05300a2013c354805f019a034414d802100260054301405380be008c7dd802f0072005400b8285008a052c0028f8c808b017c7fb806a800b033c068802f004e0064273805f00ca0114029800480d742142d44007800e07f2002c06b000902560038b34806f00dc0024093800e2fda048c00704d5023e003808e811b001c0a6408b857e0012043c007097d0206003836280ff001c65b407d800e3a7203cc00717c901d65fa800480e7199c00240718c660012037c007221d01b60038fc480d323bc0024065989a0012031cbe1000901860038eaa80bf1c1c002405d8dce0012028c6d30009013e368800480971b3c0024049800e01a2023c0071531011600383fc8083001c0ff403f800e07da01ec00703f500ee0038a9e80731bac0024035800e26e2018c007000a1c1c0348a51006226ac6138e768063290c0018a4f0ca6055c51c402b87620012012c00700d20f9c4f94013800e0d8c1e9823a801b00143098e41001a314c23d8e2f001f0e8c002400d800e003c139803304fa369c00683610026119c23280cf06c600b40b384f680270014007905700262f8401a86ef00f201dc01580311c8a090431b808b183e055407c400d800a003c009861900f201dc01580311c8a0b7c0da87811d720034067803908ca00b414182411c0a00942fd8cc08073001401580311c8a0b7c0da87811d72003406780c5040a019482b8e3f0026185c5fa8f9f0dde38bc20f8047048200ec33480f5183d0036009800d08ce035428381590376053c6af403189a619d2012c087002601e482b802506aa043431f82bd1f110096003808700f2034c03b845b1d6203cc7c483fd004900ae00290570026030c06680d108ce118c5fa84330dde19a41b482411c89003e0028e41002638dc23a846d18a638bc1418e050056185c139827d088e00cc6d38e3f0062003c71382f505da39146fb83470bce1fd2018c0071c8211d4629801300620d840bd909309ed00c6720847518a60a0c702803300260c6c3c08eb9001a05ec0c08d5f1a22143422f400f884605ec0c08d5f001e3442015c0051c8211d4629861905062b2c6608e05002609f46d380dd04e600cc168820502fe17ec0da805f08a639141b4861d00560bbc17a8df71c4e08241f287868057001c1b0867506c605ec27b4013800a390400b80131c6e11d42368c531c5e038c065828319821864139827d017a38140198da704963912009c005000e005c009802b18a6038c09988ef17c23af4183402b800a001c00b8e4108f638bc2c788d3017e033c47781fe8027001c0028e4103f632dc38388ef0dd61b3c2338e3708ea11b4629804f1c5d00360158013001a0672009c005002623bc02b40138056314c5cc80131a2100ae015836102d21e6c07182730506369c6608033022e3812015c00501d605a401588ef1976432c6af86011a2100ae00387351abe39040b6800d1a21009634d829513c900464118029125a00140088619081d00460038005004a00a400586170c32184c01580691d520f9c22a81350caa035c153884110860ad403287a50fda3b6c08e8143024616b4008402b800e01a44f98a1b142e285422a81350b5a15ea014c005152a015a012c56900ae158c5528005000e23bc3688707012202943dd40238c2e001200fc0a121a1006e00d8fb31281006e2ba801a803b2b6c532857114dd006e2b78936802f184c00240158c320012004ce651cda11d463b4005800a001e0388056800b01cc00280090c8e001c020801d0036007c00b8069007e0114180833b0029006e00f8073000a0024323801d000e012c020872b002d004e0b88e40801b357c720816f1d7a314a003c0050c860022002c057003600141e980a1000e00347ae83c507920bb43168001015e320a006c3d3014203a4012800700de004c35783350686003406480fd015e02343168031078e3cbc0f681e7190603bc011401b80260f4c00280a1000e1bbc32680290d5e0cd400680c91f4e006c7c881e71a0d00a605083d31eba0f141e482ed03be320c3d380af0b510076009803c802b0f4c04e83e101ca0f12004c005000f0284003808d016e030406180c5002a00040408590800f0f4c02880070012007435783c507920bb4641401d8b4a0032004c08100ba0f4c00980cf015e003400086af090602e426584cf078a3f140208e4f07c2018403a806d1c3e00e4014825d0055001e1e98051002605dc00480070172000406484d5003900261e990e107920f1c3568a1c800f012438880070002073c7c74007802605dc024802507a603a403180bb01e201f4396869b006216347ef8009012618d4003812c80fb0f4c5958f2f1152052a031c0d304a2073486a800c8093077410a4025812e02d406440138026001405040238646) (ReplayFast.packedGroup 5 0x9040ab4007943e005c50b80290046005450a8a1b004a021413240059472292c26e8030800300a40008655002a2942000c0010016195400a8a1a80031b0c19680050b5a000400383e706ae40f40a08683080615ac3de882109e6143c2938008800f003c1b086590caa193c00a803b006a001c006400f9eca0012006c2a91a92407c14c80930d5a3dd2002c655000a008c00a8046800b1954002800d009e0f9c19686c306ae3b4c81e85e302821a0c2b584030f7a20842798526800b0cb432a8015004600141f383591285003600a80231649002632a801515bd000602e8000800f09ec000400580560006000808b00ad000602b80010102008c00380051e360004034805f017e008c00a8e8d001200342d4847108fa134471680cb18a1002675184c9088638ca002c00700d200040408015000a11b423b8e8d001a3a8c26484c51c7638f437d8e24800b00040688017000e01fc0028263006601a4067816500be00e43548081095a38a46b08b5105ba070c8688019035a344c661816b18aa0a0c13e812e800f000404081e70012004c0c3800f04e6001c5a88a42800f00042368477001a1314003401383ce01a400080cf0046005c0bd8167005a445c00982f2801f00240f380010102061c1398033001e356c7118365148500260058023003601a45cc8ebd00be00e435486a70002033c00b801503ce00b40a58ea3098602b407680088037445c22481e71f5500260008081019e03440118017002a0f2c036808f1cea002403e8286803302fc03f807921a1002615c802e800300547c68000800f008c003801303ce165c00a8ea302d2357471d850b00120604687872f0eba1f8c02c40098046002c0c38c5108f60024716401383c2079c034806100e2445c07f400783c2079c03480151d46008c7238e390026001c0308071222e0bca003c067002e35840e2851115b6114400340138046002c75e82f30013445c7d540079ac205a40c38d1304fa09cc07b90951b5200cc3aa82050086027a000c00102d2005c00a800d001203ac03b817b03020a0c13e82730066004c7038da91ac2344c07082050032119c2318507009e01cc03a8055018e1bbc87a8e291fa2001a00ccd61001a005c00a80df1c723e9428f84b11c522d4416c8df88027005c006802308ee11c402b806908ce110c7164007987e001c1e9808905860cdc0bb40098012315423c84731c62163c71c400988ee11f42388c4f0b1e3142000c00100d2015a000c017002a002c23380450026024404a8bef09be00040e681cb006e009c1318b511c8e2f4400e4001812a00f4011801700160104043806f0032052c004803704c6)) (q (ReplayFast.packedGroup 2 0x458780490052293434a8015009200045878a4d07ce2bfc0038b0b048234dc4e78021000500160088017130600060148015000a29440248015000a2c640008694800b00240008015004600a4003804900ae1a540024009802a00840118007160e00a42d6800901062952004c5e11316275c0018ab5162a) (ReplayFast.packedGroup 0 0x2c0118017000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28268 : (runProg 6 (evenMask 217) (s28268,get4 s28268 0) p28268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h64 h80 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u100 := (R u36 Z1818 36)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z810 80),Z5346,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6757,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z7684 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4210 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5610 u42 42) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R u36 Z1843 36) u52 52),Z6887,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u1 Z402 1),Z4659,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,(R (R Z5775 u42 42) u106 106),Z1197,Z1197⟩,⟨(R u121 Z2125 121),(R Z7114 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u80 Z583 80),(R (R Z5015 u42 42) u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1389,Z6114,Z1389,Z1389⟩,⟨Z2431,Z7327,Z2431,Z2431⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z5384,Z884,Z884⟩,⟨(R u1 Z1668 1),Z6799,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7729 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4327 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1072,Z5650,Z1072,Z1072⟩,⟨Z1928,Z6911,Z1928,Z1928⟩,(R u121 Z2952 121)⟩,⟨⟨Z454,(R (R (R Z4849 u42 42) u102 102) u106 106),Z454,Z454⟩,⟨(R u84 Z1225 84),Z5799,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2235,Z7158,Z2235,Z2235⟩,Z3335⟩,⟨⟨Z652,Z5049,Z652,Z652⟩,⟨Z1432,Z6506,Z1432,Z1432⟩,⟨Z2488,(R Z7394 u108 108),Z2488,Z2488⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z5462 u102 102),Z908,Z908⟩,⟨(R Z1737 u42 42),Z6824,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u126 Z2800 126),(R (R Z7759 u28 28) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4527 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1123,(R Z5729 u102 102),Z1123,Z1123⟩,⟨(R u7 Z1997 7),(R Z6996 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z493,(R Z4888 u127 127),Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5837 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u36 Z2262 36),Z7215,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3385⟩,⟨⟨(R u7 Z720 7),(R Z5261 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1490 93),Z6650,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2542 121),Z7580,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z5484,Z958,Z958⟩,⟨(R Z1813 u100 100),Z6856,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2848,(R Z7814 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4580 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z5759 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2047 36),Z7047,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z541,(R Z4965 u127 127),Z541,Z541⟩,⟨Z1341,Z5966,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3441⟩,⟨⟨(R u80 Z791 80),Z5288,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1553,Z6736,Z1553,Z1553⟩,⟨Z2613,Z7611,Z2613,Z2613⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5366 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u80 Z1635 80),Z6761,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2693 116),(R Z7694 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4218,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R (R Z5614 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1894,(R Z6891 u28 28),Z1894,Z1894⟩,Z2920⟩,⟨⟨(R u65 Z421 65),Z4683,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R (R Z5779 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,Z7123,Z2194,Z2194⟩,(R u126 Z3303 126)⟩,⟨⟨Z599,(R (R Z5019 u42 42) u106 106),Z599,Z599⟩,⟨Z1393,Z6138,Z1393,Z1393⟩,⟨Z2440,Z7338,Z2440,Z2440⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5394,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),Z6807,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2746,(R (R Z7737 u28 28) u108 108),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R (R Z5710 u42 42) u102 102) u106 106),Z1082,Z1082⟩,⟨(R u46 Z1939 46),Z6920,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2957 121)⟩,⟨⟨Z469,(R (R Z4861 u42 42) u106 106),Z469,Z469⟩,⟨Z1232,Z5812,Z1232,Z1232⟩,⟨(R Z2239 u108 108),(R Z7163 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3351⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5211 u102 102),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1436,(R Z6546 u28 28),Z1436,Z1436⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7527 u28 28) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3939,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R Z5466 u42 42) u106 106),Z917,Z917⟩,⟨(R (R Z1762 u100 100) u106 106),Z6833,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u126 Z2813 126),(R (R Z7765 u28 28) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4543 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,(R Z5734 u102 102),Z1127,Z1127⟩,⟨(R u71 Z2013 71),Z7016,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z514,Z4895,Z514,Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5852 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),Z7222,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3412⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5269 u42 42) u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6713,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2550 121),(R Z7588 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4079 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5496,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1817,Z6864,Z1817,Z1817⟩,⟨Z2855,(R Z7827 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z364 71),Z4590,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R (R Z5763 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7054,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u116 Z3115 116)⟩,⟨⟨Z546,(R Z4990 u127 127),Z546,Z546⟩,⟨(R Z1363 u28 28),(R Z5990 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7273,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3447⟩,⟨⟨(R u80 Z798 80),Z5299,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1562,Z6741,Z1562,Z1562⟩,⟨Z2633,Z7615,Z2633,Z2633⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z5374 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1642 80),Z6767,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7708 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z268,Z4239,Z268,Z268⟩,⟨(R Z1049 u29 29),Z5626,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1914,Z6895,Z1914,Z1914⟩,Z2928⟩,⟨⟨(R u65 Z428 65),(R Z4719 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),(R (R Z5783 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,(R Z7132 u28 28),Z2207,Z2207⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z625 u29 29),Z5031,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1424,Z6370,Z1424,Z1424⟩,⟨(R Z2451 u127 127),(R Z7349 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(R (R Z5433 u42 42) u106 106),Z899,Z899⟩,⟨(R u65 Z1700 65),Z6812,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2758,(R (R Z7744 u28 28) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),(R Z4427 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5714 u42 42) u102 102) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6931,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z480,(R (R Z4865 u42 42) u106 106),Z480,Z480⟩,⟨(R u57 Z1245 57),Z5819,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,Z7176,Z2248,Z2248⟩,Z3357⟩,⟨⟨Z683,Z5218,Z683,Z683⟩,⟨(R u84 Z1440 84),Z6602,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2515 57),(R Z7542 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4010 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R (R Z5470 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1768 36),(R Z6841 u28 28),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2826,Z7779,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4559 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5745 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z7037,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z519,Z4929,Z519,Z519⟩,⟨Z1322,Z5866,Z1322,Z1322⟩,⟨Z2334,Z7233,Z2334,Z2334⟩,Z3418⟩,⟨⟨(R u71 Z742 71),(R (R Z5273 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6720,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7592 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5506,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u36 Z1823 36),Z6869,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4610,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1172 71),(R (R (R Z5767 u42 42) u106 106) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7064 u108 108),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u126 Z3203 126)⟩,⟨⟨Z561,(R Z5007 u102 102),Z561,Z561⟩,⟨Z1370,Z6010,Z1370,Z1370⟩,⟨Z2407,(R Z7283 u108 108),Z2407,Z2407⟩,Z3458⟩,⟨⟨(R u80 Z802 80),(R Z5312 u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1579 u29 29),Z6747,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2643 116),(R Z7629 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R Z5378 u42 42) u106 106),Z859,Z859⟩,⟨Z1654,Z6773,Z1654,Z1654⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7718,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z287,(R (R Z4275 u42 42) u106 106),Z287,Z287⟩,⟨(R u93 Z1058 93),Z5640,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1922 u102 102),Z6900,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u57 Z2947 57)⟩,⟨⟨Z440,Z4776,Z440,Z440⟩,⟨(R u84 Z1220 84),(R (R (R Z5787 u42 42) u106 106) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2226,Z7147,Z2226,Z2226⟩,Z3323⟩,⟨⟨Z632,Z5038,Z632,Z632⟩,⟨(R u84 Z1428 84),Z6422,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2455 46),(R Z7379 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,Z6817,Z1706,Z1706⟩,⟨(R Z2767 u125 125),(R (R Z7750 u28 28) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4462,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R Z5721 u102 102),Z1107,Z1107⟩,⟨(R u7 Z1992 7),(R Z6982 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨(R Z489 u106 106),Z4870,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u121 Z1271 121),Z5825,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,Z7187,Z2252,Z2252⟩,Z3376⟩,⟨⟨(R Z703 u110 110),Z5244,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u93 Z1476 93),Z6626,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u57 Z2524 57),(R Z7568 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),Z5476,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z6847 u28 28),Z1791,Z1791⟩,⟨Z2836,Z7800,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4567 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5755 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z7042,Z2030,Z2030⟩,(R u121 Z3060 121)⟩,⟨⟨Z526,Z4946,Z526,Z526⟩,⟨Z1337,(R Z5872 u127 127),Z1337,Z1337⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7244 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3427⟩,⟨⟨(R u71 Z749 71),Z5277,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1542 126),Z6730,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2598 116),Z7605,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4111,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1010 84),(R Z5605 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1831 36),(R Z6878 u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2878⟩,⟨⟨(R u1 Z392 1),Z4639,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R (R Z5771 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R Z7097 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z574,(R (R Z5011 u102 102) u127 127),Z574,Z574⟩,⟨Z1375,Z6030,Z1375,Z1375⟩,⟨Z2426,Z7320,Z2426,Z2426⟩,Z3495⟩,⟨⟨(R u80 Z806 80),Z5321,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1590 93),Z6752,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2649 116),(R (R Z7648 u28 28) u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z5363 u42 42) u102 102) u106 106),Z811,Z811⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6758,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2657,(R Z7690 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4211 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5611 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,Z6888,Z1871,Z1871⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u1 Z405 1),Z4666,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1198,(R (R Z5776 u42 42) u106 106),Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z7117,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u80 Z584 80),(R (R Z5016 u42 42) u106 106),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1390,Z6118,Z1390,Z1390⟩,⟨Z2432,(R Z7328 u108 108),Z2432,Z2432⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R Z5389 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),Z6800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7733 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4331 u42 42) u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1076,(R Z5652 u127 127),Z1076,Z1076⟩,⟨Z1931,(R Z6913 u108 108),Z1931,Z1931⟩,(R u121 Z2953 121)⟩,⟨⟨Z457,(R Z4854 u102 102),Z457,Z457⟩,⟨(R u84 Z1226 84),Z5800,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2236 u108 108),(R Z7159 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3337⟩,⟨⟨Z657,(R (R Z5198 u42 42) u106 106),Z657,Z657⟩,⟨Z1433,(R Z6518 u108 108),Z1433,Z1433⟩,⟨(R u80 Z2489 80),(R Z7491 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R (R Z5463 u102 102) u127 127),Z909,Z909⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6825 u108 108),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u126 Z2803 126),(R Z7760 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4531 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,(R Z5730 u102 102),Z1124,Z1124⟩,⟨(R u71 Z2007 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z496,Z4891,Z496,Z496⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5844,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2265 u42 42),Z7216,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3386⟩,⟨⟨(R u7 Z722 7),(R Z5266 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6674 u108 108),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2544 121),Z7583,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5485,Z969,Z969⟩,⟨(R Z1814 u100 100),Z6858,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2851,(R Z7823 u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4582 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,Z7048,Z2064,Z2064⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z543,(R (R Z4981 u42 42) u106 106),Z543,Z543⟩,⟨Z1355,Z5974,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7265,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3443⟩,⟨⟨(R u80 Z794 80),Z5289,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1558,Z6737,Z1558,Z1558⟩,⟨Z2626,Z7612,Z2626,Z2626⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R Z5367 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1637,Z6763,Z1637,Z1637⟩,⟨(R u116 Z2694 116),(R Z7696 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4221,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5615 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1897,Z6892,Z1897,Z1897⟩,(R u116 Z2921 116)⟩,⟨⟨(R u65 Z422 65),(R Z4691 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R (R Z5780 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2196,(R Z7124 u108 108),Z2196,Z2196⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5020 u42 42) u106 106) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1421,(R Z6194 u28 28),Z1421,Z1421⟩,⟨(R Z2448 u127 127),(R Z7339 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z5405,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1694 65),(R Z6808 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2749,(R Z7740 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z306 7),Z4347,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R (R (R Z5711 u42 42) u102 102) u106 106),Z1088,Z1088⟩,⟨(R u46 Z1942 46),Z6921,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2961 121)⟩,⟨⟨Z472,(R (R Z4862 u42 42) u106 106),Z472,Z472⟩,⟨Z1235,(R Z5815 u127 127),Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z7166,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3352⟩,⟨⟨(R u80 Z679 80),(R (R Z5212 u42 42) u106 106),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u84 Z1437 84),(R Z6550 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2507,(R Z7528 u28 28),Z2507,Z2507⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3983,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5467 u42 42) u106 106),Z935,Z935⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6835 u108 108),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2816 126),Z7769,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4551 u102 102) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1128,(R Z5735 u102 102),Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R Z7018 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z515,(R Z4897 u127 127),Z515,Z515⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5856 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),(R Z7223 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3413⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5270 u42 42) u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6714,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2551 121),(R Z7589 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4081 u42 42) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5498 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1819 36),(R Z6865 u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2863,(R Z7829 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4591,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1167 71),(R (R Z5764 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7056,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R Z3120 u108 108)⟩,⟨⟨Z548,(R (R (R Z5002 u42 42) u102 102) u106 106),Z548,Z548⟩,⟨(R Z1364 u28 28),Z5994,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z7274 u108 108),Z2401,Z2401⟩,Z3449⟩,⟨⟨(R u80 Z799 80),Z5305,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1563,Z6742,Z1563,Z1563⟩,⟨(R Z2634 u52 52),Z7618,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z5375 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1644 80),Z6768,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7713,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z269,Z4243,Z269,Z269⟩,⟨(R u93 Z1051 93),Z5628,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1919 u102 102),Z6896,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4741 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),(R (R Z5784 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2209,(R (R Z7133 u28 28) u108 108),Z2209,Z2209⟩,Z3317⟩,⟨⟨(R u93 Z628 93),Z5033,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1425 84),(R Z6386 u108 108),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2452 u127 127),(R Z7356 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨(R u84 Z901 84),Z5434,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),Z6813,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,(R Z7745 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4429 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5715 u42 42) u102 102) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z6961 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z483,(R (R Z4866 u42 42) u106 106),Z483,Z483⟩,⟨(R u121 Z1265 121),Z5820,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,Z7177,Z2249,Z2249⟩,Z3372⟩,⟨⟨(R u80 Z689 80),Z5220,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1443,Z6610,Z1443,Z1443⟩,⟨(R u57 Z2518 57),Z7547,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R Z5471 u42 42) u106 106),Z943,Z943⟩,⟨(R u36 Z1771 36),(R Z6843 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2827,(R Z7787 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4562 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R (R Z5752 u102 102) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z7039,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z522,(R Z4941 u102 102),Z522,Z522⟩,⟨Z1326,(R Z5868 u127 127),Z1326,Z1326⟩,⟨Z2336,(R Z7234 u108 108),Z2336,Z2336⟩,Z3422⟩,⟨⟨(R u71 Z745 71),(R (R Z5274 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6724,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7593 u28 28) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4095,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u36 Z1825 36),(R Z6870 u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z370 71),Z4614,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R (R Z5768 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z7090,Z2083,Z2083⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5008 u102 102),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1372,(R Z6014 u108 108),Z1372,Z1372⟩,⟨Z2412,(R Z7289 u108 108),Z2412,Z2412⟩,Z3488⟩,⟨⟨(R u80 Z803 80),(R (R Z5317 u42 42) u106 106),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u93 Z1580 93),Z6748,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2645 116),Z7638,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z5379 u42 42) u106 106),Z864,Z864⟩,⟨Z1659,Z6774,Z1659,Z1659⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7719 u108 108),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z290,Z4278,Z290,Z290⟩,⟨(R u93 Z1060 93),Z5645,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1923,Z6904,Z1923,Z1923⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z443,(R (R Z4789 u42 42) u106 106),Z443,Z443⟩,⟨(R u84 Z1221 84),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2230,(R Z7148 u108 108),Z2230,Z2230⟩,Z3325⟩,⟨⟨(R u93 Z635 93),Z5039,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1429 84),(R Z6434 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2456 46),Z7382,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R Z5456 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,⟨(R Z2769 u125 125),(R Z7751 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4513 u42 42) u102 102) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5726 u102 102),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6987,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z490 u106 106),Z4872,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5829,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2259 36),Z7202,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3378⟩,⟨⟨Z705,(R (R (R Z5258 u42 42) u102 102) u106 106),Z705,Z705⟩,⟨(R u93 Z1484 93),Z6634,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2535 121),Z7571,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z5478,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1802,Z6849,Z1802,Z1802⟩,⟨Z2837,(R Z7808 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4571 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5756 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2041 36),(R Z7043 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R Z3069 u127 127)⟩,⟨⟨Z529,(R (R Z4956 u42 42) u106 106),Z529,Z529⟩,⟨Z1338,Z5954,Z1338,Z1338⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7249 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3428⟩,⟨⟨(R u71 Z751 71),Z5281,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1544 126),Z6731,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2599 116),Z7606,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3665⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4119 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5607 u102 102) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u36 Z1833 36),(R Z6880 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2888⟩,⟨⟨(R u1 Z396 1),(R Z4647 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1186,(R (R Z5772 u42 42) u106 106),Z1186,Z1186⟩,⟨(R Z2105 u42 42),Z7100,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3231⟩,⟨⟨(R u80 Z577 80),(R (R Z5012 u42 42) u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1384,(R Z6062 u28 28),Z1384,Z1384⟩,⟨Z2427,(R Z7322 u28 28),Z2427,Z2427⟩,Z3498⟩,⟨⟨(R u80 Z807 80),(R Z5326 u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1591 93),Z6753,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2651,Z7668,Z2651,Z2651⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5364 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6759,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z7692 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4213 u42 42) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5612 u42 42) u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1885,Z6889,Z1885,Z1885⟩,(R u116 Z2910 116)⟩,⟨⟨(R u65 Z415 65),(R Z4671 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,(R (R Z5777 u42 42) u106 106),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R Z7118 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u80 Z589 80),(R (R Z5017 u42 42) u106 106),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1391,Z6126,Z1391,Z1391⟩,⟨Z2434,Z7331,Z2434,Z2434⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z5391,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1677 1),(R Z6802 u108 108),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7734 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4332 u42 42) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1077,(R (R (R Z5708 u42 42) u102 102) u106 106),Z1077,Z1077⟩,⟨(R u46 Z1935 46),Z6916,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z462 u42 42),(R (R Z4859 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1227 84),Z5804,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2237 u108 108),Z7160,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3339⟩,⟨⟨(R u46 Z659 46),Z5200,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u84 Z1434 84),(R Z6538 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u80 Z2490 80),Z7516,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R (R Z5464 u42 42) u106 106),Z910,Z910⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6828,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u126 Z2807 126),(R Z7762 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,(R (R Z5731 u102 102) u127 127),Z1125,Z1125⟩,⟨(R u71 Z2010 71),(R Z6998 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z499,(R Z4893 u127 127),Z499,Z499⟩,⟨Z1288,(R Z5846 u127 127),Z1288,Z1288⟩,⟨Z2295,(R Z7217 u28 28),Z2295,Z2295⟩,Z3388⟩,⟨⟨(R u7 Z723 7),(R (R Z5267 u102 102) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6690 u108 108),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7584 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5489,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1815 u100 100),(R Z6859 u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2852,Z7824,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4583 u42 42) u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1161 71),(R (R Z5761 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z7049 u108 108),Z2076,Z2076⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z544,Z4986,Z544,Z544⟩,⟨Z1358,Z5978,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7268 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3445⟩,⟨⟨(R u80 Z796 80),Z5296,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1559,(R Z6738 u28 28),Z1559,Z1559⟩,⟨Z2629,Z7613,Z2629,Z2629⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5372 u102 102) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1638 80),Z6765,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7705,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1046,Z1046⟩,⟨Z1908,Z6893,Z1908,Z1908⟩,(R u116 Z2923 116)⟩,⟨⟨(R u65 Z424 65),Z4702,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R (R Z5781 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2198,(R Z7129 u28 28),Z2198,Z2198⟩,(R u126 Z3305 126)⟩,⟨⟨Z621,Z5021,Z621,Z621⟩,⟨(R u84 Z1422 84),Z6206,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2449,Z7345,Z2449,Z2449⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z5407 u127 127),Z895,Z895⟩,⟨(R u65 Z1695 65),Z6810,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2755,(R Z7741 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z309 7),Z4359,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z5712 u42 42) u102 102) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,Z6924,Z1977,Z1977⟩,(R u121 Z2962 121)⟩,⟨⟨Z477,(R (R Z4863 u42 42) u106 106),Z477,Z477⟩,⟨(R u57 Z1239 57),(R Z5816 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z7169 u108 108),Z2241,Z2241⟩,Z3353⟩,⟨⟨(R u80 Z680 80),Z5214,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u84 Z1438 84),(R (R Z6554 u28 28) u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2509 57),(R Z7530 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R (R Z5468 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z6838,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R Z2821 u102 102),Z7777,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4554 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5736 u102 102),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z7026,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z517,(R Z4926 u102 102),Z517,Z517⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5861 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z7226,Z2310,Z2310⟩,Z3415⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5271 u42 42) u106 106),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6715,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2556,(R Z7590 u28 28),Z2556,Z2556⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4082 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5501,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u36 Z1820 36),Z6866,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2864,(R Z7843 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z367 71),Z4594,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R Z5765 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u102 102),Z7057,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u126 Z3200 126)⟩,⟨⟨Z550,(R Z5003 u102 102),Z550,Z550⟩,⟨(R Z1365 u28 28),Z5998,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,Z7275,Z2402,Z2402⟩,Z3452⟩,⟨⟨(R u80 Z800 80),(R Z5306 u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1572,Z6743,Z1572,Z1572⟩,⟨(R Z2635 u52 52),(R Z7619 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5376 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u80 Z1646 80),Z6771,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7714 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z270,(R Z4251 u127 127),Z270,Z270⟩,⟨(R u93 Z1054 93),(R Z5637 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1920 u102 102),(R Z6897 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z431 65),(R Z4773 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1217,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1217,Z1217⟩,⟨Z2210,(R Z7136 u28 28),Z2210,Z2210⟩,Z3319⟩,⟨⟨Z629,(R Z5035 u127 127),Z629,Z629⟩,⟨Z1426,(R Z6410 u28 28),Z1426,Z1426⟩,⟨(R Z2453 u127 127),(R (R Z7358 u28 28) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),Z5437,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),(R Z6814 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2764,(R Z7747 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4431 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6966,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z487,(R (R (R Z4867 u42 42) u106 106) u127 127),Z487,Z487⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5821,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u36 Z2250 36),Z7182,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3373⟩,⟨⟨(R u80 Z690 80),(R (R Z5237 u42 42) u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u93 Z1474 93),(R Z6614 u108 108),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u57 Z2521 57),(R Z7548 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1773 36),(R (R Z6844 u28 28) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2830,Z7798,Z2830,Z2830⟩⟩,⟨⟨Z334,(R (R Z4563 u42 42) u106 106),Z334,Z334⟩,⟨(R u7 Z1139 7),(R (R Z5753 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z7040,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3058 121)⟩,⟨⟨Z523,(R (R Z4942 u42 42) u106 106),Z523,Z523⟩,⟨Z1331,Z5869,Z1331,Z1331⟩,⟨Z2339,Z7240,Z2339,Z2339⟩,Z3424⟩,⟨⟨(R u71 Z746 71),(R (R Z5275 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1539 126),Z6726,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7594 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3656⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4099,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5599 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1827 36),(R Z6874 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2876 u127 127)⟩,⟨⟨Z387,Z4628,Z387,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5769 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z7091 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5009 u102 102),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1373,Z6018,Z1373,Z1373⟩,⟨Z2413,Z7307,Z2413,Z2413⟩,Z3489⟩,⟨⟨(R u80 Z804 80),Z5318,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u93 Z1581 93),Z6750,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2646 116),(R Z7639 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,(R (R Z5380 u42 42) u106 106),Z873,Z873⟩,⟨(R u1 Z1663 1),(R Z6775 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z7723 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z294,Z4284,Z294,Z294⟩,⟨(R u93 Z1064 93),(R Z5646 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1925,Z6905,Z1925,Z1925⟩,(R u121 Z2949 121)⟩,⟨⟨Z446,(R (R Z4803 u42 42) u106 106),Z446,Z446⟩,⟨Z1222,Z5793,Z1222,Z1222⟩,⟨Z2233,Z7153,Z2233,Z2233⟩,Z3326⟩,⟨⟨(R u93 Z644 93),Z5040,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1430,(R Z6494 u28 28),Z1430,Z1430⟩,⟨Z2459,Z7383,Z2459,Z2459⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R Z5458 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1715 36),Z6822,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2770 u125 125),(R Z7753 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4515 u42 42) u102 102) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,(R Z5727 u102 102),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R Z6988 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z491 u106 106),(R Z4875 u127 127),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1276 121),Z5832,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2260 36),Z7209,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3382⟩,⟨⟨(R u7 Z716 7),(R Z5259 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1485 93),(R Z6638 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2538 121),(R Z7574 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3615⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,⟨(R u84 Z950 84),(R Z5480 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1805,(R Z6852 u108 108),Z1805,Z1805⟩,⟨Z2838,Z7811,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4575 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5757 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2042 36),Z7045,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3071⟩,⟨⟨Z535,Z4962,Z535,Z535⟩,⟨Z1339,Z5958,Z1339,Z1339⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3430⟩,⟨⟨(R u80 Z787 80),Z5286,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u126 Z1545 126),Z6732,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2602 116),Z7607,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3670⟩⟩,⟨⟨⟨Z194,Z4191,Z194,Z194⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5608 u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u36 Z1836 36),Z6884,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4651,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1191,Z1191⟩,⟨(R u121 Z2121 121),Z7102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u80 Z578 80),(R (R Z5013 u42 42) u106 106),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1386,Z6070,Z1386,Z1386⟩,⟨Z2428,Z7324,Z2428,Z2428⟩,Z3500⟩,⟨⟨(R u80 Z808 80),(R (R Z5342 u42 42) u106 106),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1604 u127 127),(R Z6754 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2652,(R Z7669 u108 108),Z2652,Z2652⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5365 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,(R Z6760 u108 108),Z1633,Z1633⟩,⟨Z2665,(R (R Z7693 u28 28) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4215 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5613 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z6890,Z1893,Z1893⟩,(R u116 Z2916 116)⟩,⟨⟨(R u65 Z418 65),Z4679,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5778 u42 42) u106 106) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,Z7121,Z2189,Z2189⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z596 u108 108),(R (R Z5018 u42 42) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1392,(R Z6130 u28 28),Z1392,Z1392⟩,⟨Z2438,Z7335,Z2438,Z2438⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5392,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1689 65),Z6806,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7736 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),Z4334,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1079,(R (R (R Z5709 u42 42) u102 102) u106 106),Z1079,Z1079⟩,⟨Z1937,Z6919,Z1937,Z1937⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z464 u42 42),(R (R Z4860 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1228,(R Z5810 u127 127),Z1228,Z1228⟩,⟨(R Z2238 u108 108),Z7162,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3341⟩,⟨⟨(R u46 Z670 46),Z5203,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1435 84),(R Z6542 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u80 Z2500 80),(R Z7526 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R (R Z5465 u42 42) u106 106),Z915,Z915⟩,⟨(R (R Z1761 u100 100) u102 102),Z6832,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u126 Z2809 126),(R (R Z7763 u28 28) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4542 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1126,(R Z5732 u102 102),Z1126,Z1126⟩,⟨(R u71 Z2012 71),(R Z7012 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z503,Z4894,Z503,Z503⟩,⟨Z1296,(R Z5851 u127 127),Z1296,Z1296⟩,⟨(R u46 Z2297 46),Z7221,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3390⟩,⟨⟨(R u7 Z725 7),(R (R Z5268 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6698 u108 108),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2548 121),Z7587,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),(R Z5493 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1816 u100 100),Z6863,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2854,Z7826,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5762 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7052,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u116 Z3106 116)⟩,⟨⟨Z545,Z4988,Z545,Z545⟩,⟨Z1361,Z5986,Z1361,Z1361⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7271,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3446⟩,⟨⟨(R u80 Z797 80),(R Z5297 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1560,Z6740,Z1560,Z1560⟩,⟨Z2632,(R Z7614 u108 108),Z2632,Z2632⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5373 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1640 80),Z6766,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2697 116),Z7707,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨(R Z1047 u29 29),(R Z5624 u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1911,Z6894,Z1911,Z1911⟩,Z2924⟩,⟨⟨(R u65 Z427 65),Z4711,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1210,Z1210⟩,⟨Z2202,(R Z7130 u28 28),Z2202,Z2202⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z624 u29 29),Z5025,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1423,(R Z6362 u28 28),Z1423,Z1423⟩,⟨(R Z2450 u127 127),Z7348,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5411 u127 127),Z897,Z897⟩,⟨(R u65 Z1698 65),Z6811,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2757,(R Z7743 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z312 7),(R Z4367 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5713 u42 42) u102 102) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6926,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z478,(R (R Z4864 u42 42) u106 106),Z478,Z478⟩,⟨(R u57 Z1244 57),Z5817,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u36 Z2247 36),Z7175,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3355⟩,⟨⟨(R u80 Z681 80),Z5216,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1439,(R Z6586 u108 108),Z1439,Z1439⟩,⟨(R u57 Z2512 57),Z7539,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4007 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R Z5469 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,(R Z6840 u28 28),Z1765,Z1765⟩,⟨Z2825,(R Z7778 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4555 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5743 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z7027 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z518,(R (R Z4927 u42 42) u106 106),Z518,Z518⟩,⟨Z1317,Z5864,Z1317,Z1317⟩,⟨Z2332,Z7227,Z2332,Z2332⟩,Z3417⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5272 u42 42) u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6719,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2560,(R Z7591 u28 28),Z2560,Z2560⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4083 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5502 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1822 36),Z6868,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2872 u127 127),(R Z7845 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4602,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1171 71),(R (R Z5766 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),Z7060,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u126 Z3201 126)⟩,⟨⟨Z555,(R Z5006 u102 102),Z555,Z555⟩,⟨Z1368,Z6002,Z1368,Z1368⟩,⟨Z2404,(R Z7279 u108 108),Z2404,Z2404⟩,Z3454⟩,⟨⟨(R u80 Z801 80),Z5310,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1574 u29 29),(R Z6744 u108 108),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2642 116),(R Z7623 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5377 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u80 Z1652 80),Z6772,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7715,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z271,(R (R Z4274 u42 42) u106 106),Z271,Z271⟩,⟨Z1056,Z5639,Z1056,Z1056⟩,⟨(R Z1921 u102 102),Z6898,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u57 Z2946 57)⟩,⟨⟨Z436,(R (R Z4774 u42 42) u106 106),Z436,Z436⟩,⟨(R u84 Z1219 84),(R (R Z5786 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2213,Z7145,Z2213,Z2213⟩,Z3321⟩,⟨⟨(R u93 Z631 93),Z5036,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1427,Z6418,Z1427,Z1427⟩,⟨Z2454,Z7370,Z2454,Z2454⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),Z5439,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),Z6815,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2766 u125 125),(R Z7749 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4449,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R Z5717 u102 102),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6967 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z488 u106 106),Z4869,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 Z1270 121),Z5824,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2251 36),(R Z7184 u108 108),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3375⟩,⟨⟨(R u80 Z692 80),Z5239,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u93 Z1475 93),Z6618,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u57 Z2522 57),(R Z7557 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),Z5473,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1782,(R Z6845 u28 28),Z1782,Z1782⟩,⟨Z2832,(R Z7799 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4564 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5754 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2024,Z7041,Z2024,Z2024⟩,(R u121 Z3059 121)⟩,⟨⟨Z525,Z4945,Z525,Z525⟩,⟨Z1336,(R Z5871 u127 127),Z1336,Z1336⟩,⟨(R (R Z2342 u110 110) u125 125),Z7243,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3425⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1541 126),(R Z6727 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7596 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4107,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5600 u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u36 Z1829 36),Z6875,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u1 Z389 1),Z4635,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,(R (R Z5770 u42 42) u106 106),Z1177,Z1177⟩,⟨(R u57 Z2097 57),Z7094,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u80 Z573 80),(R Z5010 u102 102),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1374,Z6026,Z1374,Z1374⟩,⟨Z2423,Z7312,Z2423,Z2423⟩,Z3491⟩,⟨⟨(R u80 Z805 80),Z5319,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1582 93),Z6751,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2647 116),(R Z7647 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R (R (R Z5381 u42 42) u106 106) u127 127),Z882,Z882⟩,⟨(R u1 Z1666 1),Z6778,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z7727 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u102 102),Z4303,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1067 93),Z5647,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u46 Z1926 46),Z6906,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2951 121)⟩,⟨⟨Z452,(R (R Z4828 u42 42) u106 106),Z452,Z452⟩,⟨Z1223,Z5794,Z1223,Z1223⟩,⟨Z2234,(R Z7154 u108 108),Z2234,Z2234⟩,Z3333⟩,⟨⟨Z647,(R Z5046 u127 127),Z647,Z647⟩,⟨(R u84 Z1431 84),Z6502,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7391,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R Z5460 u102 102),Z907,Z907⟩,⟨(R u36 Z1724 36),Z6823,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2771 u125 125),(R Z7754 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4521 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,(R Z5728 u102 102),Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R Z6995 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z492 u106 106),Z4876,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1277 121),(R Z5836 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R Z7211 u108 108),Z2261,Z2261⟩,Z3384⟩,⟨⟨(R u7 Z719 7),(R Z5260 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1487 93),Z6642,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2541 121),(R Z7578 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3616⟩⟩,⟨⟨⟨Z88,(R Z4046 u127 127),Z88,Z88⟩,⟨(R u84 Z952 84),Z5482,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1808,Z6853,Z1808,Z1808⟩,⟨Z2839,(R Z7812 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4579 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R (R Z5758 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z7046,Z2044,Z2044⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z540,Z4964,Z540,Z540⟩,⟨Z1340,Z5962,Z1340,Z1340⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7252 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3437⟩,⟨⟨(R u80 Z788 80),Z5287,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u126 Z1546 126),Z6735,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2611,(R Z7608 u108 108),Z2611,Z2611⟩,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4195,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5609 u42 42) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6885,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u1 Z401 1),Z4654,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1196,(R (R Z5774 u42 42) u106 106),Z1196,Z1196⟩,⟨(R u121 Z2123 121),(R Z7103 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z580,(R (R Z5014 u42 42) u106 106),Z580,Z580⟩,⟨Z1388,(R Z6086 u108 108),Z1388,Z1388⟩,⟨Z2429,Z7326,Z2429,Z2429⟩,Z3501⟩,⟨⟨(R u80 Z809 80),Z5344,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,Z6756,Z1606,Z1606⟩,⟨Z2655,(R Z7678 u108 108),Z2655,Z2655⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28268 ok28268)
