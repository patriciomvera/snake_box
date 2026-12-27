import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27045 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864790089333997620) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 1026937271729553492) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843413) (lf 1130534361910591562) (lf 1843413) (lf 1843413)) (lf 1008889888743620632)) (node (node (lf 7527046280383705464964) (lf 8486367065097252634678) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098979476296204436) (lf 137997836353544) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16040911015) (lf 765688905285763084) (lf 16040911015) (lf 16040911015)) (lf 774702702684110872)) (node (node (lf 18143619768329) (lf 1035947767908483130) (lf 18143619768329) (lf 18143619768329)) (node (lf 140750441922744) (lf 16844587030) (lf 140750441922744) (lf 140750441922744)) (node (lf 811091) (lf 909817289648668694) (lf 811091) (lf 811091)) (lf 8855419023669752184856)) (node (node (lf 12148056227) (lf 981901273039798344) (lf 12148056227) (lf 12148056227)) (node (lf 43985633099844) (lf 137999715909668) (lf 43985633099844) (lf 43985633099844)) (node (lf 3211535) (lf 7010555471708161441828) (lf 3211535) (lf 3211535)) (lf 1117018062383251484))) (node (node (node (lf 1597603) (lf 1117004869854134324) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 1026940568922259546) (lf 12819226795) (lf 12819226795)) (node (lf 50033282596890) (lf 909801896485847048) (lf 50033282596890) (lf 50033282596890)) (lf 94567328989228)) (node (node (lf 11879456909) (lf 954863185017077814) (lf 11879456909) (lf 11879456909)) (node (lf 101717107974297) (lf 1130517864806744072) (lf 101717107974297) (lf 101717107974297)) (node (lf 58830516477995) (lf 882806691430170636) (lf 58830516477995) (lf 58830516477995)) (lf 819738698957897752)) (node (node (lf 981871590655615114) (lf 16643866682) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042021443) (lf 16845094934) (lf 55531042021443) (lf 55531042021443)) (node (lf 7986798647) (lf 936859778536783894) (lf 7986798647) (lf 7986798647)) (lf 7822194192156302082076)) (node (node (lf 56628540137507) (lf 125351439925320) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062963875027697804) (lf 1103512761730449446) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3244315) (lf 7453277330577507614758) (lf 3244315) (lf 3244315)) (lf 864785690750566444))) (node (node (node (lf 10000375941) (lf 8486511179185817124916) (lf 10000375941) (lf 10000375941)) (node (lf 12953460909) (lf 8855473106447699329120) (lf 12953460909) (lf 12953460909)) (node (lf 6510215200) (lf 1071957875511640072) (lf 6510215200) (lf 6510215200)) (lf 105562445430848)) (node (node (lf 46731190542357) (lf 100064014712886) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115739) (lf 1130500272888872972) (lf 34638576115739) (lf 34638576115739)) (node (lf 62129856897103) (lf 6272586620770541846548) (lf 62129856897103) (lf 62129856897103)) (lf 8265006119719660945432)) (node (node (lf 12819095707) (lf 8486457142587358347328) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 134701314785312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826908110910) (lf 7453367395972985421850) (lf 69826908110910) (lf 69826908110910)) (lf 864776894657544220)) (node (node (lf 1515687) (lf 8486457149184428113996) (lf 1515687) (lf 1515687)) (node (lf 1712209) (lf 1130511270421233712) (lf 1712209) (lf 1712209)) (node (lf 3162411) (lf 909828291207708714) (lf 3162411) (lf 3162411)) (lf 1080958476085690412))) (node (node (node (lf 1400971) (lf 1117024661063729204) (lf 1400971) (lf 1400971)) (node (lf 12148170915) (lf 1080989263351119972) (lf 12148170915) (lf 12148170915)) (node (lf 6778798148) (lf 6493920523659648335884) (lf 6778798148) (lf 6778798148)) (lf 136355549110384)) (node (node (lf 117108525670533) (lf 126450682888250) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144030826654) (lf 1103473178103300116) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129789599792) (lf 855785094202769428) (lf 62129789599792) (lf 62129789599792)) (lf 8265060162915189489688)) (node (node (lf 6644129827) (lf 8855464081656258527296) (lf 6644129827) (lf 6644129827)) (node (lf 12175328513094859710530) (lf 138004682096672) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 3260675) (lf 130854232637472) (lf 3260675) (lf 3260675)) (lf 8412670146501176623132)) (node (node (lf 1342130966025822242) (lf 136353133084748) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 132505178579089) (lf 138004682702958) (lf 132505178579089) (lf 132505178579089)) (node (lf 3342667) (lf 936853188446388286) (lf 3342667) (lf 3342667)) (lf 1117015864433705004)))) (node (node (node (node (lf 548883) (lf 8855301945472603127860) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 1035944470984310868) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843353) (lf 138004682096734) (lf 1843353) (lf 1843353)) (lf 819740903416971292)) (node (node (lf 1187979) (lf 1035927976699035702) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1130494775062216712) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892581) (lf 936825693675978764) (lf 1892581) (lf 1892581)) (lf 8412490000317058220056)) (node (node (lf 101165338624136) (lf 119855223881786) (lf 101165338624136) (lf 101165338624136)) (node (lf 5033730115) (lf 137999849668630) (lf 5033730115) (lf 5033730115)) (node (lf 2056437) (lf 909820588183601174) (lf 2056437) (lf 2056437)) (lf 8486511163792654336024)) (node (node (lf 12148121765) (lf 136353669611592) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 1103478676869480486) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326223) (lf 936849888569327652) (lf 3326223) (lf 3326223)) (lf 136349911859228))) (node (node (node (lf 1409359877) (lf 8486457135990288580660) (lf 1409359877) (lf 1409359877)) (node (lf 16040583343) (lf 8855473103149164445786) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034767) (lf 7674584199774221926408) (lf 53332690034767) (lf 53332690034767)) (lf 954863185889493046)) (node (node (lf 14027202705) (lf 1117012566569861174) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 1130534357481406472) (lf 136902151184567) (lf 136902151184567)) (node (lf 58830449360938) (lf 7231979437793722482700) (lf 58830449360938) (lf 58830449360938)) (lf 8412535036313332006936)) (node (node (lf 18143888236565) (lf 16644030522) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1130493676758532122) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056411) (lf 101165404782618) (lf 2056411) (lf 2056411)) (lf 8412526031313100505116)) (node (node (lf 1324114369164140578) (lf 126450951569480) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5436465227) (lf 138001058709546) (lf 5436465227) (lf 5436465227)) (node (lf 3178785) (lf 936849888703545382) (lf 3178785) (lf 3178785)) (lf 136350985044012))) (node (node (node (lf 13221666949) (lf 1008905281033994292) (lf 13221666949) (lf 13221666949)) (node (lf 132503030833297) (lf 136354475098208) (lf 132503030833297) (lf 132503030833297)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483)) (lf 954875280517398604)) (node (node (lf 83418980732527781374738436) (lf 105557948629050) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34088820293658) (lf 1130517865075179532) (lf 34088820293658) (lf 34088820293658)) (node (lf 13503584177088541573198) (lf 7453178241490100633620) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 1116998270905221144)) (node (node (lf 53330676293661) (lf 8265123235300205346880) (lf 53330676293661) (lf 53330676293661)) (node (lf 15436726466) (lf 138000520839200) (lf 15436726466) (lf 15436726466)) (node (lf 17249018081) (lf 909817289648668704) (lf 17249018081) (lf 17249018081)) (lf 85770363158556)) (node (node (lf 1450149) (lf 8265123241897275113548) (lf 1450149) (lf 1450149)) (node (lf 62127843434569) (lf 138000521216048) (lf 62127843434569) (lf 62127843434569)) (node (lf 3309867) (lf 7453340383171314171946) (lf 3309867) (lf 3309867)) (lf 1117004869317263404))) (node (node (node (lf 1206988891270258692) (lf 954863182198292534) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 819754100241744018) (lf 136354877915238) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15369789637) (lf 7453151215494289850380) (lf 15369789637) (lf 15369789637)) (lf 7084252369413516525592)) (node (node (lf 7822122132367603810436) (lf 8456306746) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864796144030826654) (lf 1130500273425743892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175194289) (lf 1071957876316946452) (lf 16175194289) (lf 16175194289)) (lf 8043735262827291246616)) (node (node (lf 15235063971) (lf 1117019164310814784) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1130496975964553252) (lf 120410416455883) (lf 120410416455883)) (node (lf 3178761) (lf 1071961172301299744) (lf 3178761) (lf 3178761)) (lf 954848891365916700)) (node (node (lf 783720904639398026) (lf 8855419056655101018196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080978823360118928) (lf 138001460740158) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3318163) (lf 1071964475802632260) (lf 3318163) (lf 3318163)) (lf 1117019162968637484)))) (node (node (node (node (lf 1204357) (lf 1035926877187407924) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 1117024663211212884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136354475966616) (lf 7010429355525432049672) (lf 136354475966616) (lf 136354475966616)) (lf 1008892087766876188)) (node (node (lf 1302667) (lf 100064014434358) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 134702523547656) (lf 105015777091751) (lf 105015777091751)) (node (lf 16712081637) (lf 828753600296828940) (lf 16712081637) (lf 16712081637)) (lf 7822230218754297856024)) (node (node (lf 50031738707987) (lf 123153758814266) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 16443179030) (lf 13624713411) (lf 13624713411)) (node (lf 1859763) (lf 111063023042582) (lf 1859763) (lf 1859763)) (lf 8855464059666025971736)) (node (node (lf 15369412773) (lf 136354072313928) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 1103486373450989606) (lf 130305886871693) (lf 130305886871693)) (node (lf 3162391) (lf 7674701308757696561188) (lf 3162391) (lf 3162391)) (lf 810742498040643628))) (node (node (node (lf 2483134469) (lf 954862085505450036) (lf 2483134469) (lf 2483134469)) (node (lf 167130062790700) (lf 119855224012890) (lf 167130062790700) (lf 167130062790700)) (node (lf 1576312652513886286) (lf 7231889363602151653384) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 100064887291958)) (node (node (lf 1812127763) (lf 1026920777712959542) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184565) (lf 137998104789004) (lf 136902151184565) (lf 136902151184565)) (node (lf 15906676941) (lf 7453367388276404027404) (lf 15906676941) (lf 15906676941)) (lf 83567716024344)) (node (node (lf 17594132414484) (lf 1080969471201968192) (lf 17594132414484) (lf 17594132414484)) (node (lf 125908377182403) (lf 138001058578458) (lf 125908377182403) (lf 125908377182403)) (node (lf 2105581) (lf 7453223280784909303834) (lf 2105581) (lf 2105581)) (lf 1116991674103791644)) (node (node (lf 11879637157) (lf 131948912394312) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 1130517867088445482) (lf 7449731147) (lf 7449731147)) (node (lf 3178789) (lf 7453340380972290916390) (lf 3178789) (lf 3178789)) (lf 864785693569187884))) (node (node (node (lf 145137145552900) (lf 1026919679543509044) (lf 145137145552900) (lf 145137145552900)) (node (lf 1466419) (lf 1035953265735155812) (lf 1466419) (lf 1466419)) (node (lf 6913024067) (lf 909801897828368392) (lf 6913024067) (lf 6913024067)) (lf 1008922874092453972)) (node (node (lf 117108525670547) (lf 1026926274868150330) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 1130534357749841932) (lf 35738356244535) (lf 35738356244535)) (node (lf 1080995317645164718) (lf 855765297221861396) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008889885857742872)) (node (node (lf 1297089473536073756) (lf 1117012567240949824) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 43985364615176) (lf 134703328296992) (lf 43985364615176) (lf 43985364615176)) (node (lf 17248821441) (lf 909820588183601184) (lf 17248821441) (lf 17248821441)) (lf 864776897476165660)) (node (node (lf 12416589961) (lf 8412724216084984234060) (lf 12416589961) (lf 12416589961)) (node (lf 62128917192781) (lf 138001461477438) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260721) (lf 909828291610361904) (lf 3260721) (lf 3260721)) (lf 8855392013067104190508))) (node (node (node (lf 95118293082253) (lf 100062672142390) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140413874196) (lf 136355549003888) (lf 29140413874196) (lf 29140413874196)) (node (lf 1892455) (lf 693631310174011404) (lf 1892455) (lf 1892455)) (lf 8264843990133075312664)) (node (node (lf 7822230220957885309060) (lf 136353132675130) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362584112) (lf 1130507970007253012) (lf 4362584112) (lf 4362584112)) (node (lf 16175177905) (lf 7674755343157132083220) (lf 16175177905) (lf 16175177905)) (lf 954846691000483864)) (node (node (lf 12013887651) (lf 1117024661869035584) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 138001058660388) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3293449) (lf 111056983244832) (lf 3293449) (lf 3293449)) (lf 981870487788011548)) (node (node (lf 1417261) (lf 8486511196778003169364) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 1103496271069052996) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 7453367415764194721854) (lf 3252619) (lf 3252619)) (lf 1117024660526858284)))) (node (node (node (node (lf 1335435) (lf 98964502806580) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 8855446081551400173658) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 909801896485765128) (lf 52232909840411) (lf 52232909840411)) (lf 85771236130844)) (node (node (lf 1695903) (lf 8265096208204882935862) (lf 1695903) (lf 1695903)) (node (lf 104465954168998) (lf 1130511267736879112) (lf 104465954168998) (lf 104465954168998)) (node (lf 136355549855972) (lf 828759097855049740) (lf 136355549855972) (lf 136355549855972)) (lf 810731502924365848)) (node (node (lf 1270064576834265106) (lf 126450951569466) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15235375299) (lf 138002265882646) (lf 15235375299) (lf 15235375299)) (node (lf 2007253) (lf 882809985133166614) (lf 2007253) (lf 2007253)) (lf 1080947480969691160)) (node (node (lf 125905692565637) (lf 1080987063388209224) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 1103496269055787046) (lf 130305886822541) (lf 130305886822541)) (node (lf 3293463) (lf 909817290991157284) (lf 3293463) (lf 3293463)) (lf 819749695013699628))) (node (node (node (lf 9463472261) (lf 8855419039062914973748) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 1026943867457142880) (lf 11879702701) (lf 11879702701)) (node (lf 53332689952801) (lf 882806691161735176) (lf 53332689952801) (lf 53332689952801)) (lf 9329000506)) (node (node (lf 12013756563) (lf 1117019163639726134) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1130494775330652172) (lf 16711688377) (lf 16711688377)) (node (lf 1957999) (lf 936830091722407956) (lf 1957999) (lf 1957999)) (lf 136349642866712)) (node (node (lf 10537353364) (lf 8265060184905422045248) (lf 10537353364) (lf 10537353364)) (node (lf 125908377182341) (lf 137999044821018) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826975227967) (lf 7453277323980437848090) (lf 69826975227967) (lf 69826975227967)) (lf 8043600157037493141532)) (node (node (lf 12416589991) (lf 131949851967560) (lf 12416589991) (lf 12416589991)) (node (lf 16040730831) (lf 138001058758704) (lf 16040730831) (lf 16040730831)) (node (lf 3211559) (lf 828759099868315690) (lf 3211559) (lf 3211559)) (lf 954857684640268332))) (node (node (node (lf 9731907717) (lf 1035926878798266420) (lf 9731907717) (lf 9731907717)) (node (lf 3557187603) (lf 1080989262411546724) (lf 3557187603) (lf 3557187603)) (node (lf 15504007363) (lf 666609712812425228) (lf 15504007363) (lf 15504007363)) (lf 136354072715354)) (node (node (lf 99516071190661) (lf 105561572507706) (lf 99516071190661) (lf 99516071190661)) (node (lf 1432213955031851066) (lf 134700106776596) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1974385) (lf 828753600833699860) (lf 1974385) (lf 1974385)) (lf 1080947480969412632)) (node (node (lf 2885984291) (lf 8855446067257749012544) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 138002668584992) (lf 58829979623499) (lf 58829979623499)) (node (lf 3195139) (lf 107764488110112) (lf 3195139) (lf 3195139)) (lf 136349911416860)) (node (node (lf 828759099600830600) (lf 1117019165116121164) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12396716473473078771784) (lf 138002669437008) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 3277119) (lf 7453340386469849055280) (lf 3277119) (lf 3277119)) (lf 8486484153190006341676))) (node (node (node (lf 112711552835717) (lf 864791188845625398) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973625493) (lf 1130484879457419272) (lf 101716973625493) (lf 101716973625493)) (node (lf 531485236082262054) (lf 828747003226963980) (lf 531485236082262054) (lf 531485236082262054)) (lf 8855139800492854706200)) (node (node (lf 152835740327954) (lf 136353669611578) (lf 152835740327954) (lf 152835740327954)) (node (lf 141300197744825) (lf 1103512760522489876) (lf 141300197744825) (lf 141300197744825)) (node (lf 141303419117745) (lf 909811792090447894) (lf 141303419117745) (lf 141303419117745)) (lf 8265123213309972791320)) (node (node (lf 55528894341157) (lf 112157300195400) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1130514568150859812) (lf 44535388921925) (lf 44535388921925)) (node (lf 3244301) (lf 7453232293481722200100) (lf 3244301) (lf 3244301)) (lf 8412724189696705167388)) (node (node (lf 26941055082509) (lf 1008922873220038740) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734747664404) (lf 1130517869235929162) (lf 46734747664404) (lf 46734747664404)) (node (lf 774702708119928856) (lf 909831584642318398) (lf 774702708119928856) (lf 774702708119928856)) (lf 1116992775226048564))))) (node (node (node (node (node (lf 286725) (lf 8043645206227906461748) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 1035944469642133588) (lf 97318390292621) (lf 97318390292621)) (node (lf 2040021) (lf 138002668699728) (lf 2040021) (lf 2040021)) (lf 136349643530264)) (node (node (lf 7527046286980976582794) (lf 864791191127326774) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 1103472077786349576) (lf 1499191) (lf 1499191)) (node (lf 1892519) (lf 101164465258508) (lf 1892519) (lf 1892519)) (lf 774702703623634968)) (node (node (lf 18143619751945) (lf 119853881704506) (lf 18143619751945) (lf 18143619751945)) (node (lf 140750441922736) (lf 134701180551190) (lf 140750441922736) (lf 140750441922736)) (node (lf 811059) (lf 936838887815544854) (lf 811059) (lf 811059)) (lf 1117012564556595224)) (node (node (lf 15369281699) (lf 1026937269984591944) (lf 15369281699) (lf 15369281699)) (node (lf 43985633099788) (lf 1103512761596231716) (lf 43985633099788) (lf 43985633099788)) (node (lf 3244303) (lf 7453277329477995986980) (lf 3244303) (lf 3244303)) (lf 1117019161894895644))) (node (node (node (lf 873787397950750852) (lf 8043735278220454035508) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16040452267) (lf 8855464095949909688410) (lf 16040452267) (lf 16040452267)) (node (lf 16779010250) (lf 936823494652723208) (lf 16779010250) (lf 16779010250)) (lf 136350985707564)) (node (node (lf 14026940557) (lf 8412697182392592056374) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297269) (lf 134699301978120) (lf 136901614297269) (lf 136901614297269)) (node (lf 60480320979018) (lf 909828289194442764) (lf 60480320979018) (lf 60480320979018)) (lf 7084369463003828371480)) (node (node (lf 981870491076804746) (lf 8456585274) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734412161093) (lf 134706147213334) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105593) (lf 111056983244822) (lf 2105593) (lf 2105593)) (lf 8412490002516081475612)) (node (node (lf 161631833481250) (lf 1080989262411497544) (lf 161631833481250) (lf 161631833481250)) (node (lf 1062962225558880396) (lf 1130534359494672422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083)) (lf 94562832302124))) (node (node (node (lf 11074117765) (lf 1008905279691817012) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 1117019166458298464) (lf 11879686289) (lf 11879686289)) (node (lf 17248821457) (lf 7231979435594699227144) (lf 17248821457) (lf 17248821457)) (lf 116557561364552)) (node (node (lf 46732801155093) (lf 1117024661197946934) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 134702523580428) (lf 34638576050203) (lf 34638576050203)) (node (lf 69826438324327) (lf 6493947549655459119124) (lf 69826438324327) (lf 69826438324327)) (lf 8412580072309605793816)) (node (node (lf 12751986842) (lf 8855392024062220468288) (lf 12751986842) (lf 12751986842)) (node (lf 1026937276964839556) (lf 137999849668640) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826907979838) (lf 7674755346455666966554) (lf 69826907979838) (lf 69826907979838)) (lf 918820090991296540)) (node (node (lf 1368201) (lf 954875278302806092) (lf 1368201) (lf 1368201)) (node (lf 53331750412365) (lf 1130514568956166192) (lf 53331750412365) (lf 53331750412365)) (node (lf 3195179) (lf 936849888971980842) (lf 3195179) (lf 3195179)) (lf 136350985158700))) (node (node (node (lf 1663115) (lf 136351522471988) (lf 1663115) (lf 1663115)) (node (lf 12148170899) (lf 136354743697508) (lf 12148170899) (lf 12148170899)) (node (lf 6778798116) (lf 828743704692031500) (lf 6778798116) (lf 6778798116)) (lf 16644137086)) (node (node (lf 117110136348821) (lf 7114129466) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565935550638) (lf 1130494775867523092) (lf 105565935550638) (lf 105565935550638)) (node (lf 7583957040) (lf 909828289731313684) (lf 7583957040) (lf 7583957040)) (lf 8412634115505134338072)) (node (node (lf 11208532131) (lf 1117018064799170624) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519692063703115) (lf 1103473179177041956) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 3285391) (lf 882809985133166624) (lf 3285391) (lf 3285391)) (lf 8486457122796149047324)) (node (node (lf 1342130966965354539) (lf 8412697198885266473044) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 132506252353681) (lf 1130511271360757822) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178833) (lf 1071961177267748926) (lf 3178833) (lf 3178833)) (lf 8855464070661142249516)))) (node (node (node (node (lf 548899) (lf 1116998272784269364) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 1080980466318524500) (lf 130303739076749) (lf 130303739076749)) (node (lf 2039961) (lf 5460866824533992112136) (lf 2039961) (lf 2039961)) (lf 85771235688476)) (node (node (lf 1302673) (lf 100062672257078) (lf 1302673) (lf 1302673)) (node (lf 65425170161703) (lf 1130496974085505032) (lf 65425170161703) (lf 65425170161703)) (node (lf 16712081639) (lf 828752500785184780) (lf 16712081639) (lf 16712081639)) (lf 1116987275788779544)) (node (node (lf 1269787) (lf 1026943867054456890) (lf 1269787) (lf 1269787)) (node (lf 5570650179) (lf 138000118136854) (lf 5570650179) (lf 5570650179)) (node (lf 2007219) (lf 909823886718533654) (lf 2007219) (lf 2007219)) (lf 8855446045267516456984)) (node (node (lf 11611185285) (lf 116556688949320) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323595) (lf 1130500274633703462) (lf 130306155323595) (lf 130306155323595)) (node (lf 3178773) (lf 1071957877390688292) (lf 3178773) (lf 3178773)) (lf 810742495758942252))) (node (node (node (lf 2483101701) (lf 954862084163272756) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 1117019166055645274) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825498701915) (lf 828753600028393480) (lf 69825498701915) (lf 69825498701915)) (lf 981884783653765174)) (node (node (lf 1204243) (lf 981884782781349942) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 134699569823756) (lf 12416639129) (lf 12416639129)) (node (lf 16175177957) (lf 7453340366678639755276) (lf 16175177957) (lf 16175177957)) (lf 1116992773347000344)) (node (node (lf 18143888236557) (lf 954868679756546112) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 1130494776270176282) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2105595) (lf 855768595756744730) (lf 2105595) (lf 2105595)) (lf 8486313007608072929308)) (node (node (lf 12282355879) (lf 1080990361923141704) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 1130507971483648042) (lf 6376005711) (lf 6376005711)) (node (lf 3211553) (lf 101166210596902) (lf 3211553) (lf 3211553)) (lf 94566456180780))) (node (node (node (lf 13221798021) (lf 1026919678201331764) (lf 13221798021) (lf 13221798021)) (node (lf 12953460881) (lf 1117024664016519264) (lf 12953460881) (lf 12953460881)) (node (lf 7181475939) (lf 7674728314962298044424) (lf 7181475939) (lf 7181475939)) (lf 981896878281670732)) (node (node (lf 99516071190675) (lf 954868679756480570) (lf 99516071190675) (lf 99516071190675)) (node (lf 34088820228122) (lf 134699570413580) (lf 34088820228122) (lf 34088820228122)) (node (lf 13503584177088541540430) (lf 7674539170375017906196) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 864774699795087384)) (node (node (lf 53330676293657) (lf 8486484164185122619456) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 16443179040) (lf 44535120437257) (lf 44535120437257)) (node (lf 17249018049) (lf 936838887815544864) (lf 17249018049) (lf 17249018049)) (lf 8043645193033766928412)) (node (node (lf 12416491657) (lf 8412697194487219961932) (lf 12416491657) (lf 12416491657)) (node (lf 62128917192783) (lf 1103512762401538096) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178801) (lf 7674701312056231444522) (lf 3178801) (lf 3178801)) (lf 8043735273822407524396))) (node (node (node (lf 1207006483456303108) (lf 981884780365168694) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1482805) (lf 136355548889194) (lf 1482805) (lf 1482805)) (node (lf 15369789605) (lf 7674512144379207122956) (lf 15369789605) (lf 15369789605)) (lf 702645109585575960)) (node (node (lf 7822230220957885309074) (lf 954875276826345530) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015575691422) (lf 134702523645972) (lf 105015575691422) (lf 105015575691422)) (node (lf 141303419363537) (lf 7231979442191768993812) (lf 141303419363537) (lf 141303419363537)) (lf 8265096191712208519192)) (node (node (lf 11476983971) (lf 1035933475868033088) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1103478676735262756) (lf 120410282221763) (lf 120410282221763)) (node (lf 3211529) (lf 909834881834975264) (lf 3211529) (lf 3211529)) (lf 8265123215508996046876)) (node (node (lf 95669055742090) (lf 1117012568583127124) (lf 95669055742090) (lf 95669055742090)) (node (lf 1080987069898670224) (lf 1130534361105285182) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3342687) (lf 936859785516154954) (lf 3342687) (lf 3342687)) (lf 1080958476085968940)))) (node (node (node (node (lf 1335429) (lf 98963160629300) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 1080980467258097748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 7453151213295266594824) (lf 1794139) (lf 1794139)) (lf 85771235967004)) (node (node (lf 1433739) (lf 7822338321638029361206) (lf 1433739) (lf 1433739)) (node (lf 855785096552530086) (lf 138001058430984) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1974501) (lf 7453232280287582666764) (lf 1974501) (lf 1974501)) (lf 8043591147639215128600)) (node (node (lf 1270046982634954770) (lf 1080989262411497530) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 15235326147) (lf 16845832214) (lf 15235326147) (lf 15235326147)) (node (lf 137455329886386) (lf 114361557975062) (lf 137455329886386) (lf 137455329886386)) (lf 1117018062114816024)) (node (node (lf 15369281669) (lf 119855223881800) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323589) (lf 1130507971215212582) (lf 130306155323589) (lf 130306155323589)) (node (lf 3211543) (lf 8781505953182282924068) (lf 3211543) (lf 3211543)) (lf 1116991675177533484))) (node (node (node (lf 4630618117) (lf 8412697181293080428596) (lf 4630618117) (lf 4630618117)) (node (lf 167133284016172) (lf 1117024663613866074) (lf 167133284016172) (lf 167133284016172)) (node (lf 12913288357932669026382) (lf 7453250292487068925960) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 9328721978)) (node (node (lf 5570224147) (lf 8855464076158700388406) (lf 5570224147) (lf 5570224147)) (node (lf 12416622745) (lf 1103472078054785036) (lf 12416622745) (lf 12416622745)) (node (lf 15906676909) (lf 693635708220522516) (lf 15906676909) (lf 15906676909)) (lf 954846689523875864)) (node (node (lf 15944663597068) (lf 136352327336000) (lf 15944663597068) (lf 15944663597068)) (node (lf 125908377247941) (lf 1130507970409906202) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007277) (lf 828753601236353050) (lf 2007277) (lf 2007277)) (lf 810733703289798684)) (node (node (lf 12416508069) (lf 16643866696) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 138000118562858) (lf 7449862223) (lf 7449862223)) (node (lf 3195173) (lf 7674701309857208188966) (lf 3195173) (lf 3195173)) (lf 8855301941074556616748))) (node (node (node (lf 1188989885655097348) (lf 1035926877456089140) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3691421747) (lf 8855473108646722584676) (lf 3691421747) (lf 3691421747)) (node (lf 15504023779) (lf 8781559980984648679432) (lf 15504023779) (lf 15504023779)) (lf 136353670062164)) (node (node (lf 117110136283283) (lf 1035933474257109050) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 134700106694676) (lf 69823350956091) (lf 69823350956091)) (node (lf 131957436039342) (lf 909808493555613716) (lf 131957436039342) (lf 131957436039342)) (lf 1026904284635660312)) (node (node (lf 1297089473536073752) (lf 981890280339488832) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1663051) (lf 134703730999328) (lf 1663051) (lf 1663051)) (node (lf 1157561459784024256) (lf 855780690384781344) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 8855301932278463594524)) (node (node (lf 1515697) (lf 1117015866581188684) (lf 1515697) (lf 1515697)) (node (lf 62128917192777) (lf 134703329247300) (lf 62128917192777) (lf 62128917192777)) (node (lf 3309873) (lf 936849889374634032) (lf 3309873) (lf 3309873)) (lf 1117009267363840044))) (node (node (node (lf 112710479126669) (lf 1080963973643714614) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557064724) (lf 1103458883646619656) (lf 3557064724) (lf 3557064724)) (node (lf 61029808365607) (lf 909804095509020684) (lf 61029808365607) (lf 61029808365607)) (lf 8412417942723020161048)) (node (node (lf 1252030384833749010) (lf 1008922871206674490) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 4362584096) (lf 1103489670777962516) (lf 4362584096) (lf 4362584096)) (node (lf 132507057660081) (lf 909808494898135060) (lf 132507057660081) (lf 132507057660081)) (lf 8855392002071987912728)) (node (node (lf 15235113123) (lf 136352327778368) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 1103486373316771876) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3326217) (lf 1071967769371164704) (lf 3326217) (lf 3326217)) (lf 8855419025868775440412)) (node (node (lf 26941055131685) (lf 1008922871877861460) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 134703328510020) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7674728344649111994430) (lf 3187075) (lf 3187075)) (lf 136350985601068)))) (node (node (node (node (lf 1597579) (lf 8265060178308352278580) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 1117015867520712794) (lf 12819243183) (lf 12819243183)) (node (lf 50033349713947) (lf 936823494652641288) (lf 50033349713947) (lf 50033349713947)) (lf 94567328596012)) (node (node (lf 1695919) (lf 8486457137089800208438) (lf 1695919) (lf 1695919)) (node (lf 104465887019174) (lf 1103492968507588616) (lf 104465887019174) (lf 104465887019174)) (node (lf 61030076801099) (lf 7010555458514021908492) (lf 61030076801099) (lf 61030076801099)) (lf 8855247886883911794712)) (node (node (lf 120407194837147) (lf 136354877718586) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 134704133701654) (lf 1613893) (lf 1613893)) (node (lf 2007221) (lf 909831583300042774) (lf 2007221) (lf 2007221)) (lf 136349643259928)) (node (node (lf 125906229436549) (lf 136354475016264) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062963875027697860) (lf 1130517866820010022) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3326231) (lf 828755801064947750) (lf 3326231) (lf 3326231)) (lf 819749697295401004))) (node (node (node (lf 10000343173) (lf 1117012566435643444) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783085) (lf 1117018066946654304) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510329936) (lf 909828288926007304) (lf 6510329936) (lf 6510329936)) (lf 131950724382778)) (node (node (lf 1220629) (lf 1035927978309894198) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1103475376589717516) (lf 16711622809) (lf 16711622809)) (node (lf 62129856929895) (lf 693635708623208468) (lf 62129856929895) (lf 62129856929895)) (lf 83571339903000)) (node (node (lf 10537353356) (lf 8855355995265201438784) (lf 10537353356) (lf 10537353356)) (node (lf 1026937276964839618) (lf 1130534358689366042) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826975096895) (lf 909828290133966874) (lf 69826975096895) (lf 69826975096895)) (lf 819740901202378780)) (node (node (lf 11879637129) (lf 16644030536) (lf 11879637129) (lf 11879637129)) (node (lf 1695947) (lf 1103486374122078256) (lf 1695947) (lf 1695947)) (node (lf 3227943) (lf 7453277332776530870314) (lf 3227943) (lf 3227943)) (lf 1008900880974020652))) (node (node (node (lf 83572548509828) (lf 1080962874132480052) (lf 83572548509828) (lf 83572548509828)) (node (lf 3959873587) (lf 136354743533668) (lf 3959873587) (lf 3959873587)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (lf 119856096591962)) (node (node (lf 117108257235077) (lf 112155286896698) (lf 117108257235077) (lf 117108257235077)) (node (lf 1432213954964701238) (lf 137998641659924) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 62129856716849) (lf 7453232284685629177876) (lf 62129856716849) (lf 62129856716849)) (lf 136349642981400)) (node (node (lf 2886000675) (lf 1117015865775882304) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 16442441760) (lf 58829979639883) (lf 58829979639883)) (node (lf 3219847) (lf 111063023042592) (lf 3219847) (lf 3219847)) (lf 85770363273244)) (node (node (lf 1400875) (lf 136353132920908) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 16443179102) (lf 123709085573325) (lf 123709085573325)) (node (lf 3350935) (lf 7674701315354766327856) (lf 3350935) (lf 3350935)) (lf 8855419034664868462636))) (node (node (node (lf 112711552966797) (lf 7822284278442500816950) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098979476296319140) (lf 134699301388296) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1892579) (lf 7010456379322219577356) (lf 1892579) (lf 1892579)) (lf 1116978479695626264)) (node (node (lf 1253401) (lf 116556688949306) (lf 1253401) (lf 1253401)) (node (lf 141300197744817) (lf 1130534358286712852) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445818464107209818288) (lf 12348293142) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 8412697165899917639704)) (node (node (lf 55528894275589) (lf 1080976068271767624) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 1103496268921569316) (lf 44535388921869) (lf 44535388921869)) (node (lf 3293453) (lf 828755800930730020) (lf 3293453) (lf 3293453)) (lf 8486511165991677591580)) (node (node (lf 26391299309604) (lf 8486529211176512684116) (lf 26391299309604) (lf 26391299309604)) (node (lf 5704810516) (lf 134703731163210) (lf 5704810516) (lf 5704810516)) (node (lf 819738704393715736) (lf 8781560010671462629438) (lf 819738704393715736) (lf 819738704393715736)) (lf 98960878813236))))) (node (node (node (node (node (lf 548869) (lf 8486367063997741006900) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 8855473099850629562452) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745049) (lf 1130534362313244752) (lf 1745049) (lf 1745049)) (lf 83572212875288)) (node (node (lf 7527046286980775231620) (lf 1116998272918487094) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307680295) (lf 1130493675550572552) (lf 34638307680295) (lf 34638307680295)) (node (lf 16040911015) (lf 855760899175350284) (lf 16040911015) (lf 16040911015)) (lf 8043555118842196099096)) (node (node (lf 10268876937) (lf 1080983764853276730) (lf 10268876937) (lf 10268876937)) (node (lf 140750441873584) (lf 137999715434518) (lf 140750441873584) (lf 140750441873584)) (node (lf 679987) (lf 101166210138134) (lf 679987) (lf 679987)) (lf 981868290106933272)) (node (node (lf 125905692565667) (lf 1035944469373550664) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336164282380) (lf 1130534359360454692) (lf 42336164282380) (lf 42336164282380)) (node (lf 3260687) (lf 855785095276511268) (lf 3260687) (lf 3260687)) (lf 136349911695388))) (node (node (node (lf 1089541) (lf 8265096207105371308084) (lf 1089541) (lf 1089541)) (node (lf 12819226791) (lf 1117018066544001114) (lf 12819226791) (lf 12819226791)) (node (lf 16779010202) (lf 828752500516749320) (lf 16779010202) (lf 16779010202)) (lf 136351522578484)) (node (node (lf 11879456905) (lf 8486484158687564480566) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 137997836861448) (lf 12953526455) (lf 12953526455)) (node (lf 60480320978986) (lf 936849886958714892) (lf 60480320978986) (lf 60480320978986)) (lf 819738699897421848)) (node (node (lf 981871590588432522) (lf 136355548889146) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 138004682096662) (lf 55530505183301) (lf 55530505183301)) (node (lf 17249018041) (lf 747682203089240090) (lf 17249018041) (lf 17249018041)) (lf 1116987276057215004)) (node (node (lf 161635054706722) (lf 136354743484488) (lf 161635054706722) (lf 161635054706722)) (node (lf 1062963875027648652) (lf 1103478677137915946) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3293467) (lf 882806693175001126) (lf 3293467) (lf 3293467)) (lf 981879282807029804))) (node (node (node (lf 13221601413) (lf 8855446060660679245876) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 1035951068054077536) (lf 16174686381) (lf 16174686381)) (node (lf 17181712592) (lf 7453340364479616499720) (lf 17181712592) (lf 17181712592)) (lf 119856096297032)) (node (node (lf 46732801187861) (lf 1080963974583681078) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 1130507969470382092) (lf 32439015923739) (lf 32439015923739)) (node (lf 69826438324303) (lf 828747003763834900) (lf 69826438324303) (lf 69826438324303)) (lf 8486367048604578218008)) (node (node (lf 35736342732825) (lf 1117009268706017344) (lf 35736342732825) (lf 35736342732825)) (node (lf 1695939) (lf 138000118136864) (lf 1695939) (lf 1695939)) (node (lf 69826371108926) (lf 909811793433018394) (lf 69826371108926) (lf 69826371108926)) (lf 981870486714007580)) (node (node (lf 12416589989) (lf 8855392030659290234956) (lf 12416589989) (lf 12416589989)) (node (lf 62127843434573) (lf 1103496269726875696) (lf 62127843434573) (lf 62127843434573)) (node (lf 3244331) (lf 1071957877793341482) (lf 3244331) (lf 3244331)) (lf 94566456295468))) (node (node (node (lf 1155085) (lf 864791188308705334) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 136354877751398) (lf 12282388643) (lf 12282388643)) (node (lf 55531914428452) (lf 7010429357724455305228) (lf 55531914428452) (lf 55531914428452)) (lf 6715317487938654404632)) (node (node (lf 117110136283269) (lf 131948912115770) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935550622) (lf 1130496974890811412) (lf 105565935550622) (lf 105565935550622)) (node (lf 16175194349) (lf 936849887495585812) (lf 16175194349) (lf 16175194349)) (lf 8855355973274968883224)) (node (node (lf 11476967587) (lf 1026926276613275712) (lf 11476967587) (lf 11476967587)) (node (lf 12175328519692063694914) (lf 1130494776941264932) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 3293443) (lf 909831583300042784) (lf 3293443) (lf 3293443)) (lf 8855392004271011168284)) (node (node (lf 1342130966965346338) (lf 8486484175180238897236) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1080987069898670284) (lf 1130514569895690302) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3342673) (lf 909834889216999492) (lf 3342673) (lf 3342673)) (lf 1117018063456993324)))) (node (node (node (node (lf 1161964990027153412) (lf 918833285130944564) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 792728653582860428) (lf 136353669791828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711950549) (lf 7453115184498247565320) (lf 16711950549) (lf 16711950549)) (lf 918820095219302428)) (node (node (lf 1433745) (lf 1080963973643829302) (lf 1433745) (lf 1433745)) (node (lf 531458844581576742) (lf 1103478674856214536) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1974503) (lf 7010501415318493364236) (lf 1974503) (lf 1974503)) (lf 774702707247513624)) (node (node (lf 50029725442067) (lf 1035951066443415610) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644392003) (lf 134701985955862) (lf 6644392003) (lf 6644392003)) (node (lf 2056419) (lf 104465953177622) (lf 2056419) (lf 2056419)) (lf 1117015863091527704)) (node (node (lf 15369347237) (lf 1026940568519524424) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 134702523793446) (lf 114912724082829) (lf 114912724082829)) (node (lf 3195157) (lf 7231979450987862016036) (lf 3195157) (lf 3195157)) (lf 8043591158634331406380))) (node (node (node (lf 4630585349) (lf 8855392017465150701620) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 1080983764853407834) (lf 1450033) (lf 1450033)) (node (lf 69825498701903) (lf 7453232278088559411208) (lf 69825498701903) (lf 69825498701903)) (lf 1008906381418037302)) (node (node (lf 1543675923) (lf 8412724203990356328502) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 137998104707084) (lf 12953526453) (lf 12953526453)) (node (lf 16175177933) (lf 7674701295563557027852) (lf 16175177933) (lf 16175177933)) (lf 819738703521300504)) (node (node (lf 15944730714125) (lf 1026926274868215872) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 1130496975293464602) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056429) (lf 909811792090497050) (lf 2056429) (lf 2056429)) (lf 810733701947621404)) (node (node (lf 15503646887) (lf 136354877718600) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 1130511270018580522) (lf 7449747535) (lf 7449747535)) (node (lf 3244321) (lf 1071957877524906022) (lf 3244321) (lf 3244321)) (lf 864785691287486508))) (node (node (node (lf 7231862348606289805445) (lf 8855464075059188760628) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174817457) (lf 1080987064327864416) (lf 16174817457) (lf 16174817457)) (node (lf 6778806339) (lf 8781532959386884407304) (lf 6778806339) (lf 6778806339)) (lf 1008918476045942860)) (node (node (lf 117108257235091) (lf 981890277923356730) (lf 117108257235091) (lf 117108257235091)) (node (lf 32438948806682) (lf 137998105296908) (lf 32438948806682) (lf 32438948806682)) (node (lf 131957436235982) (lf 765693303332274196) (lf 131957436235982) (lf 131957436235982)) (lf 918817891968155672)) (node (node (lf 1297071879269613592) (lf 981890278997311552) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 5369307204) (lf 16845832224) (lf 5369307204) (lf 5369307204)) (node (lf 17248952545) (lf 101166210138144) (lf 17248952545) (lf 17248952545)) (lf 8412580074508629049372)) (node (node (lf 1515685) (lf 1117012568046256204) (lf 1515685) (lf 1515685)) (node (lf 53331750395977) (lf 1130534360165761072) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211569) (lf 8781505956480817807402) (lf 3211569) (lf 3211569)) (lf 8265096202707324796972))) (node (node (node (lf 1207006484530044932) (lf 1026920777309962294) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3557179428) (lf 131949851967594) (lf 3557179428) (lf 3557179428)) (node (lf 15369543845) (lf 666609716973174796) (lf 15369543845) (lf 15369543845)) (lf 7822122132363240767512)) (node (node (lf 7822230218758660702340) (lf 981896874993221690) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581121) (lf 138001058529300) (lf 1581121) (lf 1581121)) (node (lf 132507191877809) (lf 7453340371076686266388) (lf 132507191877809) (lf 132507191877809)) (lf 8412670144302153367576)) (node (node (lf 12013854883) (lf 136352327614528) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 1130500274499485732) (lf 120410416439491) (lf 120410416439491)) (node (lf 3227913) (lf 936856480001851424) (lf 3227913) (lf 3227913)) (lf 8412697168098940895260)) (node (node (lf 94569476931722) (lf 981901275455766612) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080987069898653840) (lf 1103492972534120516) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3285391) (lf 111063023206474) (lf 3285391) (lf 3285391)) (lf 136350985437228)))) (node (node (node (node (lf 1597573) (lf 1080962874132201524) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 136353669955668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232909905995) (lf 7674512142180183867400) (lf 52232909905995) (lf 52232909905995)) (lf 1080949681804935196)) (node (node (lf 1695883) (lf 1117004869988352054) (lf 1695883) (lf 1695883)) (node (lf 104465954169010) (lf 1130507969201946632) (lf 104465954169010) (lf 104465954169010)) (node (lf 2040037) (lf 828755799320117260) (lf 2040037) (lf 2040037)) (lf 8412526029114077249560)) (node (node (lf 1270064574820999186) (lf 136354743484474) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1663171) (lf 138001460477974) (lf 1663171) (lf 1663171)) (node (lf 2040053) (lf 12348801046) (lf 2040053) (lf 2040053)) (lf 1026904286380720152)) (node (node (lf 99517413499013) (lf 1026943867054456904) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 1103489671985922086) (lf 114912724033677) (lf 114912724033677)) (node (lf 3227927) (lf 7453367401470543560740) (lf 3227927) (lf 3227927)) (lf 819749694074175532))) (node (node (node (lf 2483200005) (lf 8486484157588052852788) (lf 2483200005) (lf 2483200005)) (node (lf 1369155863667154988) (lf 1080983765792981082) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1576329145188302926) (lf 7453277314084833198088) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 119856096297018)) (node (node (lf 10403094675) (lf 1117018064128081974) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 1130493675819008012) (lf 16711622837) (lf 16711622837)) (node (lf 15906480301) (lf 101165002047508) (lf 15906480301) (lf 15906480301)) (lf 1026904284635545624)) (node (node (lf 17594132365324) (lf 105561572573248) (lf 17594132365324) (lf 17594132365324)) (node (lf 117111747289221) (lf 1130514567479771162) (lf 117111747289221) (lf 117111747289221)) (node (lf 140754267570412) (lf 7453232287984164061210) (lf 140754267570412) (lf 140754267570412)) (lf 819740897981153308)) (node (node (lf 11208532105) (lf 8456585288) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 1130534359763107882) (lf 14027448523) (lf 14027448523)) (node (lf 3227941) (lf 7453367402570055188518) (lf 3227941) (lf 3227941)) (lf 1116998272247398444))) (node (node (node (lf 145140366778372) (lf 8855473082258443518004) (lf 145140366778372) (lf 145140366778372)) (node (lf 3959857203) (lf 1117019166726733924) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 666609712141336588) (lf 15369789635) (lf 15369789635)) (lf 1008926172627337306)) (node (node (lf 99516339658901) (lf 105560230330426) (lf 99516339658901) (lf 99516339658901)) (node (lf 69823350956087) (lf 137998641578004) (lf 69823350956087) (lf 69823350956087)) (node (lf 1080995317645164718) (lf 936830091722489876) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035911484024619032)) (node (node (lf 1335331) (lf 8412724209487914467392) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 138002265882656) (lf 58829174317131) (lf 58829174317131)) (node (lf 3162371) (lf 909823886718533664) (lf 3162371) (lf 3162371)) (lf 1116998271173656604)) (node (node (lf 1450121) (lf 8486529206778466173004) (lf 1450121) (lf 1450121)) (node (lf 12396644407632502292552) (lf 138002266783818) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 3211583) (lf 1071957878195994672) (lf 3211583) (lf 3211583)) (lf 954857687458938924))) (node (node (node (lf 95118293049477) (lf 136351656132662) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740181) (lf 1130480481410842632) (lf 101716973740181) (lf 101716973740181)) (node (lf 65428391780391) (lf 6125012663782550487052) (lf 65428391780391) (lf 65428391780391)) (lf 8486204919017992585240)) (node (node (lf 152833727062034) (lf 1026937269984591930) (lf 152833727062034) (lf 152833727062034)) (node (lf 4362469408) (lf 1130514567077117972) (lf 4362469408) (lf 4362469408)) (node (lf 17248952529) (lf 84664543035414) (lf 17248952529) (lf 17248952529)) (lf 1117009266021662744)) (node (node (lf 1351717) (lf 1026932871938015304) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1130507971080994852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3178765) (lf 114355518177312) (lf 3178765) (lf 3178765)) (lf 1117012564825030684)) (node (node (lf 26941055131661) (lf 8855446078252865290324) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704925252) (lf 1103512763743715396) (lf 5704925252) (lf 5704925252)) (node (lf 3219847) (lf 8781532989073698357310) (lf 3219847) (lf 3219847)) (lf 8043600170231632674868)))) (node (node (node (node (lf 1335443) (lf 918833287144243252) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 1008926171754922074) (lf 16040468655) (lf 16040468655)) (node (lf 51683154083914) (lf 7453178234893030866952) (lf 51683154083914) (lf 51683154083914)) (lf 981879286095626284)) (node (node (lf 927837191354318986) (lf 8855392018564662329398) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106115288719541) (lf 1130514566271811592) (lf 106115288719541) (lf 106115288719541)) (node (lf 61030076801067) (lf 7453277316283856453644) (lf 61030076801067) (lf 61030076801067)) (lf 1116991673835356184)) (node (node (lf 120407060603027) (lf 126452293746746) (lf 120407060603027) (lf 120407060603027)) (node (lf 42336097181763) (lf 138002668584982) (lf 42336097181763) (lf 42336097181763)) (node (lf 8523800679) (lf 909834881834975254) (lf 8523800679) (lf 8523800679)) (lf 1117024659184680984)) (node (node (lf 8412526040113556504708) (lf 123153758814280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936861435992506508) (lf 134701315244070) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162395) (lf 7453250308979743342630) (lf 3162395) (lf 3162395)) (lf 1116992774689177644))) (node (node (node (lf 11074084997) (lf 981883683269722164) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 1026943868799320160) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510329888) (lf 936849886690279432) (lf 6510329888) (lf 6510329888)) (lf 16644137018)) (node (node (lf 29139004465171) (lf 1080963973644107830) (lf 29139004465171) (lf 29139004465171)) (node (lf 9150449853405433594008) (lf 1130496974353940492) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69826572574827) (lf 6051225691885624573972) (lf 69826572574827) (lf 69826572574827)) (lf 864774696171208728)) (node (node (lf 86321998758028) (lf 1117004870659440704) (lf 86321998758028) (lf 86321998758028)) (node (lf 954875284410613892) (lf 134701180551200) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438225983) (lf 7231979445490303877146) (lf 69826438225983) (lf 69826438225983)) (lf 1116992773615435804)) (node (node (lf 1450151) (lf 8043735291414593568844) (lf 1450151) (lf 1450151)) (node (lf 16040714443) (lf 1130507971886301232) (lf 16040714443) (lf 16040714443)) (node (lf 3260711) (lf 855785095679164458) (lf 3260711) (lf 3260711)) (lf 1035922479140896812))) (node (node (node (lf 1155211) (lf 136351522308148) (lf 1155211) (lf 1155211)) (node (lf 3959840787) (lf 125352782151780) (lf 3959840787) (lf 3959840787)) (node (lf 1035953273856082082) (lf 6124985642184786214924) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 136354743804004)) (node (node (lf 117110136316053) (lf 123151745351738) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115691372719) (lf 1103472078591655956) (lf 106115691372719) (lf 106115691372719)) (node (lf 7584202832) (lf 7453250299084138692628) (lf 7584202832) (lf 7584202832)) (lf 83571340017688)) (node (node (lf 6644097059) (lf 8486529200181396406336) (lf 6644097059) (lf 6644097059)) (node (lf 58829979607107) (lf 16845094944) (lf 58829979607107) (lf 58829979607107)) (node (lf 3227907) (lf 114361557975072) (lf 3227907) (lf 3227907)) (lf 1117004868243521564)) (node (node (lf 58827831877675) (lf 1117024662674341964) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353741) (lf 16845832286) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195205) (lf 882809992917844030) (lf 3195205) (lf 3195205)) (lf 1117012565898772524))) (node (node (node (lf 6346382602072256233604) (lf 8043645207327418089526) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098979476296319124) (lf 137997836271624) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15504007335) (lf 7453178237092054122508) (lf 15504007335) (lf 15504007335)) (lf 702645113209454616)) (node (node (lf 18143619768341) (lf 1008926169741606970) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115624272048) (lf 137999044263958) (lf 106115624272048) (lf 106115624272048)) (node (lf 974947) (lf 111055640723478) (lf 974947) (lf 974947)) (lf 8486484142194890063896)) (node (node (lf 10773132750418740527108) (lf 136353132675144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 1130517866685792292) (lf 42336231399437) (lf 42336231399437)) (node (lf 3326221) (lf 7453250307880231714852) (lf 3326221) (lf 3326221)) (lf 8855446047466539712540)) (node (node (lf 26391299309580) (lf 8855464092651374805076) (lf 26391299309580) (lf 26391299309580)) (node (lf 14295802005) (lf 138002266046538) (lf 14295802005) (lf 14295802005)) (node (lf 83572212318232) (lf 8781587032269226901566) (lf 83572212318232) (lf 83572212318232)) (lf 981883680853540916))))) (node (node (node (node (node (lf 286739) (lf 864790091615698996) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 1117019165652992084) (lf 97318390243469) (lf 97318390243469)) (node (lf 2040033) (lf 134706147213406) (lf 2040033) (lf 2040033)) (lf 774704907143184412)) (node (node (lf 2211918) (lf 1026920777310076982) (lf 2211918) (lf 2211918)) (node (lf 30239992635415) (lf 1103473177297993736) (lf 30239992635415) (lf 30239992635415)) (node (lf 16175128805) (lf 909804095509102604) (lf 16175128805) (lf 16175128805)) (lf 8264916047727113371672)) (node (node (lf 12416393365) (lf 136354072313914) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 134701314785302) (lf 1597507) (lf 1597507)) (node (lf 64877763379250) (lf 909818389160312854) (lf 64877763379250) (lf 64877763379250)) (lf 8412724187497681911832)) (node (node (lf 125906229436579) (lf 1080980466318344264) (lf 125906229436579) (lf 125906229436579)) (node (lf 43985633050636) (lf 1130496976098770982) (lf 43985633050636) (lf 43985633050636)) (node (lf 3293455) (lf 909828290805055524) (lf 3293455) (lf 3293455)) (lf 1117024659453116444))) (node (node (node (lf 872488965) (lf 8412670159695316156468) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 1026940570264436826) (lf 16040452263) (lf 16040452263)) (node (lf 137453651968154) (lf 7453223270889304653832) (lf 137453651968154) (lf 137453651968154)) (lf 864791193341919286)) (node (node (lf 14026940553) (lf 8855419040162426601526) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719513) (lf 1103512759717183496) (lf 106115288719513) (lf 106115288719513)) (node (lf 60480320782378) (lf 1071957875780075532) (lf 60480320782378) (lf 60480320782378)) (lf 7822239225953552613400)) (node (node (lf 1286173) (lf 131949851967546) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 137999044313114) (lf 55531042054213) (lf 55531042054213)) (node (lf 2039993) (lf 765696601867157530) (lf 2039993) (lf 2039993)) (lf 8043591149838238384156)) (node (node (lf 161635054829607) (lf 125352782102600) (lf 161635054829607) (lf 161635054829607)) (node (lf 1695823) (lf 1130500274902138922) (lf 1695823) (lf 1695823)) (node (lf 3326235) (lf 909828290939273254) (lf 3326235) (lf 3326235)) (lf 94565114003500))) (node (node (node (lf 11074183301) (lf 1117015864970575924) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 1080987063388291168) (lf 132504104607917) (lf 132504104607917)) (node (lf 1859683) (lf 8781505937789120135176) (lf 1859683) (lf 1859683)) (lf 123154631229512)) (node (node (lf 83417800140907063963435012) (lf 136351656689718) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34088820293674) (lf 1130514566540247052) (lf 34088820293674) (lf 34088820293674)) (node (lf 69826438291535) (lf 7010456383720266088468) (lf 69826438291535) (lf 69826438291535)) (lf 8855301930079440338968)) (node (node (lf 53328528777241) (lf 954868682575216704) (lf 53328528777241) (lf 53328528777241)) (node (lf 1892547) (lf 134701985955872) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 8781559990880253329434) (lf 17249018097) (lf 17249018097)) (lf 136349911302172)) (node (node (lf 11879620745) (lf 1117009269511323724) (lf 11879620745) (lf 11879620745)) (node (lf 53331750412361) (lf 1130517867491098672) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260715) (lf 7231979454286396899370) (lf 3260715) (lf 3260715)) (lf 7822338316140471222316))) (node (node (node (lf 42334217805837) (lf 100060390441014) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 1117024664419172454) (lf 12282388627) (lf 12282388627)) (node (lf 6778552356) (lf 7231790286609372577804) (lf 6778552356) (lf 6778552356)) (lf 702645108646051864)) (node (node (lf 6641530511650192507012) (lf 16643588154) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105565935485086) (lf 1103478675661520916) (lf 105565935485086) (lf 105565935485086)) (node (lf 16175194321) (lf 101165002637332) (lf 16175194321) (lf 16175194321)) (lf 1117004867975086104)) (node (node (lf 12013838499) (lf 8855473088855513284672) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1103475378200330276) (lf 113813212455107) (lf 113813212455107)) (node (lf 3318163) (lf 936853181466918944) (lf 3318163) (lf 3318163)) (lf 1117009266290098204)) (node (node (lf 783720904639398026) (lf 981901274113589332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322190992) (lf 1130517868430622782) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277151) (lf 936856486981271620) (lf 3277151) (lf 3277151)) (lf 1035922479409578028)))) (node (node (node (node (lf 1138821) (lf 1026919677798449204) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 116556689129556) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101239449) (lf 828743704423596040) (lf 15101239449) (lf 15101239449)) (lf 981870490002604060)) (node (node (lf 1695889) (lf 136351656247350) (lf 1695889) (lf 1695889)) (node (lf 531458844581576726) (lf 1130500272620437512) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 2040039) (lf 7453223273088327909388) (lf 2040039) (lf 2040039)) (lf 810731500642664472)) (node (node (lf 50031738724379) (lf 136354475016250) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 138000520839190) (lf 1614019) (lf 1614019)) (node (lf 2056371) (lf 107764488110102) (lf 2056371) (lf 2056371)) (lf 8486529178191163850776)) (node (node (lf 12148056197) (lf 1080983764853276744) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 138001058676774) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227925) (lf 7453340379872779288612) (lf 3227925) (lf 3227925)) (lf 8264952087519248678956))) (node (node (node (lf 1409392645) (lf 1117009267900710964) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446957) (lf 136354072445018) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825364451407) (lf 828755799051681800) (lf 69825364451407) (lf 69825364451407)) (lf 136351656796214)) (node (node (lf 1812111379) (lf 1117015865104793654) (lf 1812111379) (lf 1812111379)) (node (lf 106115288703129) (lf 1130488178260787212) (lf 106115288703129) (lf 106115288703129)) (node (lf 16175177901) (lf 8781505939988143390732) (lf 16175177901) (lf 16175177901)) (lf 864774695634288664)) (node (node (lf 18143888187405) (lf 105560230395968) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 1130500273828397082) (lf 125907840311491) (lf 125907840311491)) (node (lf 2105589) (lf 936833390257373210) (lf 2105589) (lf 2105589)) (lf 8855247889082935050268)) (node (node (lf 1035927981531652258) (lf 126452293746760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 1130514568553513002) (lf 6375989323) (lf 6375989323)) (node (lf 3277089) (lf 7231979452087373643814) (lf 3277089) (lf 3277089)) (lf 8043645201829859950636))) (node (node (node (lf 1122313) (lf 1117018063993864244) (lf 1122313) (lf 1122313)) (node (lf 8855301943827497320592) (lf 136354475262048) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7181492323) (lf 7674755336560062316552) (lf 7181492323) (lf 7181492323)) (lf 136353133191244)) (node (node (lf 99516339626131) (lf 1008911876090232890) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 1103512759985618956) (lf 1564735) (lf 1564735)) (node (lf 131957436235950) (lf 101165002129428) (lf 131957436235950) (lf 131957436235950)) (lf 954846689523990552)) (node (node (lf 1297089471455658008) (lf 8855419045659984740416) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 5369307144) (lf 138001460477984) (lf 5369307144) (lf 5369307144)) (node (lf 17248952513) (lf 909818389160312864) (lf 17248952513) (lf 17248952513)) (lf 8486367050803601473564)) (node (node (lf 1351817) (lf 981896877409255500) (lf 1351817) (lf 1351817)) (node (lf 62127843418185) (lf 134702926594110) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244337) (lf 855785096081817648) (lf 3244337) (lf 3244337)) (lf 8412670155297269645356))) (node (node (node (lf 1207006484530167821) (lf 1035927976698921014) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3557179412) (lf 16644030570) (lf 3557179412) (lf 3557179412)) (node (lf 9003074083391570215076) (lf 8781316788803793485836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 8043483061248158040088)) (node (node (lf 7822230220957683957892) (lf 1080976068271767610) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356162593) (lf 1103486372243030036) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175177937) (lf 7674701299961603538964) (lf 16175177937) (lf 16175177937)) (lf 8486457120597125791768)) (node (node (lf 15235080355) (lf 105561572851776) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 134702523777060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3260681) (lf 936859778536783904) (lf 3260681) (lf 3260681)) (lf 8486484144393913319452)) (node (node (lf 95668988559498) (lf 8412724220483030745172) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107603027) (lf 1130514570298343492) (lf 6107603027) (lf 6107603027)) (node (lf 3309935) (lf 1071971072872398928) (lf 3309935) (lf 3309935)) (lf 94566456573996)))) (node (node (node (node (lf 1204363) (lf 136351522029620) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 8412724223781565628506) (lf 11879702699) (lf 11879702699)) (node (lf 52232909905947) (lf 101164196741128) (lf 52232909905947) (lf 52232909905947)) (lf 136349911965724)) (node (node (lf 1433759) (lf 8043735279319965663286) (lf 1433759) (lf 1433759)) (node (lf 101167352135846) (lf 1103489669972656136) (lf 101167352135846) (lf 101167352135846)) (node (lf 2040049) (lf 7453250294686092181516) (lf 2040049) (lf 2040049)) (lf 8486313005409049673752)) (node (node (lf 1270064576834273307) (lf 125352782102586) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1859779) (lf 134703328296982) (lf 1859779) (lf 1859779)) (node (lf 2007269) (lf 130854232637462) (lf 2007269) (lf 2007269)) (lf 1117019161626460184)) (node (node (lf 125906229502117) (lf 123152416637000) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323533) (lf 1130514568285077542) (lf 130306155323533) (lf 130306155323533)) (node (lf 3277079) (lf 7674755351953225105444) (lf 3277079) (lf 3277079)) (lf 7084369473998944649260))) (node (node (node (lf 4630814725) (lf 981883681927544884) (lf 4630814725) (lf 4630814725)) (node (lf 167133284139057) (lf 136354072608858) (lf 167133284139057) (lf 167133284139057)) (node (lf 1843297) (lf 855785093397463048) (lf 1843297) (lf 1843297)) (lf 123154631229498)) (node (node (lf 12013707411) (lf 1026920779055136822) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 1103473177566429196) (lf 12953526425) (lf 12953526425)) (node (lf 1080994217999302828) (lf 909808493555531796) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 83569997725720)) (node (node (lf 86322065875085) (lf 7822338327135587500096) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1130517866014703642) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826975227999) (lf 7453250302382673575962) (lf 69826975227999) (lf 69826975227999)) (lf 7084369465202851627036)) (node (node (lf 1368229) (lf 136355548889160) (lf 1368229) (lf 1368229)) (node (lf 1712335) (lf 134702523875376) (lf 1712335) (lf 1712335)) (node (lf 3162407) (lf 7674755353052736733222) (lf 3162407) (lf 3162407)) (lf 864785694911365164))) (node (node (node (lf 145140366901257) (lf 1117019163505508404) (lf 145140366901257) (lf 145140366901257)) (node (lf 3557187619) (lf 1035953267077333092) (lf 3557187619) (lf 3557187619)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (lf 119856096428122)) (node (node (lf 117108525703317) (lf 136352327270458) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823216705591) (lf 1130488178797658132) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407076245678) (lf 7453223277486374420500) (lf 131407076245678) (lf 131407076245678)) (lf 83569997840408)) (node (node (lf 2617548835) (lf 8486511185782886891584) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 134704133701664) (lf 50032947060803) (lf 50032947060803)) (node (lf 3187075) (lf 104465953177632) (lf 3187075) (lf 3187075)) (lf 864776898818342940)) (node (node (lf 1515657) (lf 1117018065604477004) (lf 1515657) (lf 1515657)) (node (lf 12396716473473078771788) (lf 134704134553680) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 3244351) (lf 7231979457584931782704) (lf 3244351) (lf 3244351)) (lf 8265123224305089069100))) (node (node (node (lf 112710479093893) (lf 100064014319670) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 1103463281693196296) (lf 99517816152213) (lf 99517816152213)) (node (lf 64878568857698) (lf 6272586616372495335436) (lf 64878568857698) (lf 64878568857698)) (lf 702645111867277336)) (node (node (lf 152835740336151) (lf 1080980466318344250) (lf 152835740336151) (lf 152835740336151)) (node (lf 106115691389105) (lf 1130517865612050452) (lf 106115691389105) (lf 106115691389105)) (node (lf 16174948529) (lf 765696601867108374) (lf 16174948529) (lf 16174948529)) (lf 954846692342661144)) (node (node (lf 55528894275619) (lf 1035940071326974024) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1103489671851704356) (lf 1679437) (lf 1679437)) (node (lf 3195149) (lf 828753601907441700) (lf 3195149) (lf 3195149)) (lf 981870489130188828)) (node (node (lf 24741897609229) (lf 1117015867118059604) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704925204) (lf 1130534361507938372) (lf 5704925204) (lf 5704925204)) (node (lf 702645114081869848) (lf 7674755366246876266558) (lf 702645114081869848) (lf 702645114081869848)) (lf 819754095341912116)))) (node (node (node (node (lf 1597587) (lf 8855355988668131672116) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 8486529214475047567450) (lf 11745452199) (lf 11745452199)) (node (lf 51683154083866) (lf 101164196823048) (lf 51683154083866) (lf 51683154083866)) (lf 1008900883859898412)) (node (node (lf 9731940489) (lf 1117009268034928694) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 1103496267042521096) (lf 12416639157) (lf 12416639157)) (node (lf 61030076604459) (lf 855785093665898508) (lf 61030076604459) (lf 61030076604459)) (lf 810731504266543128)) (node (node (lf 711654513434574986) (lf 131948912394298) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505150531) (lf 16442441750) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523800631) (lf 936856480001851414) (lf 8523800631) (lf 8523800631)) (lf 136349643423768)) (node (node (lf 1368103) (lf 1035953265466703944) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 137999850127398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3195163) (lf 828759099599880230) (lf 3195163) (lf 3195163)) (lf 819749698637578284))) (node (node (node (lf 13221568645) (lf 8412724202890844700724) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 1035951066711900256) (lf 12953460911) (lf 12953460911)) (node (lf 53332622835744) (lf 101164197330952) (lf 53332622835744) (lf 53332622835744)) (lf 9329164346)) (node (node (lf 29139004497941) (lf 136351656525878) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115755) (lf 1103478675124649996) (lf 34638576115755) (lf 34638576115755)) (node (lf 69826572574823) (lf 6125012668180596998164) (lf 69826572574823) (lf 69826572574823)) (lf 7822284261949826400280)) (node (node (lf 10537304204) (lf 8265096213702441074752) (lf 10537304204) (lf 10537304204)) (node (lf 1026932878448541828) (lf 137999715434528) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826908110942) (lf 7453340374375221149722) (lf 69826908110942) (lf 69826908110942)) (lf 819740902544556060)) (node (node (lf 12416508041) (lf 8265096220299510841420) (lf 12416508041) (lf 12416508041)) (node (lf 1958095) (lf 1103489672657010736) (lf 1958095) (lf 1958095)) (node (lf 3309863) (lf 882806693443436586) (lf 3309863) (lf 3309863)) (lf 94565114118188))) (node (node (node (lf 1269899) (lf 98964503085108) (lf 1269899) (lf 1269899)) (node (lf 12282405043) (lf 1117024664284954724) (lf 12282405043) (lf 12282405043)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (lf 16644137066)) (node (node (lf 99516339626117) (lf 125351037042746) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691372703) (lf 1130493676355878932) (lf 106115691372703) (lf 106115691372703)) (node (lf 7584202800) (lf 7453277320681902964756) (lf 7584202800) (lf 7584202800)) (lf 7822338305145354944536)) (node (node (lf 3422904355) (lf 1026926275271098432) (lf 3422904355) (lf 3422904355)) (node (lf 12175256455500821782594) (lf 134706147213344) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 3252619) (lf 12348801056) (lf 3252619) (lf 3252619)) (lf 8043735265026314502172)) (node (node (lf 1342104577746755618) (lf 1080976069211586636) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 123709085556881) (lf 134706147819630) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195211) (lf 909831590682116158) (lf 3195211) (lf 3195211)) (lf 8412724198492798189612))) (node (node (node (lf 7526974222789667537028) (lf 8412580088802280210486) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1098977826827436180) (lf 1130488177992351752) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1958119) (lf 7674539165976971395084) (lf 1958119) (lf 1958119)) (lf 6715389545532692463640)) (node (node (lf 13745439023113) (lf 1026940568519524410) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231119024) (lf 16441933846) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 974899) (lf 114354578259990) (lf 974899) (lf 974899)) (lf 981868288764755992)) (node (node (lf 10773348923200854310916) (lf 112158642372680) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 134701181026340) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162383) (lf 828759099465662500) (lf 3162383) (lf 3162383)) (lf 1117015863359963164)) (node (node (lf 24741830492172) (lf 1117018066141347924) (lf 24741830492172) (lf 24741830492172)) (node (lf 134154714382484) (lf 1103512764146368586) (lf 134154714382484) (lf 134154714382484)) (node (lf 981868290979348504) (lf 1071961172301561918) (lf 981868290979348504) (lf 981868290979348504)) (lf 136351521914932))))))
set_option maxRecDepth 524288 in
private def p27045 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c2dc8e6d05060b8c17682309e030a0c7364eff81463bf6021807c9df7056c76f8ef983c216e477bc5f50b853bd6095808700d63bce2bf85f30ae93bc60fc82329ddf017401c807c9ddb055c775ce7103493ba601c803b027939ee1da8e7a9dcf39c476f4ee59ce2069a734ce6904653b8e2ab857f010d3b860aa81ee9dbf056c0d24e7b80ba14a473d4edd8a56143c14b8edb860a0b8a75cceb905c93a0617582831d013aee00e81ee9d733a945dc81cd03ae3b72752c529076238a45e14e5d85ca3ae472e82250a563a9418282e305ce0a0c0a08b1303863aea752c1b3052206fc17182ed1d4a3b7476d8ab1155a2ad47608a749dbb2d245b68a8f1d822c3a76dc1f51cd53a9629483b11c523a9275cce5d1d4639bc75c4ed98b2a03ca76bc051000203ca2e9c5d3010d3b5624f8bd49da701a41188ed18aee3b3e2fa85cc9d9b018c1da809c9d973b1c0434ead9d5a021a764c5f10b293b1e2ca85f10b053aee5498b4d16623aec08080b11d5b161471080f29cbb06dc72e45d38b0e08d42b3c5670ba53976112852b1cba3ab2762cb7103e62ea2761c5f30b21397617281411cba2c145948b3f17020ecc74a810116e206fc5424e5d85ca39745a48b0f17920ecc7608a8f037e2ee2760c02b1d7f040475ec0511ccb021c73285689cbb0b94112805d1d6e3ae40ac809903e6070472e85cb0aae15fc75dcbdd0766021a72ec05d0a5208cc26d8bd91cba39ec5ea4eb983822ea275ac5ed0b4539761d8849f03c239742e14ea597862de45fe81f30ac70ecc73542e58a5a158c752805d05ca39841128eb5041e3ade0b581ee9d6b39845f08eb385ee3a0e14882e29c4b38941184e61974639845e685631d4a080c5da8c091caa021c2c1855f0b7639b41418e8305c539861728b851746055c2b181f11cc23ac60438e6b0b060bb4757c55f05c616ec14181a285cb3a942b181f1040a081c5da8bcd1812395404385830abe16ec1728ba31cd639b4176828305c50b967528563040e2f346048e55010e15fc2ab85cb03e208c417682e505c53ab617582e705220c12755c5f30b6d3aa62958ea785d60b9c15283049d4b3a940488ea69d4b158c7518b610a5a3a941098ea7028230245928b3b1d5604047544eab9caa3a52753c5631d46086c7534ea9838e2aa2753ce8305cd3a9656885631d462d8410d81f10a5208040f78b85003a00840188e8d167604ac03485750aae167475282e701320dd46048b25180202c420c81149d4b158c7418ea38a5a3a7e108821500c2088474f4ea1842a3a7e0b281ee8ac7158c5f04e9d8b52053a748c0b11d213a6e173809d05da0e9c0a68e99810e39942d44e978a523a2e02f81209d0f0bac10d83048ac739bc5da8b610ac62f3417b82e305060a445928ba302b607140e881a3170a2aa42db802b0202393e2ab856900a1158e7378bb51c9e07cc5c281f515a2010c02e8e8b0a522d840e58aa90ac6049c03e808b1ca20484141829116762c945d180b102b63a1a2b1c563028230245928b3b1caa040474ac0b11d27021c748c5831d1f157c2ca80f48ac70bac173829105da2c945d1810102b6158a746c1411c913a2e7278e6f176a0234049822504362e8c5e6815b03e607d45c28ad1008601f40938e8b05c60bb45b08e8d03962aa2746c56302022c922b1c14d0b5216b42d785570abe158c2bf85b70ada174404381a500ae014411b8471079200b46028e1317ed3a2e7378bb51c9e086c5e681f3170a08945d1815b05062c940e58aa916c2068c2db85570ad23a1c0808e8980020142743c10101e639f60d18e738b2e17b42de4e6381e601442c885f30ad139662fa858c9c9f39cc72c8e631cde393c5da4e598a521874045814118122c9459d80b11cb2394a731c2ed1cc639f2742c37706bd393e7278b249d070bdc5f04e6f80c239ba740ce71034539fe2c180869cf70e341b94e739ce62c9473f82e704422ed4727ce7b015602c47274e7f85da398c7398e7d85d60a945f04e638436398c5e64e7b85c60b9c141822501f22e8c73cc59902b6068c73bc5670b7d39d622584a29ce714a40a08c09167610647294e718b7e021c2b385869cdf08840f54e6d82b6068a735c2311cd3021c733c5cb1ccb17cc2bf4e638462172c2ab857f010e398672a8c089cb32cec5b08e591caa106472fc1150b3e39762ad8e5b8b02021a72cc127025204ac57d8ad11caf010403e4e558a520ebc729ce2918013946045808d05d5393e7248b3a9c9b14742a04e4b8322389a724c5291c8f017c09242e585222f82171c2e5012e0b8a722c22909ae05be04c82e682db05b40b785129c8701cc1d24e41821e04c271fc51b04be09f271ec169004538ee28f85429c73052c1794e37817609ba71ac14905e538ce00e801f08b9079e11081e69c63087c0f443ed89620ccc1cd43e587ca023c1f64e2f8a3e0b541464e2d84ee02dc0734e2b862a0dba714c06307760c541ba4e278a360ab413d4e258b6e388e2f985ca9c4317b42cb4e1f8692387623d85129c370254011416982ce05a42894e19895a12d43f1436f80c60eec1b74e17953a10645524e158aa214d2709c3b71c230c3c1a44e0f876e0faa706c0a700b5061e0cd81870045382e25a853488430d642104e09845e138a703c25b05a20b1a702c16b043e06ba701c22f03f538061e783d313a5) (q (ReplayFast.packedGroup 6 0x131c730c20f03662cc235bc63911a9131e35b87a6833f162c48c852b033e0c0c26346218a5a018402e82110c41131e2638b2692df39b40d18ee11659131e48c8b2b0b162cbc599850905de23544b782311cd60b5c2e783a70be216ec0d38f29098e2cea48cc58b1d4e3b6c59748838b76068a3f3c1b3041d162e284850f0b163d0c44189191ea605042ad82e7052e090412681ad0fd6133c7a087e6923314242c5891905c60bdc59849198a12220c2c58f43123209041268e6f0fd62cb40de8b2b1df611c425f84cf1cc12466284858b0a1e2464786c1d3052d246659c8afd164e06c40dd8f33165229fc17288c187663b02441c58b0a1e1fbc12082e303a606f414b479b83a60a4a35bc7ef05ae1e6a31cc63905a20b5c4b7463991820b4c441458b83a6162c28782950c7209043f786b70f3518e628782950b1618e4441896f0d6f0b5c5e846398a1e0a542c58bd105a60b44460458b8a1e248c3d38241047223542c581d3052a3d922c5c2e702821ada284c50f0a12248c2c586391e863c347a981410ab60b9c14b824d035a247c48c84cf1e813c3631c858b0a121ade5988b271e1a07447ae86b68c73162c28486388fef0b5443846399246143c0e9829510e21fdc7af88d48b171424491850f1e8e18e47b38f5b177a3dac2c588d49ed714ac1814f5b9ece3d6c46a82b912413d6e7b389230a1e3d6c2c5c2d50b1621c27adc1f11e9e2c545d58f5b03e607d45c98b75158a056c0e58f4903ca2a5457885c51e9603fc7b4c5f10ada01427b3c9230a1e14ac17f829511aa3d964388f5f85aa2f4231ccb31165e14247a38b3312463d7c31c8b2903e62cb41118b3b0a7a2ce27aac52b0a5a0f7427d46398a123d1c5978f5f0c7207c40d98f551656026c5998b2f12462cb4115815b1ec707942e285c30be217d42dd85cd1cda3b7c16a84711ec308dc26c84cc9ebf142431c81f103d62cb40f981cd16513d1e0f88e6f1d4e2cb45988f0d1e8e1adc5938f5d95fa040453f4ea79e860504753855b17713d6e0d981b916ea07cc5de4f599e162f927abcbe507622faa7a7c05f1e9d3d560b281ec9ea73d0c7a8c14105d53d3e0f681eb003a025c724458d82aa07b2284c58d0a113d362c380868b1b0b3c2c682d705a225bc3fb852b03a60c0a3fbc52b06011636167858d05a6143c29587f7052a0c044414eb9885610f23fbc7f711060ae445f47f78a1e162a2c6c50f11820a542c5c1c105351426284850f05920b2c12e825b04aa162c460885f053e09f413d858d1e5e0a522c6c50f16661fdc14b8f33036239722c5c58d0b163ae453f8b311e8f07440e58b2f03e62ca22c5c1f116662a5458a8f47158a3d245788b4f01fa2c547a48af101e616442cb85f30bda162c2de8f4d1cda00d45c981b516e93d1e0fb81f516ea071c5de458d9e8e2ccc5a78b1502023d2c0f880510ad215ac2f985f50b6e16347368b931e9a2b140fb81f516ea06c45de4f4d80be14a47a48af1018e049c09081230116004403e4f4980be14a47a44f4b80be14a40138029158a2bc47a4c0b5026e048a7a3ceb915fa2ce4593810101e6165c2f68585010e3d161d78f0b16691fde59882a5055a1fda75ccf4302823a9c75c82e69e8708a410d85569d73050479785090a1e3ae4126823f05ee0bac13e8297035a216c26788531e8312fc1724eb9828214ac75c82290ab60c12753c1410a5608b42ab82291d4d3cfe12d82d705913cf608080ff15b53cee1148f398772139c2694f35965a127c59a4e179c2e29fa796c0b11e253b6e796822d0a563b6c7968f350a1e0a5a79bcb870346055c0e78b689e6b08b42ab852b060a3cce17181ad1c893c1e1d78f069e63027c7774f2f816a3a3272bc08b0122395a56fcadf01fa2c12796cf270452156c795c0991e53135c24684d29e4f08b42ab4f2584aa09b278cc5f30b812ad678c8ab515793c8e013810100a13c862948e29175d3c7e2f885ba9e3b2c2c5728a8b1e3703fc0794f1983f207d45b44f178b5a3b762f8856c9d4714a47148a9c8abf127c5cb45578aae39747518f0b172d155e72e8edd039a155a2adc2e7054a0baa2abc55b1d460b9475c852903ae38a458c8b79153a055c0158f190abe08cc25d85568abf173c2af856d1e2d3c660f881f31cde2eba2abc1a50b6e155c2b48f1780a204045aa4eb186220e922adc55b1d463ae472e82e51e163ac278ac09905d53ac65d78b9700c208840f581ef03e2055475883b317f9156e72e855b1db93c2e2948e288ab73a8c72e85290ab63c1e7148b968ab73ae40e68ea30a52156c0f98f039c522de2751c2e51d46127c7838f0307623c2c75c455b82b6156a786c2b705560b8a785c0870afe160c2ab855f0b9616ec76f8e6d05060b8c17682b9046e12fc5374ea39e163c1c17283b11d4639bc5a28f0d03ae2a2a786cec11e193c4e04385831e23157c2ca80f89e1b07345b44ea39e0e14b475181cd041d3a8e751805d03e23c0c17283b11d72088478681ee9e173c1c78182e507623ae47858b0b1e1f018411081eb03de07c4786c1551d613c2e29681db093e056c0e68b05041e07cc77d81e10fde12fc784c5c31d9f3b3c1194f079cba3b7255ac1f315693c0e72e8f03171d3c1601480509e0739745a182e51cba2c241d881d7039a2a247608b648aef17d42bb455b83c217042e185570ab6) (ReplayFast.packedGroup 6 0x56c0f78b0a8287050c56b8f7d164e050c5a74f838132025c7af4ea7893e2eaa593c1431f1a2b5c0b18b271d4e026404b8091169a0bdc5a48f9316c2135c269847109b208dc2e785f10b76069476f8f829f2712e42ab4f8d8286058c59381431f1a0bb45a78ea795ae050c17182831d4d3e462df85e90b3203e27c6cad702863df60b18b2705123a9e05880f90b2e17b42de8f84910717c44414ad782862d0a56ac5291efa0b4416a890890fb14a443e895305ae23320a1cea702862b5c7488ad5050606ac5c74ead8b0a021a748c1430132025c794855697830c3c1fe833c95af040456b85ad0be215b42ca80510202000407a4ad79d2204040a9814d024e2b5c2c885970be617b42b485cb0b0a16f402880250006009c0168ead179210e45e04ead8132022c04b8091046208dc04381a503e21364260807d09a62b425e0c08b01222b045e08ead178d2b5e080814d024e3e34295850905060b8c748830502c63e1c59480f5015602b456b804704f2041c0734f8d9d2204040b18097012239542b4856d0be617c42c885cf1f0e2cbc11881f103e607ac5964f87816203d2748c509050606ac7488bdc9e073afc72a4e9182c62cc40808e91010e0ebc7858bd49d1f3a3c2e24ed9805608c40288edd0b9d3a9e1768ea715a93afe2b485f30b2203d20a1c16302853ab61ca807e9d4f058c14182e302852b5608081630a122cac77e85970bda161456a80869cab00ac0284ad59d4e2e7a3f3cbb504022e12284c1011cc5058e28481631d7e2e7a0b1cad51caa3d1c0b18f870fce2d1408080870b063ab42f880011db13ab67c38f47168a040472747e79f0e02442948ead0fce04045a68f8d15b6009c05a8087024615fc09385f30aea01a40fa8f029d5b058c7c38ebd00023ab27c6cab11e922b6a56ac1631f0e05045f48b5d1f1a021c2bf85830be617c42d4859515aa0bbc5ee81b917913e362948f8c82c73e1c284852902c62e7c5ae8bdd03662e047608f8d9f1a3e3e7148bfc9f1b026404b83b1090230227c5c49f17f9058e0b18ebe9f130bbc7354ebf8a123c1c7538f871d7e2d0a783c02700522ae47a48ae29d4f14a4783416382c639561d98ea71ca93c0e0dc8b48890b0bbc11b416382c612140db85291e0512167c38ec103822d320b1cf471f0e042c0908163093e2d145d481b31d822da20b1c2831f12058c2428b8503662f820b1c099012e06bc26b816317093e267c38099012e12047608b609f0f1424085812116123d1c5858f0b1632127c7538b249dc310e41ec4ea78132025c240c48109ad14262848ea716423ddc04385830be216ec04b80911cda068c7708b0a9d4f1424731810116ba3e142df85e91d4d3e1604b80911cda068c7c1cee11689398e76b85e90b7e068c00380031cc53b5e2b885991dad3e061d98e5481ef15a42f9859101ed3df629488ab05a621aa7a5c10101ed2b560488529020203cc0a680ab1ef914267a5810b024205042958ad506063dd45808141162a0bbc5908f77012e021c735857f03e217cc7a785cb161608dc0ee84d90a12236256acb211eee042c0908099012e024429480870afe17cc2ba8f81155a009c7c187e715aa02d4091812700d601a41bb81f106e63d3c58c8b0b06f6127c58e822b16493e0e7c08aad004e2c847bb8ebc9c9f393c2bf4f8196423ddc58080870afe17cc2b48f4915aa3dfe014810300a13dde29483af1c522c627a5c14105123d2c5a7810100a215a42f9857f1eed3df609381229ef702b407a4f79875e021a7bbc14117d2021c7acc3af1eb13dd65de8289161d3dce10d8f508b433b242d04f718bd217227b6cf6d167508060b282009edf026c1f54f6d85862ed27b5c16504213d9e10b8b868407017410181ea9ecb08747afc4e909a53d7677980869eb72e9c1618bbc9e8f018410f420180c208040f647e781fe1f9a7a0cf1702993cf603480531e673b742bc4efd816203ca77cc14104360b9a767ce49016a04fa75bc2d305e13a9e2c38087075e3c2c5aa4e61829a03cc76485ac9c4717b42e349199c9202d479e8ad50fcf040c580457d8bca176c2be46b78b9217a42bd462180ba02841038efc843f05ac10f81ee8b1717a42b245098132134c590853d164908ae27684d283570bdc171419f84aa09ba090c5290a12162c48c8621033e06ac58a8b4f0242025c04c8be904562eac0f7802102ca0dd45ba8be5075e1ada115c22b17d6135c2388efb090a2e4a115c3b31c4504860d58b4f0c4214a40928121003a007c05a813f0fce2eac11587f717d6388c1d383b106ea2f92711c0870b022f442fa85c3038207840ad8b928fef0efc794422b977a2eac04d822b044e2e4c77d815b08e2078426685c309b23b3a115c22b0fdf07045e847e7962a14a47a781ef040a01ec04d822316ea0dcc5f58be507621ade7608bd10c73075c54a41ab8a5618e435b86210a1e14b414d829503563adc0d982a5041e1e9a31cc6210a1e14b417687a70c720a6c14a81ab1d6e1f9a0cfc9191666067c3f7863985da18e43fb89228b83170471182308fdf14ac2c589191666067c35bc3030d6d067e0cf89190a1e06ac14d47b184aa0b323d3c7a70fde0b4c3d844c782b63be4736419f9232162c28484c7033e2caa263cb330c4214ac75b84c71cc21e9c3f782d30f620a9417f4e618a5a3982263cb330a5a))) (q (q (ReplayFast.packedGroup 6 0x11ca754c3c10a561114086852918122d8416d84391f3113a623884e9099d2fbe0588e9097d7105c56bc22902863aa2493c2291e51248e29487f780c60dd23f3c289093e21c22ecc2190139175e56481111761126e031852906ea0c441b9852d043212742eb809c88e7001402a436182ba2c9216dc5830be216ec5da8061043e2e8c3f3815703460a24592428b844e1202101c2891cc5057e1118f2882bb02c41448f12821b14a4714810c8223085c101410d82222ff40868be90fee04442ab814304363eec173410d8fee044460483b1010e16042fa85c3021a3d1c0af8bb2821b1fdc0888c090762021c2c085f50b862e7c0868bb3093e0b0c0ad81e4821b04445cf87f718120ec404385850bda176420d810d17920d5c26c84db180611cc046809b07d20ddc0ae836105b6248c145828508eb126c28343618762021c2c085f50bbe12f425f836100163baa0aec2c11efa0572239c143076e3e7a1abc061010e160c2f885bb1cd207c40f681551dd6068c23a847315ad043603085810bea15642bf85f30aea044410b820303d607bc56681f102aa009c0d0806906ae0434006491185060baa24ec0630939220e18885d781420e9224ec3b501520272088c5291c52044220bc2e517d50686013806c822310644888fb7083204445d789110fee30047c082c30a7a105c10c8bc3010e16142f685d90341105e3fb8419180214f40888baf05862e5c0ad841705123eaa20bc2db1106175a088c9110fee10646008f810442085c5f28bc30a7a021c2c285ed0bb204440d0c92705b104463fb8f811222106404385810bea1564049821f172e08845f2809b093a105c08882c102ba11c47098bef005a0d24183800d03423c4c7d5415d810e160c2f885bb1dd6069c0ae828b0a0d244624e87f7083230047c0814312223ddc7d38be505d60a0c04385830be216547de4fa7975e0b0c29e863f013a02a47da4f77876e1272493c2ef16a924463fb84191f023ddc7d3449d8fee106420b8f811222021c2c285ed0bb2249c5d7849d1f6f3d0c5f2449d88322fe4600852b0a5a0b0c29e849d04323eda24ec419093a3002493cf8117f2021c2c385e90bde024c600852b0a5a088410f821717ca2e5c27d8bc30a7a136c49384cb05823df623a84730a0d244620c87f71f02050c7be8fa7175e021c2c185f10b2a24445f282eb05063ef67d58f9d16a9244660082c30a7a24427dbc4fb1786136c493491197f214ac2228b5508722442780cf0105d53e9e030821f03de2e5c01081551f1b3e347754f7d88321fdc7c081431eee2ebc04385830b0a17c42f685bb0bb23df47d382eb050639b45cb829117a93df620c8c0117f214ac29682c30a7a12747be81bd09f53df649384db037a2f0a7bbc0950fee10647c08143043e07bc5cb8155010e160c2f885bb03460a0c1758fab05122f923fbc5291c521fda7b1cedd0b891fde7db8f7d17fa1fdc1dc8f77043a089c114822317922e7c5f48bb302b63ef41ad8f6312453ef61dc8fb99f723baa7bbcf390fef3edc5fe841b1efa300c1d487f7044e08a41118b9f17d22ecc0ad80870b02160c2fa85f10b8616ec0f28e6d09423dda7ddc2f717b93ede3fb82291f6e3e9a7dcc47109ce13327dbcfb70fee10647be85291c52088c113821d01362ebc5e18b9709ce056c2668471034a3bac2dd842f0be2249c2e285d703be08bc16c4fb78fee08a47d387f7044e105c20c8f7d0a523edc7148bf9172e0eac0ad80871dd616042c185f50be2170c2dd81e50346113c7bb4fb78fee088c20c8f209f6b2f0c5d782cf0a5614b40518b5506063e9656382111f3707d47cd4f9f8a5a01840f581ef013a05947da4f7d821e04447be8f9f04523e945f44f9f9642050c7d28be905d60b9c14182ed1f3e2d727d9c4d9046d3df67be8fb304523e9a7d9cfb3077a3ca27d9cf7d0832044408781431f562f9411482eb05ce0a0c1768f9f16a93e960a1852d05862ecc030821f044607ac7d981ef173e2ff40aa81651f4a3edc6014fa587523bac23883bf09ad3df620c81430a5a0b0c7d28061043e088c0f581ef02aa05947d98f7d1f6f0edc269809d09da3ed605182149f67018411181ef004214a41de83749efb2fe45cb83bf07563df27d8cbb3157a2ec420c8e7b175d14de29b85069f5f2c945f580b1058604627d6cb1516323cb41b24f8b8a7a3e2a2c4c589010d057e161849f0836248c0af81e49f572c8420c8b189f5317142f885951d21394e2948e529f4f14a45f48e2908322f927d2cf2108322eca21ac53d08693e8e043857f0be615a402a4e91820203d20a1c143037a3a420afc53902bd3e860908f3516750d9624f83648eef14a429e84190eed3cb61618009001604641ae81e482c33cb4585415f82c2057c2834f9f820239827cec1011df93e6e17782c30f41399e73382369f330b0c47e4f979c522f927cac2ef12a53e4e24f890314620d94593c2c50a6e2c9a24ec5290a7a0b0c48482db1246106420b849d172e3dde1458ad7850a141a0b1c49f1205050e0a1809701222c245908ad71eee058c58581ef00423bac04c8f8d88e20d220b1c14316423ddc5848ad70132025c0b18b251efb135c5a7c4711dd5058e0a18b211eee058c57e85291e162c6420c849f1462240c29b82c5010e16042fa85df06ca2c9e185830d0a0d2b5e04b809102aa) (ReplayFast.packedGroup 6 0x184111847383de07ac0aa81f1145110d616d84350aae10d421982db1e762f1a21ac2db164e021c2c285ed0bce2ef45e6810d086a2f22219cb2105b614dc2ab83c105b614ac296853709f60434219849b1e8e2b1c2c3847302c5161e29b849b1e8e04341e082db0a5614b427d8433158e021c2c085f50bbe170c2cf857f0be615a408585290b0d126e29b843307820b6c295852d09f6043451a841717262b1c26d849b00c211c47348eeb03e2163251ac537010e15fc2f985cb08660f0416d852b0a5a13ec08685291626136c51a890516eb0b4c11b4b138a6e0d845d14ac78a52105c5d584db1c522b1a514c0870b0617c42dd810d1cd6068c1418ad48b0f394c5da8f6d1e5a28a448283cf06bd11ce29484db0a7a28d2219c3c105b614ac296853709f604342948bbd179a38a45e18bc90a7a2c4c04385870bd217bc2c285ed0bce16042fa85df0afe17cc2b4810d0a7a10cc26583d307a211ca589ca31097628d229bc537077e249a29bc537077e0a2a29bcb27077e04342948537172638a40af8be51756021c0ad8581169e17d426b84cd0b3e177c049808d09b239a40f881f503e62b145ba8043010201f41bb812706c6077408b45378972043429485370586240c484847f1202113c5894537964e0efc0af853708fe0d2c1a4830f17592c9e25c82db021a14a471483bf02be2f0c1458ba71eb62e2c0ad890312122d3c25089011627147423b449b89b6126a29bc0870b0617c42dd85810bea167c2bf85f30b9615a40868b87175614dc02a84710002000c2668119034613641688236958f2f9424f8a2c945304347b3465b897a241224dc529146a28b42618a2885b704340a1852905b63d1c10c8ac7074e2c4c2408b27082e0ec424d80a9013a196c2628656964f3e04754449b89362fe2589c3a7075a0ea41458e52958f2c4c16d82191e8e043408581430a522c9c17382eb05da0a0c759848105ca398404385830be216545fb80a9093a027402e86570276127c3078b5502562b1a730c14317622d1458580a9020202c404e8e6100ba04ac55e4eb3810e160c2f88595076e2fde5ac8f9d16392c9e58982db04323d1c086814317ee12047af8eb3164e3dda7afcbe7082e02a424e8f5f01392c9e2948b269eef14a45da8bab176214f4054865b01392fde1df8bf71eee16c40b18f8b8a520b0c29e89089eef0efc1db8c0497ef0edc5d84b278586242431a853d013a02a46024b13964e0b6c0a1821916252c9e5fb82db164e0a2c7598be89ebf3a9c5f24eb39e8e3aa608681638a522ecc6048e290586058c5fe4b2785b6021c2c085f50bbe3d1c08685291d663aa45d584171c522c9c5f24ea98b0a17b42f382db1e8e04342948ea90a7a242421982c308722d12759c2db04323d7c5fbc2db0432050c5fb8b1385d63acc14180870b0617c42ca8b131dfa04045a64bf785b63d1c1df810d0a52021c2c085f50bbe2fdc5d584171c522f945f48b27893e3ed44818b2714612fde16d8f47077e021c2c285ed0bce04342948bf7086a2ecc16189031212130c24189009ecf0464000805485b7050c28782db1eaf086c17382eb0eef0bdc14b430b8006014216dc52906160b6c5f38777074e08ac7148f568eef0b6c5f4830b05b62f9c054810d028614a43bb822b082e021c2c085f50bbe38a45f28ea7013a085c7c98baa9d4f14a40308ea70cad08ae10e822a8eef0c2c16d85b1876e2f9a16dc2db0a5216c47c08c0907623e3a2d8c3a71ec90b6e185810d028614a42d88f6505b62e7c5cd8ba30a7a02a4484865b013a0b0c7b342db861616c47b280870b0a17b42f3810d0a5238a416d87770586240c7c589088eef050c3bb8c03176602a47bb4777821a10d22ebc12b0eed0b6e04385810bea177c2e1859f021a14a460282db1ca602a4161815b1e5a0d7c31a811703be0ddc033812703e2020c56845b186160434294809501360efc043857f0be615d42b485b1076e300c602853d12120b0c5d885d7040207bc0f5802716fa004c00e815503e239540be806901f609ac05f812701ce2bda7bbc061042e02724e7c06306e511ce239835e86170434294830b1642273c5c98e2917ca3d9420b80870b0217d42ef8f771f692c8629483ab07523e3a4e7c30b021a3d9404385850bda179c4e78b9f174614f421984391685273e2948e29010e16042fa85df021a2c847bb89cf058624247cc810d0b0217d42cf8fae939f16142f685e70b0217d42ef810d139e0b6a7bbc30700163e32590c5291c5216042fa85df021a3ddc59082c312123aa47ccc3651f4d2c862948e290b0217d42ef810d05b63e6429e89928a6f021c2bf85f30ad201540018eea861b01840f5824901390c2e0868529012a026c1d38b2117d238a41df8be5082e021c2bf85810be617d42ba859f0bbe3ed4002800906160c3408c8fb717560b1424f853714613ede08881eb158a07c41bd806c9f6b0d941af8bab06f604445624fa78a7a2ff24e7c3c10a5214b47cc853d08660f341af89cf1e4204441d04f9997fa2ecc1af811106f62b32590c10d077e0e9c0438bf70b0a17b42f38f99074e057421a8b2097ef16042fa85c30b3e394c16d8f2d17ed3e661d38f7d973e10d45d14bf78b0217d42ef859f074e023c04a810d1ca60b6c1af82c306ee0de41bd811717ee2b44093804500fd3dde2bf85f30ad2)) (q (ReplayFast.packedGroup 6 0x43458a8b330a52017c0a18125016a2bc407f8f050ad217cc2c880ab01e9057e2948e2902be05847a3865b0a52017c0a18125016a081458c8af5005203fc72780871f022ff2102c15f02c23d1c32d852900be050c09280b5040a0d840434205821a04847a382190afe17cc2b48205093e0d8c57242058afe17cc2b4836315f505860b0815f051614a402f8143024a02d4121815f02c20a2c287829b06e608141b0c3af07623022102cf4f0a52017c0a18125016a02ac043857f0b0617cc2f885690b2a21f41ba82051e0e2c241b08ae2840b021c2c185f10b7615fc2f985cb0aea07c40868121046639ac25d8ad51dd6069c1ac800302ae0a240368b05040a2ab21bacb0f15d2126c5c543738a52017c0a18125016a02ac2ef88c48517043459d865b165e2cd459583b100c2043409080870b0617c42dd8afd05123b940d184bb02aa14da142c2ef029908662c38b2482bf0efc1458161077e057c02f81430a52049405a80ab04322c245718b9701fe03d42cb85ed0b0a0a140434219877e14a40a1816102be017c092801f06920efc294814302c2057c02f8125016a3ca411180ab08e2086476f815b0b7e2d3c2f48599050a2c6414480f8850b143c14d8161021a0484295835b08e5086657282191615057e0868b35165604340af8b2d02b604842508b2f0a522ce47a28eeb010e2d3c2c68583099a17c426c85bb1cd239b40ee8521050a24241b2c4150a0d090e5cb8b1915ea086614480ff1cc5058608681210a5210cc10c841702c2127c7cb41618432058410b8baa843310cc0a185290a5a16c41218f4704320b6c24e865b0782018c1b9837511061762121c5291c5210cc2d881430a1e090c16d829b06c923165928bb517460a2473c887c86cb085c294805f0286049405a80ab021a048451485df1e420d945cb8b1915ea056c29e828901fe21dc07981dd0b2e1e7c2f6823d0b7a231425d81a88bbf14a402f8143024a02d4055810d02420ec424f85de945314a402f8143024a02d40558c0910fa3e0476542438286196c030821703d6090c04e42db8a520b6a32dc10d1f4116c60de85b0893b04340908143166e2cec24e8f348b6304342d8809b012a10cc0a185290cb60edc59b45b1837a10cc04d8095028614a42d8865b824a007405580b503de38a41d3810d0242196c04385830be2165443e849f172e2c6424d8af490fb2c9457d849b1745196e1d385df809e2e1c5858289010e3b1c78e45b1874e026c04a810d024214a459d8e291e6a2cd4100811103d62ca455781f1010e00ac1bd8ef300d9161e24f8b0a89370a2478d4433877e3d9216dc05f1d2e049405a82db01390d8e014836181fe014216dc0a1027d08ae1dc822a82c304340a1852916662eac02f8ebb0249043616d810d0aae058408683a7124d04360b082db021a14a4295836108660d8c24d82c312062424262830316c2157e17788cc893705842198f8117d110ce219849b044e3ce224dc16109363d645f4449b821a0b6c29584730a1e0a6a219c36102c20e9c219810d0a52143c5f3828b05862e6c58e8289053621aa240cad510f90d860b083611f0230241d88364886b0bbc43e43658a523e3a1b1cea517990d860b081631e420ebc5d94163874e057a0b0c2db02c2155c0b082db15ad058621a843305b6043429480870b0217d42cf85c30bbe0d840b0816317ce105c7148be51d4e127c1b283630012002c1bb811503c2049c0f881f5158a028c04141638a520b0c31a8119022e058c00380af0162049c0ef81f103ea07cc7858fad15f62b445c280470b0d058e2948909120614ac29684fb0cb630120b0c1631e8e2eac16d810d0a560584239cad5060621f20b0cf47050605821b0c433086a058c04385810bea170c2cf822708e612041b08be68903089c219810d0a520b0c31a8119022e001c057812703be07c40fa81f31e722bdc5648b7d0516011c047807c88e7089c7a38bb106c30ee42404163886610d408685290936021c2bf85810b0617cc2fa85f10b96167c2ef85bb02c60d845f38b93082e38a45f28edf06ca11c41848e1317c50d8608685290586240c78583610abe2e8a1b0c10d058614a44848edf146a3eba0b1c433010e16142f685e70b0217d42ef843505b604340a1852902c62f9c2d88b93175638a47cf8be5011a0d847098be306120d7c1bb83e7086e10c45f4436180c2021c2c085f50bbe11c47758155001607b41af81f106ee39a426c83e882c7126c04385850bda179c0868f7d0936021c2bf85f30b9610d4086852902c601842398a29013611c41b08a35146212ec73481f1069200840f64a358a52130c25f8b751205058e24d843505b60434294852b176a058c29e83031f2a2d12514c061010e15fc2f985cb1dca3bac141815515aa07b40f8823088e7018423984348b0f028c03e453783da07c4734449b877e126c2c385371726056c7dc4537810e16042fa85c30b3e0efc21a810d0a520b0c48486350232045c003812703be07c40fa81f30a6e163604385830be216ec2bf85f30b9639b45a782d51ec1161e219849b010e160c2f885bb0afe17cc2e583bf086a04345cd8be702b639b45a78283099a2b547d9449b89360efc0af8f21170e139c04385810bea177c1df810d09a613340468b4f07d2002c742453795723bfc5b2449b886a10cc5cd8bb117ce) (ReplayFast.packedGroup 6 0x50c287829b03aa042c090805f021a14a45448a9d14fa0a240aa8aa90762127c5458f4f040204440f88a8514ea00c40ae8359115614f45524155821a08741158aa10752021c2c185f10b7608640d4815502b607bc5454219843a13a20a1c10d0286086453f81bf1661086610c87ef028508660a182190a560c0c0e18f4705b508660a1810d043206ec54a42198286043410c81bb153908660a182190376105210cc1431e8e08ac0dd82188287050c598810d03ae29fa145c03f1c19050e0a18bd10487043431c4163810e136c73341438a56050c181816304862f0c5aa82ef17fa043454e8b55180214a47c0853d010e254c46c857f021e17cc3ab85a91dd204ec0a6809f01f6016a121c143048611d429581430606058c14582bf06e60d5c1b18b9e86e711cc5ae4357813e00e429583030a1e0dcc1ab829b08690d5e1d880870afe17cc2e585a90a560c0c1b182ef08360d5c02d80fb02a6121421b84d91c1d0d5e1d88c0309b60d5a1b9cc091f0210640438373086a160c14185f10b76072c0d1815717090afe086852915522a0470b8aa505de14f44a9428b8a560c0c09d828b0a560c0c28782bf16b90a2e29482ef09360d8c1458acc893714a46048ad1083204ac3a544758a560c0c1b18bc886eb01842968ea103d50d8e28782bf88320a6c240428b82561d2c3a08757057e1d420b1c28b044601840f581f102860d8c5e18b5505de058c735436382860a2c1118f2b0a5a018411181eb03de059410a815503e2058c29583030a5211d424d809f013a0ee4222837517362d0c1b18b9e86eb0dd42c185f10b7615fc2f985cb034a11c426784d908e612145ae449b821a3e245404475821a14a42958a8f16922f2404f8419013a0ee42228bc70872252447e82d314390a2e0a18243051510ce1d5808685172ebc161810d153a2f0c295830316aa0bbc145809f007214a446688d9021a2a745fe842b082e233a145cbaf178614b47d24243848614ac0a1830305b611d424d82c3093a10cc20c8b5d05de23541ad80870b0217d42cf85c3051607cc5c081cb17b912762398bc889370194295830307822e9c5a28bb31f6210d41d780870506160c2f885bb1e6d11d62968211027611d4161849b093a10645ae8f9b1599127629488cd0f4a0bbc0fa8ab0893714a45a48ac1179204ac20c874488eb14a45d38abd168a2ecc09582ef08321d2a16dc10d0a522a2c5478a811c2e0b0c2af424385b62e1c1618143171614a4295830316860bbc12188cc88e71064219c1d706e7143c295829305fe120216dc143043214ac181837305b5105e204805a86e7027c1b982c302b60dd42c085f50b3e170c0ef81f11dde049c08b811301623eaa1bac3751ef2300a1bac3a9010d0dce29584450a522e9c5a28bb317620d8e17784190872252216dc52b02860c0c29683a1027614b410885290a56111416d82c306e610643a288ed11fa23343d2806702922ac216dc52b088a2e9c55e8b4517662ec41bd82ef087224e210cc10d15160b0c1b141438286024404b808b0132086459a8f831f422cec100811103d60ec45948aaf03e200c40ae837706f62cdc12283e884330b6c10c810d153a07445ea421986ea143c14d82190402044409d81d5021a14a45448a7d15522a045428a7505120ec4018812b0e763bd41ac87388433143c14d8375043110560868aa91c2e2a945408f8b1516044409d85d714e90dd67c1814286e72b345ae8c0302560dec3a143638a56111408685291c2e2a945508a81087223f216dc10d06c108660ea810d15160b0c1b1414385b6050c030821703d607c40888201061a0754086821915390c3605483b7013908660868aa90762086216dc143077e085c18684d2843304345508a8514ea00c41bd815d9eba01b20a1c10d02863e8416d83610a1e0a6c161815d172e2c64600815b01620a2443b887109863e440d4415d8586143c14d852902ba0dcc4818219093e0a245d1437382ba10647d58289173d0576161852910d621c41ad8219093e05745d143658e6a0b543a04363821a2a2453e87e715510b6e0a18fa1021a2a2c5d58b87161602c414480f90b2e17b42de81c716d20b060ab81a2857f0b0420d853908e9058629d82bf06c9057e11f809c82873d941d3822b021a021c0a1816102be0b6c53f81d116610b6e08682db06c3075454a42db850604342408e1703a22f5420c8bdc82bf0e9c04385830be216ec04a821d02be25bc595415f874e021c2c185f10b76143c0af82931cda2e4c5cb8b9f08321202145c28b03bd057e1d380870b0617c42dd85810bea167c086815f05860a2c0e881a315110a2e003815b02322e5c121c419173d058629581d30601057e08681d11529050e2c285ed0bce0e9c5d78b2d17622ecc5a28419087210c2086cf0b02be05840a1822505d60a44173852b021a0c1402f81431d2e049c0af8f2f044a0b6c48c808f074e3a6c0438adb0052393a086c15f02c2050c11282eb0522043459842059df21ddc7b9416182c2057c2ab8205074e249c0af420582be08147a1852900be050c09280ab1d2e049c0af82e705d60bb41418919010e15fc2c185f30be216a42ca814d01e62c02102c16102be0b3c0868b2f166a2cac10283b117d50816086815f0286021c78785830cb62cb42f882290b763c020b0c15f0286143c7ab415f82be)))) (q (q (ReplayFast.packedGroup 6 0x28c18e45a58202168e05881e383c601422cfc2f905c516760ac802b03c23d8c02845998252040c057802900a215a42b5856f02c23b8c72c8559022a03240a783ef0b2f10a420e4595806205642c8c0690d6e07822c7ce8f03c11636179835686270c4c289458b8086082c1cc80808b0f3afc0284381864a0f3c1c04585839a35f22c1c0b101f116061d58ee08aff043470b456d87a20e022b2c5f10b6915862f8858e8a4317cc290455f8bb617aa2aec5db0bc9156e2f485ee8ab317b42d745378bea14da2aac5f50bb914ee2fa85b2801b159400645398ac2003229bc559001914862aa800c89d33d0c2ad44c780c238c20f3c06103cd12862588e18893b011c716408580ba0212040c05d010109fe28d827e86e3018c1b841ef80c207ba0f4c06103d107ae03081ea83db01840f644258a521092213c529084d108e294842280ff017403f407d80ba01f2041c05d010511be28b846e87ff14641ff427d8a3609f2140c51b050109ee28d827a823f017c08f412380be048a088c3530221126e0868ea2890304345524475821a2a82239c10d153910d60868a9888670434547442f821a2a2a20dc10d151110560868a84878f04345404375821a29f21b9c10d14e90d8e0868a7e86c3043454a43578b820782162c15b015e040c09480291e0a15a42f985550b3a16dc0068357022a3b7c736845107e20b14290850686bb12c429a435b9e8201421abc0af0252044a18ec39507d10c2e08181291e823c1216dc5530a690b660e68d30840b12d4107420185de08c20aac2c30402044a043c08702aa075c6ef415582aa34e46d08dbb1a160b0c058815b05120d5a0aac0ab02aa34dc6848289040a370210cc4b5073508160588f9103960b046be415582aa33e4144815b1cda16ec2f885c503c207cc69881cb1a7505560ad82c303ca17142f885bb1cda075c0aa41ab85123bf2055c1d71b4d021e0d580ab1b62376469f8dc9188a346c04381011ac9021e0ad8087040a3592043c21919da01040ad81271aca087c72a8051010e363c01680731be20c3c236833e843f02c40f1c5690be61644748408780ae078c0f085c30bea16042d585cd010e053c11983a7086e0f1c26c83eb1bed078e028802d1be201740f8808106ee0e540f1421981623afc7824205840a3bec0f084710b8a170c2f885f50ada16042e6805100ae021c119802d043d0816080805d03e207cc6c7804300fa0214051837703c737dc6fc811788660eac21c857f0be616a42f18153045e0f5a055c0ab1b3a30b469a8d07058602c408b81551a9e3ea40f28159039a35e208bc11705863bf42c885f30ad23b5c2f485c90616079208bc1011a9d02ae0d581e302aa0a2467c8d0b18323424161815b03ca17142e185c90be217d42f4856d0b6a16042ea85a50156348c043842f05b20bbc67e40ab8232045c0558001015e049c0288cb701f60104073826b04f234040f9817c83c7081460e8cf90a1234b20d5c2db043206ac6d08d9d185a34d464982c3004e07d40f185c90bd215ec034812b1a9d06ae14481ab19f1086610c82db040a36846ce8d0719260b0c05881f5063a078a1abc1e5063b3c442e24205840a0b0c0ad81e50b8a17c42dd8e6c840b34241028c3285b736c46ec8d3f1b92311468d8cab02b602c401381f503c23bec2e285c30b9211c42f885f50bd215742b685810b9a15ec0068055010e08cc036831d043f0f246f88e131bed086669a8d3918fa34dc0fa84c6840308040f242058a123542100ce230b4506ae1448d0b1832342463982c302b6009c0fa81e50b8a170c2e485f10bea17a42b685cd0af601441188069028a33f20aacda705123442088c1250a1e0814092811103560b6a0a1c5db0bc104460ea82bf03a20a0c088812505ee08b4167810d0a52385c178894c8223050c09281550402044473781f103a2043453f8a811c2e2a1453a80b1006204ac03481150aea05862f9859c82ab049410d82f705ce02440e8810d15122a2c24f81551551050e08681d114f904960b08bd502c22f440a1821902c20afc085850f052a048429582ff09020d6c0928f47036a2ee45a682ef1d8a39aa092c14302c2086415f81cf024906fe0fc803100d105860a1821902c2043454e81bf172e072c5bc815717ca2c6414481a30b6e17cc2e5850f05362f0c08581210a560c0c5aa82ef10ca08c40ee81f11e9e2eba0b0c1d702c1049629583030a1e0a6c0b0810b024212041ad835d06b2087c092809701160d5c5a182891ce23e121abc3631e920d5c17780871cd615fc0f885f31e9e3bbc2d4812706c10d8e1ba836305de2ad4735436395822db45d381f700620572092c21f00be14a409280ab016a0d8c5a18b3f15b60a240ab8035034600342c585be86c714a402f8125016a3a5c093835705de021c735857f03e217cc7a785a906c3053407e8adf03e62b921abcb8b15d22db47ba81571cfa03ca10fcb01161e2c141778e6b03e207cc7a78b0a82c3042c090805f021a143c2958a95151e0c0c540816105de3d3c10f81f1053639ac1ad843482c304345478a7d15020bbc0b08a79015a03f455283af1d2505860868a8b151e14a42968f4914ea08440fa87a70f5e1edc3d084a102c22a92079c0ad01fa03ca10cc10d043206e40dd8a9285b7075415fc10d15250866086821906c108ae76a8be08433) (q (ReplayFast.packedGroup 6 0xd601a80571ba1021e2bb85aa80af00d402b8dc080df009c095835a80af00d469d808701f602ac0ad805703ea07847b8857b006a149409585851e9a161c0378033187637941458deb078a16fa043c0351a7602ac0ad805703ea07847b8857b0b8e156401a85250256053c7a6858700de10dc1d38377078630ec6f580a707cd015e01a8d3b006a328c29280ab006a021c17c8c3b00ae0404688405780ae3442063cf17029d015e16280410b86361c02b808d0116028c6f585a300a200b42d98de480af0b14020805705b207c40408395043e031c6f240579bd6015c0f8808106ee045c6f642c5858a338a17cc2f9013e041419042f985f200d601a85651a7236ec64e8d550b2a30d41e4802709ea342a2cacc9d1a72355409585910396360a2c8c1f70b29161e01385908acb00d404380ab0aca161c69b8c7d02b607d40f085c51dba33e40eb8f231839161e2c3859f192e16840808d088b43009c095835b00a215a40b08d090162142470381128b3f056c2cf80270b09167e63981010b86073464745878b0e075c619458d86fe01aa2c3c58d0b3e161c01280fb02b603f40eb8c0d182607d40958595006607846138c491ee209e41fe857b01da01bc00f8377067916362c6859f83ae30622c6c15b03ae30340fa812b00aa07822c3c15b0b0a075c6064585825607d42c845659a5a14946a8431d868212c41d040ab9a6a02ac6ce403583ae00d469c8c351aaa0f2418e44f58162161a1e4c1011a150c7668580b10b0e00ac0e68d8286170edc1f3428789ea13bc29a403583ae00d469b8c331a1202c46a8858502023c0a105c255058d068e105853480ab17142de8ec905063bf201ac055014616340ad81d7010e0b3c2cf8035183a068c664804119f20404284828705b207c404083951a8200b402885691e320b240f2403580aa167c2c680350b420c2c0808527063a07cc1e4431d82b6078477d85bf0b8a11c426c85650932117c0e68d01005605fa185c0410146170c16c81f101020e541e485c3063a07346ca42d98146056c0f085bf0b8a3bdc26c8edd1d92396c02883a7000200b41f483951d223472063c02d00a101560eb859f05b2031c2cf858d010e00d402a81070615168e2b4856f0ae23b8c2dd85590ace0bb42da431d805a168a185c0fb0616173407d8cb719e60eac74a430b811602341858f0505da16ec2b4405582b601542d080410b86015c18e8073039a170c680821f00a200b45e08d948baf0c3c19e431d83e2022c046831d1a022444284431d84f20c722eac021067d015e0ad81e100ae17146908ec917dd17361628cf0818f075c2cf80c705b3307467c81010b860b620d1c15b02063c142b48eab1e32068c0f285b784b60b22063c59f0b1a00d42e68041008616dc06345cd82b6173402ac1011a4201541e4c1cd1a0101560f9802b03c216fc2e28ef71dba396c1e480548b9b056c0e685c31b2e015c0f8808106ee045c6cc405783c216fc2e28ef71dba396c1e480568b4316842dbc103020232da2d0c1cd018f170c063812919ad167e2928d2c8b1b02ac69a44c19dc63a72190c03900b50be6055815b010e16dc190815b03c23abc2e240358156021c01a808d0116027c0518c4f02b6168474040358156149401a8107010e02ac292803503ae2a6c239804102b6163462782f91e9a39dc7b881a303c20a0c0f8859e85f316346278c1901622a6c23980410b9a309c13c84c103e202041cb85350bb60be2260c3a702b613022e6c3a702b607cc260cefb0b7e11c426c84c118a608a426a458d82b616847a68f7103c207cc2c6459f81020e5c2cf45a187563142214c42901ea168408a45bd8b8e15640a6c14d05da0b8a01ac03503ae304c07e8c18806b075c6098129015e00d42c6c1cd184d1496055815b010e0b3c292858c8b77056c755858b83460a0c17045258156021c6ad852519fa023404580b10bb617540ad823306ad149604380ab0b76175c2ec8cd301f633f405885bd013235c42ed804116a6043404385cd0bba02042c58d6f072e14d4292844305f2038c208458b96a604340ad83ab1e9a39fc7b88edd03c207cc6a4827905f214d42c58d6b0bbf00b41a580548bbb056c0f8807b03c216fc77b84d91cb60eac1f48d6e8bb70a0c7c88e6c8b7b01742de85d583e6175217cc2f90a4a0af22dec15b1df607842df8ef70b7a396a2e6c04116a6043403e807f0b9a08122ecc0ff19f9175e2dd8d5b0b8617560e68d488b9b09e418e820b0b3f167c29a45c982d206722e1c1f30b39170628d85150579031e0ad85c103e6335c0578f05005215a42b58f191cb2079479280c68b83056c2ce81e119ae171476e8f048b1b321c0fa858c8b7716ec61045bf9e1207822dec3a7098202741148d72806b056c0f98efb006a07822ddc1d71ab516de176835703e204e479845618bc60f52228ce2101e900d60ad85c50aca15847b88034864307cc0e78d86806b00d4006817f01921144190846084670bb417040ab9a9e02ac6168233192607d4095802700d215e476e80510202341a2dac153079608da2ccc0031ed108ce2cc8cdb1a0e0404020823303e635e410f8051005a36d42d9c3fd0b6311b42d7c30f06810c7602080f101ce01f4042801d01460fb40ce423382021694001802d03c236d42e28ef71dba173472d805704660e9c1e484d91b6e) (ReplayFast.packedGroup 6 0x196402e805f027a14d453e8a3494ff0f3c26e4a7d86aa024c04884f105d60bfa51ac54b0cb2145429a80950112018c02e8495096e0fac27783fd073918be1e984dc8c5b139c1f5462b8126006424781ae8c530f4421d44ef812a0224031805d0036003c3148341073a0e8c27783ea8c530254044806300ba12c424888fc8c1318bc51a860911b218aa304c4030c5a182453a862894f30f341918de694eb017402f813d017621f2316c62d002e003c02f8127021e100c20586290bf603a40a380c1197528d6203862e94630b5c2f3492786521182438c48d035d12ae25585348c3f333c662812b18c517e630385f900be187c0a38d2886ab0ae41aa4641895a249a161c63110e20b0c3204a2984a602fc1374a1d84a609ba4b7c4cb0ab63d32309c06100be184c0ee8cf7198203f4693464180ba017c320887092a707dc0f98c9a929b32340fa8d80924f018c02e83dd0741183e307865703ba18c60308631124e04ac0968ccc924f18c402e806118be04a464046598126024403182eb02490d5631e8355124e185c08788d90cb124e60ee835912723722493c62f04b6249a49ccd0905123672493c05d00be0ab43128e37027924661f780c307ed0d5602e805f06aa04ec30b435586aa2464093805d002e003c030805f056e0ab430180e70c4a02fc62b8cbd03ee330248cc12700ba005c007806100be0adc0e282ad0c06039c31280bf18ae330c0fa8cc086ab0adc311805d00c224643018623024e0bb4031805d002e003c030805f038a062410880e70c4a12d405f865f0c9e332466183551cd519063208289196633d40978c7092330904106464180ba017c6928cbf025e31d2318c05d00c2017c63b8d27025e3302313c6410c620b4c313491183ba1292484c44b08c521c602e805f10d721c44358cd1025a3212320c2d105ae1902438c8711a55240e02e805f1a5231e40978cc491fb0fac1d048ed8856107a46cc06300be109a46ac51b0a69233e02e805f0275231602e805f027922ae097812918fd220e11684e090fb0fbc1fb48778782138a438ccc7025e31ea435c1290256319231ac42b0c6921962618e4c8fdf0774163417382e205cc28947e79ac604ac69e47a7875e3b8a3d2c15702f91dde157875181b20a023a1c37906fe32aa3a0c4f7076e0fa239dc03d00b51ce625f89b68e6b112c23246b7845e0bc232dc49f00a918e602380ec8beb3ccc03445f380c2088404e45f1815a02c462b45ef84360ba22f6c0b91c8d077e0ac81f703bd17ae22c85128b8b0eec2e242e18282088417045e9814202022f3c1dd097a37322f2c21b05d5178622484628bbb090418245db81aa09f22ecc18904f517362a5853481e302d408f40eb81e2004407545c7897a15022e2c3150691170e29485348687151c29a433b867600541a145bf814602022dec045071e0c4419e45bb84a609b22dac51108dd16ce28184608b4b0b4c16545a3832e09fa2d0c07b027d167e19983fe8b3b064414045978a9a14d22cac33308dd164625e84a68b1f153c12683048b170884173435d8a2e0d722c3c14b0881161607083fe8af7115c22a80228acb038c13f4525818a04ca290c2b7060913e628c853489eb090417f438387a20e0a279c44b095113b61108f5088530ec477143f1939e3ac43fb43c99d8615d21e2c03900fd0f0e25a83a285b3023c04684d2810f01a4043814e83c302e408f40ab80660dfc036405583e605642df403581360fa2000c035000202ac02a41d180f604ea055c0ab0202074c688416188ba144a0a6c21b049d045e18b85128157074c6ad406f876e0d2202ac03503aa074c61d4001800202ac6e0400384be09ea000c117006a0154000800300de31f4013815b00a215a478c83c280df000c69d80a105ee0714698821b0b3a39540f88569049e3b8c16c8d448007000c03740af87563b8a037c0af059e08b46518d5b05e201ba057c1c502b602bc0f081d1029a15a42b78ee30ab235240b08d01078a36620e8c02b03ee31cc2d28c86829b39540288027191d000e0e8856902b63c640f081f10ade15647558e6d0506074c6ad814d0006338a0a6c0a1008201f4093814c878b053c058842883a339540e981c91b0d000600081d100690f0e0f081f71a62071469d41d183a634ea0d5c02706960dfc0298f3300d50586647812b1a9102be2e28ef71dba3c7c72d80511dbe0e9c016802708e238446584001806a045c00080548007056c0578029025201442b4856f02c214842ac8115029e0fc4001400182b6074468d82c30002079409385c51dba39540288d01004e06aa0e8ce630512377c0588f03038a363a0d5c62118e5015608b8035035601540e842d987660eac6a384ed1a85015602a808b014a086c17382f7187501560ea8c19187601546068c21025616440e28c2680ab0bdc10d815b18420b6402a81e103e2093c6288e9507660eac62984ed189d0b66058815b05b207c42c743219d863a7217cc15b1cfe3c7c2c541ab806a06ac0e8cc1d03a234ea0d5c035022e056c0ea8c45058607942e28ec90356306216cc1271e6201f461080410252304a162c4f909e614d210fc44908c9055601380508227026c1f340038b2e3b8a000c1130ad20144000800302a9044e16181611e32044c00381e482270b0c08941179b4e02ae0e9803480af03a407880b704f5))) (q (q (ReplayFast.packedGroup 6 0x176a643c2c313b53216509842b13d13206022813c98ff0f342c34c7d8976291263dc0c304dd31de061827298eb08bc25e84de98e714c41824c71970a109a601cc0304dd315e1bd84e085eb052c17a4c538216300a628c0c30db5313e1918a7c88430fbc2104c45865e11ba61ac4bd0c5d30ce249855291fb01740318089012a23f2616c457030611ba613c3d107a62032610c44f097612920e2c301038a0c0a60ec3cf070d306e1d180a307d510761ac841c98330f4426e4c15885610ea609c359173d30362668dee981312f426e4c0586a6184227ec4bd094613f42a04c03817604e2600c4bf09bd2ff61e884e297f312fc5fbc22f09bd2fbe188836e97d710ac2a147d982f21f625f4c179178d2f963f08ba7115d2f8622d851297bb28744574bd58082028403e4bcd866a0e925e3c271178e11925e4c049067d2f1e18d80bb07fd2f062028712977b012c02383fe9773012c1a0413580ce04d234fc0c10d3d2ece4178a0d0fa62eac4ff4bb182f22c3a568c24d15a12ebe24b885c975b010c0424bab82f224225d3c1790b752e8e19484f3070a07dc56f4b9f889e130c2514b9b82ea2e5e116820e9727112c49343bd876a0ef427d4b8b876a0dc25c3c3cd08812e1618a83bb06e12e060c6820e96fb0f7459b4b79876a0faa5bac149028a1c1a5b6c14708811b0e361874c8b0b0cd42c24b698a32170a5a1c09701322d0a5b2c0bb033d2d8608587b096bb007c00a80ec96a7130c50f45498a2a152429a4b4f8a3e0b542a04b49821604ea5a2c0c5033d2d0e0f780210fed2cfe1678540960b09045824a0b941612fc50149ab897a130c4d54a41897a130c5204a05897a130c5024b3b818a030c33e4855897a130c42a4b39949210ac51743438a2a0d0a59bc54d088923b61f788ec8b9b14542e64b3389762822598c2d312292cbe1208214965b2b6c4d84b2b818a2872594c0c507ed2c9e19b8b25833211ba590cce119d214f46734b1d8a0609ba58cc787018a284258ac4bf1c992c4e062826e8ce3030c0628670961f03141394b0b864e1cd2584cf2512412c160c682148d87051c3614b01818a0fea57ec3d3088104c60a4813095f705244b8450587ee141413749538292110223bc51d08ed25364a9894c95ef0c9430b406d806201b220ec4bd08392bd628c85128f4b00ac3d2474181521d02578c0271e790d7e1d4835e957300bc55c459d855a1672574c5290246007c74580990fee050409242a181aa0a82572c37106220ffa0ffc17903fd08060f9820095c7011c0774adf86521cd24d7cadb135e12ec4da4adb897e12f44d445f5804e17d21e2c09f07892b5e289831315ab116c0114ad18a9e13ea1afc30906f20d7a263c47f0c9105ae0b584c68beb17d40284a9d82e607ba267c54d15391336266809b099d2b3629d85b8959300fc02d4069825e01a2563c5190a2a1042562c59707d12b067618f7a80d307e40344abd845e0bd255cc12f00d52ad61ff841095630ecc75e459b85121422063c101018e0142036c1f900d9157e2388498886310c42af859a8b1316242af8430955f07747034477897e11da556c4bf05aa3932554c4430a692a967718e930ad23a22550c17904e52a762578534953304442394a95804e3af2549cd0f020235620f1c029015a078a547c4b500f60e92545c10707fa1042544c3ef07e92a162568370950312cc29a4a7d81860fea53cce651ca929d628e84bf0a7d28d607e8c169207240c08081031969240e66780ff19f5209e60d80fd18291d860808d5e8e530a1c1f5465985aa38ea32bc101020632e232ac4b3032e16d62da827a8ca3055c0d2464d8072027c02d464b9c360d22324c3bf0691191e047808d09ad046620c811886330c64289464586d2108a321c3df088918ee0a282f28c6701c409d46318c6218cc33980c30ec118ce05f80c50dd918c634a87290182209a315c3270c3b112c23042a1854238fa30dc5c50845107620e850109450b961728229099d186609d81390082020230bc44908c1185603383868b6716cc137461384c6034c13f441d88561072308c4bb089e128a307c4b500f60842306c2d505e5182e17f822d09bd181e30380008c13017403084b3032e084a303c05d00c209040c4820c8bf306241404001800218f40008355080e125c30d863b0c6e0254044863307d60f4c02e8061194a370c0fa81f71ba607246c440018002101c2fc431d80c6017400d800f063a0e722fcc001119e18241aa80950126024403086230c2e17e4320866105d6198c2698a310cbd17e632780670bf2077432f45f980ba018464a40018002188c304865f0cc617de12d84ef85ae1fba1cfc1f91929000620188d909de000432886470caa1934161c3ef06460fd2000c35500020b0c201801b001e13bc19e809501120f9c46c839f0bee29e453a864a8bef29d4322439f8c8619241e6843a8587100c000854b06aa025404482c30c220e7c1f584f706090e7e21d860b00c6017400d800f07a60f3430a860d092212b41a0839e858718ac30480930122005c007840b01d20bac161400191b20d5432c85f90cae18ac031805f00c2000400b800f0832100c20580e91206181c30985f68bf3183c20186190c0e043c20585f88c33102c0ee8017001e03a4318861108561862307c017001e1874201840b01d2183a32cc54b0a2a) (ReplayFast.packedGroup 6 0x50462c8c550be23b647108e909db331b475683b3075e31bc6348e8f862a131a598cb3118a934960808c58966321bc62e859b18b124764368c0a922f31640808c5491a33184265c1d318c506a663784db075a11c47a6855b099614f46364007851239fc7898f1f000e06a245dc1a91ce6160a45bc3b318d908ce0f982331db106ce63181b318b5220600381a490ff06cc631486f8382318a436c1d718c51ede038813e8c3f12b430c4259895e091412c400b8016187a3d5cb3112c51e86440891d05a222ea3cbc8b712ca0b4448b47958f2a21fc16b88d08f2b0b54169886c8d97220416a82d310dd1aee35d87970f420b5c3db46bb8f2a1e7c16887aa8d5b1a8435d86ca8d431a843564b3b9a1634923b1c9450eaa031440547338d3e1bda395ca93187103be02480ee8d47011474746758cea1d8c061872a8d431a84351469f96761a7c3994ed7814e36ea433c2d510cd23ee45088fb05a2251a76ac14b1a813b3e009802106813b1e07188c49d8b12c41998db6960b12cc58243558126024417583549d7f355c0808d0c9d7703fc6704eb1896223f21aac3551d613ace1fe83409d6301740308001048213d4298821086ab0a941aa4eaf8b8a01bc1d04ea98042007c1344ea78312232a752c4af0685035e06b85a0964b12cc19c8b249d47084c050807e84b3062410740bd84b202f41374ea18e1a0f4437341a19e66068274ec38d01460ed41f44e9b82f2178274bc1cd15213a563bf80c513ed3a3e28b85190b5d3a2e34e81790e253a263b380c30e613a1638b80c310ad3a0628f82d70a8139f615c84f49b630b4470382f103b62e5a694c22d1bd931e668380228bab004c2ea48d38082021212bc25704dd113621c8150863f00e46d84043808616fa0bfc2d704b60b1a005c8d31a5231e2002c1f9001600142dc85770a7601b40bf844d063e11824b5c29f0005234e0978c78910325ac46982d7110139e611181ee9ce30a9417e4c79990604a463c4d29825a34a213cc279060910a621485a89cdb08a426945d18ab21742733c5191c29399600e80e6822b02c408a4e6382e607a20cec46d0339398657483629cb7009c0294e53811602641f44e4f80ce1a2a722c11f1c7f004400f833e9c77008400f826906251dee23886508e9f1dec33a814b0e9d38de01d80ec9c630ecc1d6843a9c5b14c41074e238c9a076270dc4af041d037606e8280833b012c0ce4e199a5a008c065827c9c2f038c71f4ddf8b8e0b3c6ef460b859e182a153c2a705f90a7614e8e3e9c1b0a740014df9875639aa6f6c44b1bda118a68ac2470a9e0c0a29cc309006e14e23b0cd150ec230fa6fbc25505910a3612d82d1051937b664e817503b6083a6efc22d05fd01a601780689bb303f47bd4dd180f60f0a6e4c55108892c9e25a8b268b2b12c42ca4dc1869600b40294dbb8076016a11dc215042608ec0f74db9812e02642694db780ba018c1d14db58b8a01bc1cd4db1813e02026d0c2d30ff506e60dc829a9b3b144414a43f987de0fe2350c2d30d41348e19c8d229b3304fc09d80b50c71350e02480ec9a4b350c4b945f58bea30da11ec213042a08f40f7419b8336349251ac1dd0f6116960ee85a483f707740fd49039206307c51a8c0e9b2f3b6c2194d9586660e92165c1db02160b2a6c7c1f305e1361e19883fe9af707cc105439f9b720e7c6bd4d6580c635923cac2d505a61e526c1c2d3059136062198edb024935f608e84249af314d4767813a9ae7085c0f44c8f8116323a2c6c0330b1905960b281ec9ae305047234d6b827604fc02f8d49016a3cbc02481251acb0c440114d5586de1154188846e858728544dd89e1058628da6a8c54f048e083c1818d4f844207ba69bcd370f253526010801d0a52391c74680991247248c0924d3f8a2e34fa6a3c3dd0b7d351611484d69a6b34d43f94d4392520b444634d4185a60bca69fc25f0a2534f608d8424877b0ef44e74d25830e34b469e4d0b9a16349269ec0cf04f9219e16988669a770c3c6964d39811a022c1734d378ffe077442e4d3594de07744944d31819e008a696c26104c6008a691c3311a4534ae13282670045349e72281249a47038c6914d2591ae0b5c4424d238c2609fc13080229a432484261891a9a3b0f341c34d1b81c60a02688c2670a25343e2a28e4d145610ac52148cb81aa0a0235dc2d10d7521ee46582d710f5342e16a82d310e9342616982c693bf26e41e689de9a0f02dc2894d018a4e379a67ec2d31629207e40f83cd102933e60e4827a99eb005c67a4cf7855a163a673c32919cd33d600780ed118915f62be83d699e71fc40bc886099e306dc14b4ced85620c02673c32712f9338e25d8cbe87bf0f7c1ed809c99b7113c2524cd38a262b5622c8ad499a30cb41ff4cb782f209cc13680bb0a0632dc1ff4ccd89863272664ce390e3d331e0c0818f0045331615b858e998712b41d24cc18a3e2faa65fc90909be07cc64e497b86520c9c4bd4c7d892e2862526c077027d29065208c7d149932f6201882a97470d645d1460d8296183265dc3d10881279e06185049303279c25e862f130132e611782f4996f0c6c2324cb5897a3272659c179196309b4281846299570f4c21d4c9d8896129264dc0c31439325e25b8534992b04e409d8c93808203b2647c09907cd32360a586848bb70acc2ed42af855e)) (q (ReplayFast.packedGroup 6 0x4a46444d61944a10ac51d4d5180ce03da645c1f319150ea621c83a8812302441734d2586520e1a68bc3ad09b60f62571cae301de11ba676c3e309f5291e75d8c3693ab290452349c181fe2a522b0c16b1cde0a4a1d4c3a90f4e15823a4c97713820c9c4ea4693811602641f5436586ca1a4c3a44ce186f2128a63cc03b18f132f60bc8f248d37142433c80c50d3502e605c836b1a59302e05483ea8a77302c29d4c7b831a088a637c51d17d5285e24a8a1684670f4c1194c6d864e185a474c06d1da23bc23b4c86711d11d5e0b9820c8e7f043c79f473380ba083234fc69f0e661da405f88308e6f043c2db45b1809616c21b2c3650d271cfc3ab82d70e6d132e26586e9018a1a4a0aec37b0752057223dc47b1c21318e6318e89018202fc4174c638dea19ec062869c890b121438e473f85a60b4439f4c5984aa31ea439c19f143a21ca5f0cce11aae03f46864baf837a3d1c1064afb904202fc3ae4a758e161b1c0a4867892df292c57d87868f2f04a46a047958f2a1e5a43bc2d31bed217e285850f153902e605c812286d70dac21148238a9e208a42ec1051b75216e1598ea690a7091c70d484b9c520492421c4af1aa108f6257823c905709945f046438aa2190a218c4311ef520760238e3c90270114188838f067d201e1da8ed885f70bec29a47918a7a25ba06bc0d710b91cb65c28422820708b443b40d798c6210c06b881d02060f34409410398c6210c0818c59100d1a6625784f881af217c415881318c61cb44218103100e212c42d83d30b0e382434c80d70f21212e24a884b1026122c429844918da118242fc4951096204c41bc32707eb0fd428084608e5b125c42d872d0206201c631884312a60f4c409410390ba102c34c854b0a2a31bc5d78c631086204c201882b020631b442584b10a6a14a442f8837085629d2081cc6310862ebc42d83d306a2110408183fa98df217c40e8c6310862ebc42d83d118de305441b4c6f903a21746318843175e216c21183530806204c41583230ad912ae28b84aa98db0c9c65e4c618a4e357253ac85b14ea31844294a7594ea217a635c4b509f1107e1f7887d18a6107a634c2a50511319e229859498cb05146a04c63880e2172630c48f10b9317e1e084449503145c5404c5d895e385262dc10b08493166205844102961a6262ac4b304822e02605cc0b14ce130c5354c0b897a12fc532453b94d229c425d8a6e837f3afc61b417d9ac2345c0808c40806312c41b5832f074500160ab81f9006216e400285770a7614dc0df80bd02f930062a888d4944312fc26e47b987fa20a23ccc0491d651a0e75481168007000c201878b017614143dc4003892e000c205868280071f0400187ad05621e623ddcd4d1a0a040461547998a962884116830485470764112c225035d000e0018799080e1e8c3dd82d11c71000e151800296a7051472045238a4614d2510c48f0f7a30043e2497b85ae1ea248bc4c319b523464bd8987064a271245bc24b06090d6e080835a9103152c676487f8846048a414c04916ba0d0234bc06503ea0e7a00ec013003a03a233ac67510520304062869690531bbc05f882890df0b4416b893490db07746104823895e2da23b2c57b032e088a397c04100fd1abe28d8d2d1246144a356c02103d91a860828ed68c3f12bc30f45f38566232a2f8c4ad0b2d172e5138b531441162e696827e866b0cd41ff45719c1a011c14e4567896a08522adc01f002a039a284c5090182030c39745098eca02fc41644cb89961d7c05f882289970304061872689931fc43f083d10f9112163c380bf10c10be66898ce501fe30f2144c551060109c60fa8e68846f12bc25a83e883ff09540bc8a3503ba07fc0968270846712ec26e42279e860b9a111c4b308dd08062a788d483cb0c6c1a98dd083670c6c0ba8734832b0654072827e83530e3c5f741a78d421ab416a82d70d5d03ce14480f31ce6069a0adc38d0b7e00545c540f7835221b40ad8c6918b2315460580f718ba088c2b48ec31d56171423888811d21056e1d78c6c81ef06cc62a886d181604042658c6101ee056c04685f11caa15c42b381e518be08041198c6483cb03dc2418e0481ef0a0c07b8c5d18aa21b428440f7850631544368c0b10fe316c62c810101ee39520d4c86d1816079462d81a914f1088e0f28c5b10da302c0158c551a4a01420f2c1cd18c506a643689171815056e45b8c6b044e21b4605815b18ce00b41a58fa282b70c3c0ad4163877638420adc15b18be018445b8c6b11a217c40b183490be6027463282230351058e46883bb18d231b43d385cb116e31ac1df8c6f09b608dc176815b18be17c40b1858b18c9058e46883bb18d231b43d385cb116e31ac1df8c6f09b6121462c415b916e31ac11388d110de31744368c0b0be2056c7738f4d1cfe11c47b8855b1dba177c633830f0b8a19241a48c6918de026c24f84db02c6079426482ed05a60be463248b7876e089c4378c5d0be2384c77388b71c41384e4368c0b044e11c47098c67005a245c75e48b7844e21bc62e8ee505123152113cc5510da302c2f888b718de31b41d583af18d631a4766822718b13b661c483e889a311fc268459b861e131a177c2ef02a5089e113822918ba166c63245099816142462c4e2198ca17cc62f4b31884a1fda48ec01500b517c648e8b3118ca) (ReplayFast.packedGroup 6 0x32c2084f9b855a3e6624181d89f2f33dc1568f970b3a1264140818f0c0e3d9c13e4f9799ee0ab47cb826104ee07647cc8225844a0bf27ccccf71f2e03943038f669f2f034c07286071c963cdc24c4f959e2a22027abcf571a7530c643c843318623c9a7c9c2c51b911c4638883270de53e4600f8340865b3b1c071832c9f1f31243f64f8d874601cc1f54f8b936e25f41e8899a8dcb323c18646d18db21b341e886d08dc31b9438583cf0dc13e26537878512421cfc5174b2d9946276a4d5c9ab165923d669688f48dcb0f341e986e48547152c24782a28d4b1ac43528e810db90ac6158854b06093e1602483409dd33ba46ae4f83941a0c8c4ed40c1818222fa03fc4b300fd1cde3c289210e6e28ba7c0c01f002a03a279ac057050116d6258832f0b69394e10d8e5305d53afe55483df096d31361db8c0a98931f4c31587e480ff0a0406c851b0b163afc107807f011a2a72618c2291e6900a6014802701ed26ae4d789aa85ff30c4626849f18910a8e15182fe9efb365c17f4f7987a6138a7bbc551116d348e1fe832d865a348a6f5cdef1bd6127c6e141a586660f92002c157000a06927bac4b109f11166288845908b623d6788827c8f9f23d40ee87ce9ee71c7c52781470f1126ae4d589b89ed307743e94f3d879a277279dcc0b060922364dc888d11ca17dc3e04f1581363c52787c7cd13de3a244794ee98696356232ac53b1d01030650689b3018220dc52d40c194de1e14506871b018224841fd873f064628bc4ed85291801065632a83fd0329065e32a81971cfb3da41404b2d965a26d2711c529150138162bd8d2b15e934fe76283331e7931167108edf042e2a723cbc8770f2e067a124c24900fe08f206dc4bd09450336762859f0b2a033406d857a8b17162c30481970caa09ec06c8d3e964f018402e82128b17065c25a827f0b161444622458b832e182413f858b0a222c9a0f0c1e11e752e061168b809bbf15ec63d4d8786360ffa2d1c0890126093a0cac609032e06542d18d87067234b269fc32f1a59348e6ef827c88a7114c57a4c6f828a1b0a616cc811d8e0cc40cd489b8b3e165442fc0e101a215ea124c4af011a092442f820e8207040c71048999132226c4508c6f112d307652c8a51155a297234dc0671839142634d85090de51d4e12284af0ea52dd628d8596844712cc0c6822307fe30b422a80e11e1d1df60c88d228ea7083c10a8e051c451d362ca8ec51a7e167a361c75302961df20cac6130e9a088c28881948ce719cc5ba86c312a933b62a68cec9a47348c64047798a9639f23b2cee915d200e401d813e89a30efc26844518162114234bc22d0d2d1d3630487648337066c79c46738e9a19cc0a587789edb0f3c7044f698092015a691cec71a452ebe020803b175e07627b3c3471a593d9625a81890bf217641308f6100ae01e47b1c2151e9e084a7b0cedf1c423d3e11c81ee86e309d47a740f188460dc404c80f108492b3656681a49c8b0c9c19286de91d702647224077864e0c94475404d80ee01327afc3df0889024604980909eb7097c14f8f59835a0a5a7abc18f00920a027a7ccd11bbd3d167888cc70501377e1308f11066a34b22f4c4bd1bbe137a08dc08b0235081e10385e88eef063c3bb4f4384823c0a7a0c4bd14ad1e861dc84d28d971b2c3d04f3d9e1215ea79dc0f104f934c679c818f030234c279cc27b0502037c6964d319a6234b413e479187661e4277bc2611ded0b3608782cc8be706442f94f378a32334a79acdb905d5176e07580f68087146c2ed80d50be6143c0214f338bee244a798cd0701d13cb60c8896a9e570a94794c2411d65064e2598e148307064c0c180229d7f12cc75f4d3f88aa115c78847098e9e05140a48708830f061c22a8d3e9e4701bc1ce4f219c66341a344c6730dc6019c3444f1d9c66344278dc173041d046e08d86189c8b0ffc72284249e3300ec1ff4f1181ca3c4278bcd13020230f2789c22712453c46069802286db108c3228dc906da2e2a787c0d100453c2606883fe9e0f0b7c04e4f0580ea0cfa781c2b71d65264616b8cc091930b3c68a4043827e133c2f88043166d0fbe1f7888f1376239c46485071321232647382d70a3e10045f5899a90f31544181486f855a17e21f7c3ef1376223c473850798b63cfa1f7c9bb1312269444788e71322147c12d83ef0a0e112c4d948678ed2219c43c40c78056031a433c76910de23223b4c76905a2219c4484f0182e607b277fcf2511cd00d604680349bcb07341064ca39dfe3286651837b06f23282651cde506fe328a77fcca51bd60df46f34efd9ae20c0a081c103151d38ee71d833e9df7029402d4ef98c9a04fa778c1411de211141cb813a9def007413f415f8496057a77ac48f0da93bce19486cc9de3394c2224eef896a1732772c2411c41314e6298df69dc3146c7054edf896a01ec1094d299a52137a76dc40b0da53b664c48ce713493b5e0a486d09da30adc17e4d3181be34c275fc197042930062588c009d77153c27c4eb38aa20c12753cc1f187e10e461e4201895a0802744c1dd193939ce25984f89c7b0d4c2114d8f85a2363c7034e2180f6159a709c0fb0821320607183fe91df012464042218442217a46dc8ef11b60f4447248ef879a0f4c4774ce199c21372644ca3903ba242a094c129025a04ac66a412981ee))))) (q (q (q (ReplayFast.packedGroup 6 0x11643a1828888b323c44e68b5312790a263f38ca8841309ec24b828107fa124c130850f01ca02ec000851b050e08245ea807d03b20234438420987de0b8c6618135037e1b9c38f8713068e1cb457b8288824713240e784c90302063c47a801f000208246688903010a048c1ff8d65084508262648277032215c428d84590411132613d850f0a363c04288828101ca02ec00082e30c26071c32680a7014a0b6436685950912125429d81351bfa37344a684c8826b1aec68581348d9b3d9c2b8468d9dae1af2309c27b04c2184c7a2851100020b8c3438595091212541f284cd0a761a344338f8b1bc11a36171817d034e1b846fe4687868e15c2342c5c507391a061f282e310ce06fc36686cf0da21b4c1948df28cff062424687528cf3146c0e3864d014a02340c344a187ca240c0d386e11be632b425086888cd33ba460f424f812e022c1274123834e0b8c091800f10d619a433586790dc23822303c7090d8916766a98d6909b6359a2b8c40309310f7e1b588d900450c3625d8f40826b1e247b9813513c10b7e1948a10856322644f88cc113c90abe4848278855b28ac43e8a06851328ac38b874d148509e61868a6284130afc28942078fe229ac49288c30bee29c2007c67f0d021a1c34289910d1900060078000838f1cec02d803b0501003e287852b001e0ab4713827d038e09e2000c2ad0001061e54e820c8003003c00081cf1c19000667b8001001e061c0e788ca830f181c6988015001e016c046808b04960bac17e40018002003c28d86071c9606442ce851104c231e4082803b1e62016c198824b18e611ba000c001001e146c30381890bb221bc288803b040e061a000c00f039e003c28d828104f600ec2888001040f102c2018f30800300040c3c27b001e0a0401d8f6709310306082805a801f146c156800f018238342b882af119e1544759828905be0b740c3852d1af2081c1ef8dc8830f0a2416e82df1d66233c14e80cf1c1a146c70a81871f26082475f8dc8855f030400782ad1c2e0a847068e6308210a8e24b8410836326a44d88b151369030615680c11d660a8c287827b03623c2c54c42a3801e030415682891d66154428d8e151f263bc400782ad01823acc144821b119e34c47bb834501390306156800f0182143c157827d01c61044731827a8183181c060800f10b6030400782ad1a62062412080211a360a8a060c0c1092a03042ce800f055a030461680d50821030615680c10562153c18242b1801e0ab436f827d01be033c06080010562146c66984988dbf003c15686df01aa042236fc6df01820ac420842a38546104236fc001001e0ab47ab8c8081830724060461b948e3432268c4d10fc51796456890b14721f7c5188a3c89a3134445945cd93de0c8c4e844a191a21cdc192832707a60be436f40c1849a030217fc325064e1f1a060c2ad001e09ec0008d1b11963ce4140841104c235cc12880df045a123c11f824b189a3d5c1a2831509aa108c44082cf0c361cfc04085cd0bca1c4406083d31a01030606084a109a21c6417f862b15261bca38cc71914da28b43a6c42b0ec11c467bc87110ec2030425084d1064e32122f2c74d0bca1f7c6448dbe8e9b1d343ef8c89147229046e2474d864e23cc3e687ef13e51cfe1ce873f0e9a356468086e108721d823a6cf790942234426887e28e7f0e7439f87370bcb179430b8a3e8e7f0e7465189d08e6f0c9419389be8c3726ac26f888d13611796520862b1e1d13465308f3314b1128645988bd0c562272060c7eb0fa218ac250400f855a003c2a880c11efa0304156850f19f10306156800f1d660304156825f1c1a06c414b40c1855a003c759824d001e154415683050392003c1568eb30482003c204800f09a210042a880c11802394c22240c1801e0ab4167827b04a2101c1f780c11f1e1fbc47c862b122913461568289001f0ab415f800e840307743a34111824a11cc6cb81b10221003e1568b2d001e125c100861b055a003c201840b09a23bbc2f28e631cf91796156800f09a2152c7ca8f3b056222040e485e50502395c714839c8403123c007ccf70402003c796849884033d6c007c00f04021342304ca5510ca298a186c781144a245439f88b4844b1cdc45f400f801e0894268874d055a0d1c186828104fa098c663430d801e0ab408bc51b1f3209dc70e400f822e13441568c4d001e0c34140827d0c42098c7ab839d062a331a186c4d1022e313400787770619003e007805d00c600041ce86090b5d0c362e2823f04822f546788191031e16bc1ce8693061933c62e282ad04f633c47ab8f228eef0ab467c8347022e34b43bb841099e30ab42da8498956b3e2445f474d99e2000208bc4d104021014156851b0c0e348c55a80d31dee1d3440e8277022d3bde1a38f9a99e312d447e474d8e9a1262268c2ad09a22cb6706825f19e1134659684d11cc707241584b2d855a134467b840308163bdc24a82a3048212dc2e644d19f2e07247ce85c51f2e09041258083047e181c67b83e5055a146c13d8f5709a2398c596853b1bd6362c6e28ca703ee13227cecf97055a181c1a38f9b03920a0413d8f6701b210427cdc45915ea098c1308f449f2f33dc7cb8225844a064424c4225855a09ec0ec826104493e5e3038f97055a3e6c140827d031e3d9a7cdc6070a363e6c023827719a6) (q (ReplayFast.packedGroup 6 0x125c59d400380ee003c010822501721ab41a3800105c6000c197807f044a01dc0078003068e0cb4048800105c6378c4d58837019503a65068f6911f1000e00780770042089405c86ad068e0004171827d092a000c03fc4d10bca01fc1e984dd061a257c60e88b08007024400082e31bba02441128077001e008405c834704fa3204356834501d2000c0ba818e80070004171800f041208944d58dfb01720ddc140800300e60fac6b48dfd075237fa074cc8100020b8c1938de30197032c5028a0a81230d1c0008b3b092a03a418d809081d300040078b3b10ce12543ca8347190206041938090817306247b040918f2a185c3654077801e08941878c81068e0004171827d092a0abc03b80910412049442d81890cf217e424a8c8107ca108c05c89a7132a26844ba89a3083a263205cc0bb03c2172c43e89fb140212fc4fe40918002003c1878c81044a08241a3827d092a0abc42d85f901760b8c09281890cf201dc171842301220f9417181e1106e03a405c80ca855f003c1048347000209f424a84b705c6049428d8522855b33bc608834b19d509f624c877d0be61042112c00105c6003c104812504fa233c698830f044a12b446a84eb073509f6007827d0513233c698427d801e08241878c81044a125c0108e7904b2000459d80211cf20c3c00a83bf05c6124c1f781af1be2371c1a3864709ae0c2c040821d1be632a46eb837b03ea1f22124c18910b61d4a112c347099908260318207862a34c209ac91514c622d4091c1230fc90376046808f09a9032e5098b33141d01fe4cf89a3134e221c556892c801f003c06580dd026a06242c584b303621764130850f1e9e01fa0f0cc471bea0d2c6fe40dd801e102c06e41c7942212f450a40dd801e102406e41b19d46083a06ec0cb0bf2003c0c480dd048a09647a3810503b1037606580dd0bb2143c00085531dc1037600780cb031203742ec826100020b8c09a824916760cec1f783e5036206be0d381af13fd06c66f98e0112de358a0cbcb3b01b1063e484846708c606c419384491405060647d887b05a60b5443440cb801e10240654135831e1d42001c4cd1356000c6c98dcd03ee32ba03bc8670f2a01dc36540b988c2234458a80b9124e1d22065c0cb0816003a08bc53b14d225a45a788b881b3245445a8a5b04b6065a065c0d9031e06440c081750002045c00783ef1676032c09a83df06d6005c70c4135844a09e458589f7142a227c4f5899111f1032e000811701b205d40c883ef1676032c09a860914b504d60d385e10e6a2992065c48d000203640c883ef022e063c0c0817505c6003c59d820703da071c09a827d01960f7c1578224826b2cec12882630269071e19d83e51c0237cc6e58f83034e1f3c0d7c323064e275a0d3c325064e271a098c62303ba18f2091c5f714b5036613d826104a2003c14080d90196000408b812309260fbc59d81350261065e48a87ef0fc9015e02b87d282630004140827b1676094405d81970262042c63841318592243c3a3813111ad065e0008281022e048c59d80bb058608942468d0f09860ab2091c00f050209ec13080d9019600041718b3b0246081c0cb84890b6a192a0cbc3e51bc206567008f8a8247048c007413587be04ae55a8279189218ac02b41238502041413d826101b2000424c83471f32168c70c4117880a003a088c71b0d721c7434585e70e3d03a6280844907ee02e61588a0880b3051c0a2895a803b1c340a486c8801f003c0e38059003a073c79a40919356378a02bca0d0fde23e2007c057080e003a03bc44908c22bdc193807711260b4449b405780020b8c02b84930912133403ecb3b0a76378a02bc00107de00741718b3b037e00ee38d86f50c561c4a00ec401001f000400780890122071c46c801d037e1d8431386370c6a18fa00ec5fb0c0218142fe89910bfd003e00785f90312007402b80410bb2143c33c867f1eca0f940cb8e7d00020b8c208848f035e17145d7822d0076069c3708d6709c629d201dc2e3037e328c3ca86cb106e112447d84771389007600785f90bb20984788867f032a1a1a007c111003a0a0413e81cf031e098c0c081750546104424a800105c600ec05c83df001e01f431082d90146240c0d781a701d220dc48486f0801f240c17181a7001e21ac33e86770cce17dc33240e98ce61674268403b88221254151800105c60cec04284a1035d0076088801d0076073c02b401d8222104424a800105c600740c780e9003e048c5ea807d1cae023c78986af022e38ca091c51b0002104424a80e902563cc42478e32803b00041518411092a00740f68e7d00ae00540208123026a01bc6268f98835f0b8c43381bf0d4a1b6436b84bd0db904d6247868482470a8c20882e307ca1a0409181a70dc236446568dcb1be61a240fb82fe82470f943408b8505c606fc65187950d76123c41b86cb138a338c4e141118002048c09a811104fa094424b81af039e240a0d7c1a70d161ae43f7871a82570b8c1b08e61078e0dcc0958364822304d40c0818f11ea073c13b851b062a0c5c0888512826b000417181230a360a0413d80bb01ca0ff428782611a5a124c78084970412071c32680a7014a02340458cc303c204d424681af05121a2c38f87130e361c5c4a68ccc8513378418a872d05121e143a387750e7a1c9449c875c8513) (ReplayFast.packedGroup 6 0x1482147c0b51a850a360e68b2e8513029c721428198a6067a13fc10f11d906460c88f6284fb06b422e427b8dc61bb419186d2831f39140c741bb844e026417181ad1a8a39740dd8e83057d09e60238bae84eb000c2e4426385da1c220dbc1270995044609f80b51ae103c60788111036d0986276813a84bb12f4670425986a60e0a124c4bf14fd090e19483251315089639b85cc841308a41814191808206420b7c09b02dd081e42f83fe83df0ce41988e0483c3038409f41b781e20ffa0dac347004506c61208556834f029410a40f18ab603c20d0c2cf0415065e0d08154832306c4397808d03dd06262a685c282ff1c0c1ac86e682c3275c512835914b504ae0b48160824702ec2cf400f827e003c09c4117808a3d8a001c00312d606dc001825f053e0a5a02bc1b500ae016a088c043084503960d78ed881a71eac53140cf85be277204ac657104d02063f6861d0fc9016637086d080af34e4149403b889211e2007c0450101000e00784930002000c01d82b5167500ee02c800105c6003c001803b095e034a01dc00100060ad404a8003056a015c02c800105c6003c067812701a612b401d889510ea22d43ce88bf03ba32743f784f3098a09741ac8e5f0b4900ee0078003056a015c26c80e50246147c17885410a860ecc146817f1dce00ec73440e5801e000c00082e300b2034c25682b5086e248448a87a911e20394490851f0a82150c262858881cb2e8c20088f881a7090c5ba40cf819e015c00182b501a618ec39e40d3819e015c001800f056a1234069863b0e4a1e0401d878281a718ec3a340cf80060acc15a8057001e1ae435587130d16123401d871680af003c00182b50002221446b825b019e015c12c40cf8002000c15a89630f6a235c4b9800f12da112c0ee84a5098612344b4405980060ad40008b3b001e016412c81db00060ad400080cf121e22bc703895a819f000c15a800f00b209640ed80010566033c06989291c0e231a069c0d31c72039435540cf910a25cc0bf88d680b3000c15a80011676000c15a8001001e0acc2468059121e22bc4ad8a3b148600ec3f04059819e01640698cc901cb096c28f82f30a82052c7188ead051e11442db40d39c721ae2067c88512e6235c28f8beb0a0e254202cc8850d5638e4457404d80b201340a5877e8127191c676404d8d9201643aa400f8126000c15a8001001e25c453888c30a762d3a007c00100060ad400781910126033c259804d0002000c15a8b3b01a5033e59d80cf0129037e0ed8c2081b3076c66d40d38126033e58a811681271224007405783b60b1a026c92912e636c4463403b9b1e1782007c003056a126400181d7001d006e200833a801f0134007803b0006074c0e6801b04fe100419d88c5149a34ea00dc51b04ea038c06f80cf1f0a006c1888d8119a5013601d8001000601340c481f1190211c415a826b03a6070471082e307de2cec0d78c431b1a36bc3d281571599013601d80930002320400182b3056a073428d827f0a1e3c0459d82e3118a11fc0888057009a3d9a02bcb3b07de0b8c0d780d8807700ec200800e8077000400182b5039a024c1f782e3001e0acc59d836104fe094402b803b01a606bc19d80d981ca33aa069c4430a36034c770812a80af000c00082b505660734049827f04c6098412883ef167611fc1a380d9067616bc0228057096a3d8a06cc3ef16760b8c0f082ad00fe015c06c81af01cb310c07f8d1881b312d418e83a500f2008a02bc057106e0362049c00300020ad404940d395520e2c211409384ea146c1718b3b06c2387203fc71b0e3a12f438f400f80060ad40078498803b007433d400f8006075c00182b500020acc0e6800f0822154c171807f040e3b8203fc09306e209fc171851b04ea034c072809316760d84669400f80060ad4159841100060734007807f01c6320476385651a7604d603a813e80ff000c15a800105c62cec03f83ff0636010c09a407f86c2146c13a8e1c801f000c0e68001056a003c2b2850f0a36154c64b400f8aa612dc5b483ef156a01fc30e8325001d063e3678ef30da502e638d861d0e2502563f98a6f125225cc55788c68127024c04a80b8826b108c55a861d04f101fe4eb8a5f0fca3db44b1407d96f20e8a021cbef11d62b92007c07f11e1000e000800f0006146c03e840716760b8c021854d026a12b42f8864107ba170c09283611a620d9c32683f0826b00040018407026a06441f78b3b08020b8c19d81af1bb90206040813e826b003c001807d0a9a09ec28784ab1a36125c000851b167617c42cb84cf04a20b8c0d38e29032e015c13d851b0a1e3c0424b8d1b09b20cec1f78ce71b1a371c6f884e509e2063c32d8dd680fb000c2038135099a0004171807c810302040458e468173134c05c420796760d820d3c8d9040e108a09ac003080e12241f7800f08020d1c698865f0ca618ac32e4003801e000c14440b980c20b8c32f86230c7a198c3308b3b0bcd01fe49e88950f922abc4ed4077863e04fa001c30f000602e4256800f004201fc000822503da01dc249849707de1234171851b190204d40c781a7064e2f8c14383150735069e5068a07098628520c7cdf51b9a0c9c07440b9801e000c03f8493092e0fbc246830f0171060669089288173320409a81a70c2e024630e8a6480ff123412440778002))) (q (q (ReplayFast.packedGroup 6 0x30ac0168d4d1a0a02ec045827100a615a47618f4b000603d2138c0171b4a009c1888e0f1b5103d650e881680330414564401780120124187833d0b5e03d400c80171d62121c32540f581ea002402485af08d22e345c78d0681eb002402485af061e008c2bd80f51a66022c0138b8d171e21746158d0508a205940b3851282cb15bc0458e551aed03d600480490b5e017c05a857b061e0cf425880f5026e122475740f5809216bc187833d0962000c571400982ca36a40048403080a09c2004c40502ca36a41fe8da506220fcc04580271b7630ac0168dc10ad215ac76185550656002407a8d048623009c1a582d990ba30aa138c3fd1b4a022c1bf8c910c9a30ac1a586da82cb009c5c68b8f076e1ca20aac1f103ea07e46cd81651aed029620080ea8117353407d8027011630ac68280fd1b763362045c04f0f7501a600180ea804f01a40138da91b56022621c8d4c80d3009c6d48dab0756022464880a11b3e01a40138da9015e178a034c069004e36a41ec8d1709b20b646d64089804e36a46d583ab00d23b8c2c485e308260f541bb837b1c56369a034c0271b52023c034859b08fe12dc2e28dab014a027c6508d9f19220554057857480d3009c6d4808f01122e345c78dad075a36ac1888da51c220c3c23d84711c3a3414034808b1b3e02846488d4d0f7610e41108cd907fa01246838f6701de049c2604221825e0c846ec408b9b5636b40138da90116023404484db044232440228d2b05d61e446d14221804e36a46d684db1b560eb43c88da3044209c46cd4069804e36a41d680a5013e367c64880691a990c466d580271b520eb41a58c2b014a027c6cf8c911a9a136c1bf8155087215f2034cf5d007e05541bb837b1b4e0c44034833d07fa33620aac06d039e35da034c55700d211b46bb40278146029c6488c2b0ab605540138da70b1636aa013c0271d1e36b22c5c7a70ad1156e05387ba8aaf0cfc3cc837715723362013c0a71856028c64880271b561eec55844b7985636a41a58e111b49128637581490cd9079622581e48633123c4f841eb83d6026c49141b1891e125c3bc84cd036104f609e81db16c10ac625b8a7484c7098c30342a785a6128210bc0ff032d06a6259850d0a1e14a42448493031a13342ad8185024a06a40ddc21503aa074c15f41858a1e06c42ab82e303763c32018c51700f600c470582b10a1a35ac0c6855a80630a9c29585a103a202d402f807b0a2e085c0c2832f0062374418c8b430bd9085e71082170a56145c54e45659686392221fc53d087d0f1e2a98c6a84b7096c48d420b9e4a05d4178820b045a076c70d436596ca1682153c18d1dbd096e5348565012225a416982810f0602443cb896881270c9c53e40919236024453384930125024626c8090812729940498a0714aa18ac4d640938126024604888b90caa29a2049c09104b6153c12384af1046024c1de8365054e290a1b2c5191c2a049478a8d450aad024e12d84af048e153c04888b918d629a416b82a71486103c0498f55078e025c15f84e906c10a9e04888b904b629a416b851f10462fac515425b8fd2024445c8a651236096c3f782d714d1024615387e912360d9404882a110ae095413780bb0272042c51a8a64854f246c1b280910542215c12a824118060a9c08582cf059102462b28091033e246a14ec2a50bb902462c58a4301760a747428a0707fe0c6c04889d90b2e019468e89ac8b2f02ec09f8364812302ec14e8e85140e0ffc18d8333012229522c5c0bb053a3a142008a0686cb000c42b891b04aa1e0c1378365017e101438b4571963a12922b2c00310ad156e28b846f0a5a144a2a6c4890999148e00180d68a430ff46a1450180263992278cca30c9d0cb6196879289d7362c6ea81f9194d0e964db83a511ca102c36c8001102a13ac0cf43a5880e266420586d91262052c1d282f287f70b3c3bc43a591ca12544d189b905a624c4000881508161b6420189870186246455083fb131e1f041d288d089d7030c201898689cb1ce44d644d7817e051c72044d58e623c943a344d3937624cc16988e68333368440041858332061401141b98a2206e46ce44d192f61e72267c02900a1132e4d689bb098626ca264c13f027602d471b426381f61d3c131814712ad12de361814718de256208bc04b022d12ae02e80630741128625e84fd0a8a106443b4479897634a2231cb61084d11660bc8458843f05e410f445980061fe2221c68b03ba1ae220ec0111f21044e046811287ef335461180ff19fd0fc61dc84d4818f031c58843df9d161a2a1e3c05b15923c62098c1310cbd0ea6750871c825304a469781291156332a1d2c5291ddd0e0e2348d108527152c149408381061a2a1b9c5510a820b3c2228ed10782220a041c6e701d6318c0418d510cf50dc65378d3519b629a2103c469040d0cde19783371a550dae25f8a5c86cf1e140628a0c86cb281c0628782865b1f4c0628724863b12f453f41e58c3a0794251407d80fa0f9217fc725017e1a2a16fcc51102d0a5e133829685a31f8434581470e490b1e07088ef07fd0b0e1338f58832b06545258f3d136d0ad61e98a208567215406b406180c2017410842b18a1e142c70541e180ea078204bc0970132135a157c90901ad0ab60308732851f01ec2d0828f02750a7e743830085130a2402d42938482) (ReplayFast.packedGroup 6 0xffc62280e68093074c0e682ad05560a94021825f04a2012424683ff01761cb401cc25b04de00e2024c40109320d1c69581e1063a065400e84408087099c132804300920174094c30f0045012e025825c822f096c0c087b1029d012e4b18a3b13ae31fc5e040498802010c20183fd027e09941338d650846097c43f804902ea13540e6800a80930c6c7b1823d096a0dfc09440438636099c1328511164a100403c80490096011408b823d08060dfc09f8043084621fc094c19502521d743bf878702ca15b203cc4b500f20cd40238f62863b292452789d314960c744cd42fb84ca099c0da41b985fa154a0d3c64d034e016a026c2fb03710076026801c85870a941614105820a000c1fe80ea820b0aac00f8799020a145c15f838287772bac576853487233c941ac438f811a3dba1c6c3d316d90b360ed82cc86830cec1a080450acd0986130820c86ff0e4c1f2437d8c1615021bdc00310c10de625086be86e7290451f435986b21ad435c840305be20dc3594359892a1ae215ec00305790d0e15482be867b3a6c195c49504b90b7e36b86db0dba0b7c2a582b9091e125c36a83a50a3a17a216fc6dd0db60b7c28e8ef485bf1b7435e82df074a12f42a082d30d610c8624b83a485bf125c36d42db83523dd20f2c00102fd015e2948564807b00f402b412385b6097424a81230926100447389bb131209541d2826b04de0b7c244825b09ca147467e83731265048e24983a51376239c4d98255097a0c843ac8b13062209bc4c4812303c90c8624983a5136626ec25e88e709ba065401884890f860c66436825a86231e5c49942db84ba1254447425d934a125c12e892d0002203c46f825504de09744968001101e269416d898301863b6a16dc4031349097612e88de85b3094c5a786590b7638bc157c3b31dd909c615284f484bb0e944d289a705a6268425e848f1c9a267a11bc847046b09c406b8235046e20fc2258849097a34a430e84b504ba206a138c497108908d611a8271108a035c4208237107e338c3c74271891e211a11bc495108d08d624b8846844339d426e837908c10796152848907ca065460641ab921e12540d541038206168418d80bb0b6506ae487890b11ba123c486840318da009a0cdc33b1a010326064879c832702fc3bf41898c9a04ea0bfc69d08061a3c0c4817f0d29062624a869c82ff20dc34841658f0a1dd41ac875c82ab05fc38d41538006205a0a7c0d70986218a09ec45508dd00e64108863007220ea097c5d1046903d63738e4f0cf503563d487f305a61ed2064c4591169030625e81e4816713b4108408b98c6176a035c64d099101a628b819280a70b3c63440399826035a019c07b027a3b7a013c9f7006624fc24b848f092a009c4f7403393ee0c641768039006627d201cc49713ed00ce49f88f319fa27e2013c9f113f227d401987cd004e27da019c0031d362092013c9f1097e147459f8778803332c415740098012369c6d583af1d96006200dc3b700362b14185401b872e08dc2df40099a9a006c648800919b204bc02983b50116009c00c8d050b2608842bb843700660f9a00dc069071a36a46a68dab08720eac059839106ee006c6d2808b004e2e345c7815305da01ac2b485e31b820f5c61584d90072193420b840b05b501a66a680691b52006c6d2808b1b5610e4059814f024e0f146158dc100d615a2059c06b0b5101a60138b8d076a0c547158e9d00d20c2a044c4130fed01ae761801880d32a140c4405380d236a40048cd91a9a3414029802f00d501a66d48da5011606ac0348c2a810f12342e2406b86f637641e4806a80d3002466c802f0116341400c80ad0b2615dc72c858d00d603246d2837707e600fc2eb40538036369a00cc00919b2022c00c401b9b560eec2e2802700a638ac20980691b52201c1f38487003501a60048cd901160eac68280890861014e1bb838f192234140048cd901163dec2c9857715723532019c00919b20ddc1c68ab9192100667bd8d04802f000c07340098012005c204840100d1005e00484370116009c0938d4d0032369400b8da9029e16b476e8dc105b1005e00b8c910012009c5c68b8f050e0edc1f48397155100660138033003230aa019cd4d001210dc0458127029e15641fe85b102c9005e00480171b4a00cc699805f016a0c3c3cc819b08121482019c0651691005e004802710ba00cc0938437011630ac0d58da91a9a053c04385ab0aee01ac1bb874102aa367a004cd4d00a6005c6d280090166030418882711b52122c037840b1f01030604580b30182000406a840b00a50356346866a818302cc0298009081603aa059c02710ba30ac02980171b4a022c09380b31b5203040d58c9081830c440938027171e010409b80d5074a03040458c2b1b8215a42b78559029e0f2c77140b380a6009c5c780b31c1e035630f83428167005c6d286a1185600b4093808b171a2e3c09b8c91016601ac2bc8edd1cb60a1c13840b3804e0ddc1be8c8f02263b346d34053802e3694004808b171a2e3c20881051a9a30ac682802d01ea136419580530ad215cc761855d1d223e1c19080b31a6636a406a833d024e04dc1628c911b3e0554578433d9312205c594875881ab035400089331336254c3ac432b81ea005c6d28b8d171e0c441438da8864316046d540f5802e36940048411020a)) (q (ReplayFast.packedGroup 6 0xfa40108842822b04e4085871b000605fc3458a350d71010e05980990d92000c0bf80431dca1a2c09481150e2504a604c86c90166154428b835d0962170c28687030b2a11bc37a831b1511045e1a9831b0431045665e8358816705d4058c003072205fa057c4930e261b9c246825b15ee0b7a021c0030086000c2008c6281570554308809a8133026438f409f9c7a39d204cc0990d71026e244825a8133000c0bf80990f2e19ea04cc2d300060a040bf409183fa315c253406790421cc4033879280bf0e6409d813f016a148202bcbb104b90136061802680970b747834049897e0df2021c17f033e0d6201fc123102d00be00b8043005e008c2008405003900be01f8c83005e07c40248d5d009635640558575015e357a025c30f1791012620083e50a322d34143402f802e008c2008405057a007401f840103e22e1467d8d5f199e02b46ad83af005e0c2c05389031d2500be6ad8ccf190600bc0ae8d5c807f005c01f8043880a0af201fc4010046005c20283c5007e00741f7866901460c2a01fc05d1c7e175402281288047008c09c840100460b1c01f80e301a202ec201801700920b8c025804d096a12cc1aa84991e6e09440ca804304de035c604886280930124026853104820c0a026c03f00460b1c07180d1002e015c02f82410099017e1aa8ad480af00fc02583fd0806005c1aa8098809b005c28c8af504d2059c78d404987fa10042028023058e012401f80e30806005c28c82bd1676377461b804d06963784319830b076e1a0c5988dd0809b0b7c49989bb13361834447404980b6027c09d403f8046101420083fd0c66062421a83630a52049c714849b06ea15fc6e881150616169c23a814306bd008e201803f01c604dc06880e100be101400b8519009a008c2388ad500ae3bec15f8af504d2059c0b98c45042612cc1f78e3b080202440248241170a328c04d893d13c20b644104057802e00fc09b804d0046015c17180b116762f42058c05f007e03840688ad501c604dc00b851915ea09a40b3875680af0bf463980b28047008c02f805701310246200804d004600fc09b80d1002e1a4c1f280911c92183c63584ed037102661118498812302a41f284b500f9015e1fe803e809b101400b82bd007e04dc1208de5080a005c15e803f026e090427683030a620a32011c245007e12bc09b80d1009a0844048801705c2015c2028547057a14ac17080e101a2017c01180e30216146404c409b910a1aac0a588ae8133076c7548e79167617ac08b8de280af13e402b81248123208c2a782471df901e602d809f027d00fe1ff830f007e0ffc2018401080a168409a833f092606341f284b3034e0654244809100c20b7c38f870d056a1c72030c09507ed00fe00b8061002e100c20282bd05c62cec5e880790b4200fa03cc403080230cc739403f802e0b8c2018405057a0ffc09381f1067e05b401f8c9f0c3617d2030c403080a0af420083ff0636334409f80650c9a240c16f86e71a3a1c32026cf6b0429010e4398860807322d451d8a2514c6264448a40178086100c00b8039009a1264025c54f0d3100e602581cd0a3200e4021804b002e101401e8af5062e04aa01ec03d057d0136295829c802f012c0c5804b002e06b403c4017809a005c25a80390a323cdc2558061058a100447e40178072146402685eb00961014021833f07fe026440e88cf002d026601c8401035a101420180d105860a6c167809a80f3073414b404d8096073c0e682be8097101403c804d0086012c29683ff03760a0c04c8813024a089c0c2848d1b71026629681f105da090410782151e8e193420d841508663894160404b80f2013402180390a3217ac04c8531096a0ffc19f80450096090413882dd030d012e02683ff0072010c18d8af5088e100420184610095026603c803915ea11f428c85eb009a010c2018b270132084c107824102ca05b405882cf0f3505b678283fe82cb00e457a847d0a320ffc19a8ad703a60a5a058c40101370074179895b12662e1c49e409980f200e457a847d0a3220ac6a7829a80f300e40268043080612642578245041e08543268079057e0ffc1528813024a349c0c240798a322bd40b9845d06260ffa026c5190072010c026852d080638742578498809b01e402180390a3202c457a8165009a05b413e404d82ca02c4026803915ea010c22e85191c39013601c829b01622bd40b2851908b605cc1a4820f0136026402682e682cb00e4058831715e902c60d383fd0506105421a8375006e059401083071ec63d241b185830162164c29b815702b2106c7a3842e82cb059415f85290c9238a40928f2705222a64219416586ea0afc294828308e238a409282911e5e106c1b181571175044e5478dd11c420ed427b8c0a80f3004c0208f62808706a4200804308062a041528c32808706a42598403031a010c19c840109262a041ff8041165e154a021c03903522bd422a84b3031a2c9c7028295052e2a040de818d08ae353c71640398a22010c63d84030071012633481130dc900e602183ff080a00e405d825f04ca099c0218079170a0124200825104f201041228c4d194609bc41040398176097c1328267008601e412880e7119e1cb40da803880f312d46db8079080a0ffc01180e7062a3742024c04304ce099412f850f0a320aac0e6804900f2) (ReplayFast.packedGroup 6 0x24ba0fbc033064206ec0fb8033091e1ef467e87a283ef2fdc0bc8f25097a238a0ddc52d00663a9425a83a503ee06ec4bc8997091e26bc60c41bb842612d44bf80330806102c0dd82de8427112c019852d1d4a0e9425a8213091e11dc4bb4213806614b475283a5041312f40ffc44b044106ee4c5824314f906d629881b500660ae42ee41b5837600040da80d683ef101c01941b583ca09740da81bb11162e9c3df41f583ca09720f0c48f006506ee0f081ba83d3125c01941e183c200cc00085310572079412e8819175617743e241e5892a00ca0f0c033065606d40f080010066123c44488110a3e2eac2e383fb0f79078629880330a3a0ae42f441b58a620a74019849504ba06ec0da848f15b60aa4298837d0a3a26a43de8e8911c106ee1908032836b00cc19580011032054e4da8bab0f89046e08d823681b319346dd813e819b0b4c14040338066054a01fcaad05b100ce01f87590066239c269828080af16541998f09030500fe47389bb062200ce000881700661d640da87c3019a262402b845f018a287401f888e819b03640da87c30002205c01987590376097401f888f143a28a42dd80bb008605d4066840f12fa06546c38614807f0004141803e8377000440b81b519661f0a0dac1b5136506e650e80bf032506d6019875901b20e94000881711ce2d144c489bb097a3a0400b888e83271014021403391ce03641d28001102e00cc3e18193136606b6436809a8327064c3e140339366000440b825501b20e940d6826f1e4a02ec0ba803303660fbc1528023026906ce2448c5501bf037c12d41ad8002205c4738551136606b4029829d0f85014e12a80530fdd06b64d988e701b20e9444789bb0317147c16b85c681b3062c3e1800301b2205a0c5c0030316205a0c9ccbd04b9062e249825d02f23bfa06cc9b311ce12bc7928175048a1234107825b099603620c4c36704dd061e0c98236830324540bc87fe81430e7c0508c8b19310446088813a82f72ee41a04173843a08220b6c43f09b9059e15c858e82bb25140ae848f128105961d58f4c82bb251c495815d128612fc0b28407128905960ae81371285057624b894482ab3a641424069835201a201ec50f007a2dc20a1c4b11b2904de3178026826b0f9419d819501ca379a099c8db035504ae4ed87c903ba23c2094c9030212010a08dcc27103d045e20581e4822b1ebc64687d681eb1f6441a40f1892a1bea05cc495144502ce247883481632c4c4f540af932628dc2058a370e0a100c24a8a27000620f404989ec815702ac0fb81f9174902ae5b381f516d502861cf869703ee35fa04fc52f0606170204cc47f093102367bf85691d863764689408b93c627ac2a582b9091e279474d85dd0f95021603780a7123901fe200837b142201fc06184090085020e50e88c280ff000443089251b9215443308401142221f451984231a7a10941da810b025237da021c02100fe1c7402183a90e36302438f407f815e010e021871b01321b2438f807f0a9e020c389848704b6113c26182db08861292041c00302fe010c04c86c900fe0d6412a871b0896020c5f48bc70d1605d41238e2081071c6c001817f00860264364807f06b2095433d81ff0d163c94411824702ea1c0c166820480ff1c6c001817f0e3a01fc04187131756137430e8e750d160f0408b40838e3a1c6c010870d0086000c0bf859f01760b7c139823302ea319c12d4043800603c4041871b08860d64001817f00860d4c37a87b10216109c3818419083d020e04c86c90086020c018815518aa076c0454083810601ec021835307860c6c05c40838042020c38e871303e2026402186f50e36000c0bf86e707520554194808501171ae402183530006118c0bf40858896049c24f8465070e05ec76984e081071c4c04c86c9048e010c1a986f50e362e4c373807b1c4206cc1e140438106076c38d80850e3a124c02140858106076c38d84f31842026c389408381321b2404186f5004202140ba885301161c4c1208205041a1b9c1d480651a49022e04c86c918aa020a042c083010a026462a86c8810b026436480830e26090438d86f5000605fc56f86e704e6183c63140838e36110c38d800301620f7c254844f0135010e27987128043000c05980430156027c0aa80210d1603d42008c6301d6020c045808d011e021405089cf0026337c66b81e903e63372010c043013e055438186e7015619ec05980990d92045408d8713004212bc38e838105bd00867338ae906b2043c1b18b35078a0dbc010823a823712cc0348d550a1a11cc59281a6822b02ac00180f182fe318c0cf86b8813f02ac02180990d92000c294809f0e3a124c07883df1046317463180eb0676039457940f1813e1c742498713000602ac02186e70e362b7c07886f4813f1c7c294871b01321b242a884bd022a2a0404f8712822b316c055804301ea1a2c373867b000605fc29281330dea02ec1ff831b0d360b7a055c04301321b242a881150156388c08d836d000605fc345871b01321b24301835904aa1fbc094c2cf02be0c0a055c11509261c7402180ab0e350456200811501761c4c02186e70dea0ca409480990d92010c001811516ba108c5c58dc882530fe438141158e36010c3738139021604543db80230dea04a421087028253026436480430166108c6e4836d1716)))) (q (q (q (ReplayFast.packedGroup 6 0xb406384e715622be2063c0490a2a146420880fb015600140368f7f0ad23b747618f7b09ce027c59140878a2a14645a8808707ba104407d8107162e078c5794087810e0ebc5c28bec810f2d4458b810114f207345bb4049815601b40028b1f16b604042738c0700922fcc0168ebd0762021c5fd40498a2e146419d8389072a2fec0248aca807701b405580c7005a00145ed84e700762f7a063c0ab000e145c29785190a662c445db8bd30d460c3c19d8bb915863e141bb8b6f077607e410b40ab954601b400285170a2a146405583dd0676039454b40ab94f6145428c8411152203ec002810714ee3dec76484e7154e027e1d98e7e80db027c0368a7a813f001c002852f0a6613ec0368b1b0066166c1a58b1680db14642998007000a12342e2852f09f6166c1cd85170a2a039400380050a5e14cc27d84c7002a007c2cd8bf1152e2fcc1d58aa50a32146c07d80ff01da2bca002c03300da3a5c002806d153e145c28a849908fe2a9c1d68471013e2a1c7768a8280db027c00285170a2a01b45cc849908e22f5c0e68b7b1636194475585691caa04045ab406d8156027c28b8519069601b45ca833b0d4616c42cd8377156e2d8c5d084db11d101b61a5806d039a048a036c0ab0696145c28a8519093201b45bb830f0d46166c7c28ab317062c0c56e83ad138101b6238834b0ca216e47558e770aee15a472a806d08fe2fd41d68f4c80db145c28c833b06ee01b407d85190a36145c41486a301ee03fc55540ab813e001400385170a2a14645e28a8d171202ac2b48eab00660d2c5df85b109321dec5b540ab800e177c5df85170a320c3c3518f8515ce133c07f8b0c813f120c0a9402b800e02ac55f8ab303e62aea002c5170a2a126401580f3013e031c00384711f32001c0e0800516d62d1c5e588c1161900160028b3d17062d8c58183b31cfe3bac0808598800b04241d983af17422ffc0028e9d159d04260848eed168104267768ec1160d00ae01582290f4103ce04f80c70a2e14545ed8b7f16b612640e08471173a194475585691caa040458f402b8056027e0638a83000e2a340a98471013e2a1c0028eed14e63a7454d83af1545027e0e08a908057069c0a98471018e001c04f802b086e3e64003852f0606142c0e0829b0b8203ec0a680f31caa15a42b78eab0ab219445a082ef172103ce0038bbb168e2e240798b0c8057145428c83e50822384c1bb810903820534707802b000e028c02885690ad63b0c7558577038e3dec58641c78ca201b455b409f8176001c28584831f320a6c0a6809e834f054c0638b7309062d8c581820302022cf20ccc1c71419054e28b85150931053607d810714ee2b84577820315a5031e0e680c702472f4c28c85b0818f2a44016809915222f7c5ed803b876600ec75e40998a2e145404c40a99252249425e8920807706645884007837a048c0ea8007007603ec15b81e08077075456384370392074c5b78a9100762d2c09380c6807714bc28a85190a66146c0758152800f048c24681a70a2a072c0e980070152053401d41e1839211c4548800916de39542b48eab0ca1001e09181bd03a6072c0d3847117ae00240f08bcf08fe2f7c58883ad000d078612785ee8397072c09181a703c2074c0ea81e50a2a2c445488b4b0202010a0f2c0330a2e1464204869302122f5c1a38a9106963e145e941e184720ba20e5c1d3034e145401d41a78246142c0d341bb8a5e11120d3c1d31eb1048e28a8517024612620ccca9102022d2a0b1c163098612ec530416594a20c34529416386d62962091c1d50245054e63183ba8247074c28b85190a662a4427b8bd700660d2c5e9833b02c61a8c1d0404987622a5201dcb3b179d00ce0fb8033009200ec0f0898513ce102c16f40498066000c01d848f102100ee024803b034e14742388033092e1de44d58b3e807711c40f483a51356048c0ed8cdb0076069c4458aad125d048e024847113560e940a98033092a09742f08b9b09bd00ee0d381e9074a00ec4978cfd11c500ee0cc847103d226ac1d28283034e147429f81230076242451082c11cee05920ccc47103d226ac00181a70a3a06642a041b587ca37ba0d3c0490066069c0da82df036200cc28a81530a96170c0578001103213e40f241b5852600ca0d3c1a7081600ca0d3c935009206ec0da815305be07d4171876917a20d840e58765034d07d602481bb1122000c40c8253126a26d40a980330a9226740fa8547074a308413681db02ea2e5c17a41f58066054c28a85c309f202bc0f2c919131506d60f281b504b907960f28003103107964da803309220e9423889ab099a06ec448875b089e094c50e84a5162602ec05f81db13160b7c308859f081a0d4c4bf83e5133a0aec1e88dea83770a0c0018819024606d64da804902a600cc24b8479074901260f2825d009206d474d87c4836b09740198497036a0e92024c049000620643c58033092e2fe41d24049806606ec2a5800103ea206428e82b9092e01241d241f7880600ca0fac1bb0066059c1d281f50f8a12fc28e84dd0a7e37e426f41f5867a00ca0ddc7ad03ca09740018e9b100106d6224847682a700cc29681b51d4a0e9425981530006206406b84bd096a20340ff825c836b06d40a9800310021fec3c5881905a607a435b83a482a707d40dd8153037606d40fb87ad1756) (ReplayFast.packedGroup 6 0x49c52f8137095e091c0b483bd02c22f0c5aa812f02a1014e4b18f2b00a5068e28785611751014e4b180030fca213c52d80531229062e52d818b1e5622d20cdcd7b1e49003e00781b70e26258c4eb8c7f0065003e0078a63116a10dc79f8c5b0071003e4eb81b10e26066c0d182a50b1e0ffc00781a714bd06de3f281b112c622d4001884f1b1e3c920d8c2a1109e0aac0cf80bb027e0c7c09441af880227fa0d3c42306a615b418d83ff034702ec071819f109d066e4ff800313ce213a0bdc84f02db067c48a4169895e048a0b3c003109d054e45f892105ae29ba079c0f31b3105363148c190ac62ff2002c0051e41006e002801a826f001462e4123800a170a08ac0051e3904260028cd2820f00147054103800a344207fc0051a0d03de0028e1481eb001416240f3800a068a063c005050d02be0028e1e813300140b44093800a14d2045c0050a250146028827280db218c53187f3175629ba028ca1d0191012606b884f1a6e13ca01dc005177a09d2014c0050aa212d42d08e0b00f607446a48f2f038a3d8a003c0290092001c01d404980da01241bb80290066100c04983cd00a20f94045845f064a066a045c02908060124019808b064612544f1408b80a200a4201804906ee0ae4045409380da00a42018093009200040198237189e009a049c0290816024c01484030dd1024e036804906ee00a401983f30646024c15c82a30117125419d808a8127102c014408b80da01241bb803307ca379c1e683cf14310126014840701e6014404c80290816012407a80ae809300a424784950816031c1678049015e00a424a808b03623bba024c093114e012445240c78052024c0198779015e03d404588a3106e225a045c001018e326c04540f580661c0437c8c350dfd02660798029006626f441b809881e7100c01440c78126031c3fa4099892a272a007c33b1c7e0ff400740938052000c24784950126287c41a8901013203d47924099813200a4154854b0bb9024e057802901320aa424b84950a96000c0498a231072177474d87da8127000c01484950806102c2038033012620cc47f89e318b21bea04cc007005200ee24b894f0132252c019840700762522078c331067234aa003c003000d02ce09d82cb0421001e00380290166001c0148497107202bc58a800705a61ff2063c78d01ae17dc3fe40ab897a035a049c4bf0c2e0c9c09b40078052102c0498cb3005201b40788c7d015601b406380070046024c0788027018629f4139832902ea040c4e440f1818e001c01180af00a203c44c089e881e3279c05540c780da0bb408a87d7005200cc57e84970fb502c6169820a815702bc00380cd06b1024e04980af000e033447f4099891e00a2049c495005101b6203802880a3125c014c051005227340368a25000e02641948092813301b4512861d145d024e01189ea80db124c51980af005200b44e64029805228cc0498907000e01b43ee8365013101b603689068053001c0148a25006202ac19780af09620c6c51784bd0fba136448381dd0162122426682e503d62ed2058c033000a12f40588e1512a20b4c3f780b989fe1502055c0af145e12f40038029144a00c43ee80ab088e244448340ab920e00a451284b108de05d405540b194360f4c1a64049962a02ba014c0af000e00a402440ab80063c9441d409f888e118204cc003107500a60608a2e80430f3c01940078042102400340218052001c01080f10052001c010840d00521ba4337800302fe2c04043c327006500a604c8029000620ec07d8087000606dc014850513d502662008006810f1dd4014c407000f001c24b8028800f001c4a88907000620ec0438774805302640148905000e253c3b981491a8202ba014c029000e25440038003005223343a5880304aa2c4c201815c8053026404f8745015e0b4c0148774813f052405782f300660f4c0b64099800608dc00381ab12921dac043c797015d00a63b884bd0a821474247876e800f001c0288029000620ec3ba890704aa005c058405180a228cc48380870127124c51240878fba01b60018cbd107501463ee8003107601445128a2f0912096c436890680a305e479289068053001c01488a90eea000c0dc883a8093000c41d8cb30fb900a60038003005220ea01dc2b5015d00b60198249013500a63ba88a9165627aa003c407081600cc0018403000e08d43b5802716020c9c50b4007880600cc0018029000e1c9c0a38afd02ce20e2003c033005a1d7c0498006805b00cc0a3802d02ce0e3405c402d80662bf40b3809313d100a605784030066123c15186fd056a1c02003c4950ed90016003800500660f04027834e800f00a400280070a2e14bc28a853309f612640eb81c3039e11c40148b6f17be2f6c15780088057009c3388236805300a40eb8004805300a400285170a3214cc019802b17ae166c23f8bd30b8a0e6c5ed822508722d2a015c0a7077218b2014c09909ce06ea002c5190a2e00b401d851500da001419d83dd061e2ee41ca85af0026001c0bd8a8b03da00ac0558029082203ec1bb8051032e15a45558ac101ed00b6036803b009202ac0028087005a00cc28b85150a320f740d7402d800a01b401d80490a2a146420880fb020e00b457f8ad909ce3dec5af8ec9013d00b601d85150a32104408380fb015600140368049010e)) (q (ReplayFast.packedGroup 6 0x3a055c0ab02c605e407a410f847e000c2038551021e3d7a090c18b04dd043e0088625033e18f207bc7d30f2631643d4407188020934203853b099a096c126822d0006101c00884df14e201fc72680eb059e074c590403582f609ea008c407080200440018c631e8600d4014814500e2124c0078c9d0006053c08740358022000c01a80f7002203143a384010006318c7a1832d005201c448b825b197a06da07bc863018a1e2201ac4010022000c6318f43105e1d9c01a822d11f2048409680f682430044001840118c63d0c1968a35005103de196807103f900d6001840100223c0c6314011817604fc00d8551088a028c0088139024203dc1cb8407063e00d4092812903a6066a092c2a50251048608581211cf604940a08f5305ba13a40d187a1045503d6014816303f602a2008c0bb0272006c09f8b371a8e056c00881e901ea3a3409241e9966e02ec09f801b16fa0c7c0ad8d81018d07966528dd303f2362207ecd1301fa35720f1c137005d078615e83fd0251074626887f28337063c7a8887883131e4c17f81888293208465987c8828b02ac0cd40b3815632fa025c06900962084033880b0f261cc40a2861508022084059882e828b154462f404b80ce202c2a886250c862df422283c107b605143fc804b029208b4738414989c621820a2c8630a3e02ac2a0406780d21e4c03388610d6e218c16987fe80cf01a40a48493001e05140338821034e0e1c1e08b36828b05240e8886103c21cc40a2840902fd07860348abd0f2507465be81498ffe1cc411b81491a82218a019c34d0065072e1a8803283930d2c01941c787a600ca0e2c4131c8d001e1b48006837714a400341b3892a06ca0c7c01b0c3105ee22f818e80d31ffc01488630376218409b8069098a202c16981f11cd20bc2034c1bb10c204dc4058069001e218c0bd80070ffe00a416985411cea13fc2a284191b0505ee01481bb10c204dc4058069001e218c3ff82d31cea15041a984ff02f60b220ddc03310c613640558069001e00a473a835314fe1874604882106360f0410c406989262184244806910c600a412d88210376301421141bb9826001a0d4c5bd1bbd024e2a9809280d3218c0d48069101600c42048731008631943ff41a98926218401481a90366202a0d4c49303520bb42a9835c837332ac01941b5815607c40cdcd37005206d40148d370912066a0dbc489001d06d60558cdb04b506c6152858e835f32dc00741a7864a00ca0cdcc9d001d062e12a825310e906263c98a1d0f39061641081790f9105ee085842682d30f3401941678926003a0b2c61d0051054e4848028826f34542a784af026e124c0078247095e12e46f68028826f0614049411d823a001a087c48d04b500a609b810f0046043c014896d14de1e1449082d31c6a1004524410f941a043c00180d706ce141209bc7ed124200a44b68a6f05a60bc4001819b01ad043e2918a6f005225b449082d302cd041e659800e8053248409b800702a6000406b8165021e04dc0b2854f0066001c0a980290d32041c6438a0c821f1e1408788c91bed0596490800101ae09540b48165149210040c4416582d2248409b816482d329ac019813702a629bc00d8a49167232aa09bc17b026e000c0b480d6826f248409b800102a60d9406b413782a604dc535817b00362924506892113b60f4400180d703160194059838683172d9409f417b82a6248453780170a0e22fa0a9c00301ae1fb40a9800f02f22c220a9c49314d605ec0a9818b14dd05ee2498a6b14de05ec167818b962a026a0bdcc69092629245378a6b0912096c0b6c2b5006505a61b3819f1241059e140892082cb001c53787850006035c13f84d7032628320b1c7f10fda12f43f94161849a14ec244824d0332057e05f800e8157218c055886082a306540da413d89620cbc09e414d88020ccc25885c5068a3e341f6412f9afa001a091c16302c904461e88587029903ce213800681d3048c00340d38846001a05fc837006502ce191803280e30cb40748d37018a08041b3403981ae1e4c3ff81ad10c100a6014852b03ae1772014c2bf0a52212c294852b0a5a07c4176811105ee01ec2198f27090200a426c83bd0ba60ebc239402985da39b41d38e6a803701a40118f291e86090443c82b90aa20a740018029067601ac072843501e609840388075000601ac19d82b901ca10d400d8dc8801f00e40d7803901a602cc4b1800f000e059c2048919008502ce3c08167025e100401cca3b01a6258c53180b3001e3584019803908760a941e9858f14bd02ce0b380b3017e010a097c915168a27fa059c91502ce09540598a631ac200cc51d80d312c632ac6628a5e816702cc3c08405025d034e0b382ed01a624541408a630f2e1e0205fc781017e05b2097cb1313fd02ce0078003109e24540698280801f000c0074053895a153c049400f8166003c05987e505da014c53188b50006213c1298a5b09de2452059c12f000602ca097c0010b4202ec0bd40b3909e275c0a88915025e28ec09b8a5f04820adc17e8c73059e37dc059810b00ca096421341518086213c01189ff018605b209bc54f02d1003e48a8a3b0fca213c32e8255001e04dc52d87ef059e0a9432282fd1a7a057a09bc8b5109e09543f28a6309de296a097c915025e062c531412f85da00a40f88551086e) (ReplayFast.packedGroup 6 0x3aec15e8b3b05c6361427b84e71b9e07646f1848d02d6096c6de81f30cb6024c02a4051882a13dc0408d9706c1007e201801703c6003c00f81a70291011e20280030806005c030804b008e014c04a813700a102562018017001e004c03bc043031205e403b40518806005c00780130052187418d83ff017601740c48051016633ca02ec12100d1014e0a9800e808f100c02e8003002e008c0308013008e010c02981d71852352c0808d0280a71614040809917ce0254029855e8133003c728805b08ea00a4029812d19e50256176800f17ce070402981d31b66376c3288f1f0b9e025411840818192003c0e8817903020b5c431404780ba01840018403002e003c0098bd91b12011c011805319e602046f0809503a102067378dc30052302469a4047808e02ec201800300c2012c0098080812b05e40da40818086048403bc23716da1cc2038c31b02c901860098403057a01c202ec003007300e405d804680932f9411b4047802e100c1ff831b0083059400740398066005c2018147001d007e2468110802f100c00b84010b3e124c0ca83e500260ffc202846d0086007c03c82bd00460be432681d503ca35743f0814b0f69007e2018017080a010c200859f092606541f2801f004601dc030401f802e1014201801f0802167c24983e5032a075c0308042803f100c00b840500860ffc23684010b3e124c0ca83e505f219340ea8d5d160a079416840178926101400b801f093a11ac0e781cd057e022a00fc039066612c47628405002e011c69f8289039a0afc00f80408073100c0248401032a0f9401c80d101c6005c009808100ba2f6423581831d52022a040c1cd002d012623680168073005c0248bad080a100c05d801308020f940ca8079000200e2024c18d002f124c00b84b10666319c09e8db4802f100420180490026005c1f28195080a01e615e801d1ab901c61718b3b1bc1012620180490325015e0ed8128809303ec20180130002005c28080bb0072234c259819080732c140908038802f038c05d84030046004c014848904b6113c0908016803f004c22980ff013209dc134401780521e4c3ff814f1221004e0248495080a01240098333003e005c02582a5036201c40d281951b862f6409881ef08d2040a009c0490026010c00f81b109120a9402b800307fe039c14b81c30a9a14ec0be4057803e005c152805700e315840b881ec80af007c15280490926100400b80130a9a122429d8dc502a204c469f8041829a015a009c01700f200a420080490672004c00f81ed00e2011c020808109622f3463383a300fa0a9412d835304960284049cb9f0fe5020620080170092010400981ed0672007c1f28195054a370c5c28ca3025501c6038804880f3124c024401f8092005c00f8401080a01e402080e101020f040a1810481030074249809e80f3012400f807186720ffa00fc049003e167c2008071092606541f284050086020403c80948103012400f840100e223141ff80f10b3e124c0ca83e516b2081c04540718092000c202801f0802167c00e849300860f940ca8cd515f6061c65d8484803f0124244807101a202042028401003a012405a801f170a03cc0378093020b124c0ca40939aea35bc20c8d2e810301c406881050092122402484b1003e36d2038c4050092000c073849300e23b14258889b080205d40e6803d012501c602484930176100400b84050086000c0388081101608dc430814b197502060cf87a90356235c65c89248093000c2018401001e020405d8017009210140218109021e08da084caa10fc21ed43d48ed50fe5012600780170802049402482a50b1e0f940ca8bd91bce00ec0d3815a80930a94024812501020384202817b057e014c084417b90ba0a2429888b68213012446780810932038406882bf05f604220adc1851b11051e0d3807180e22082092c3fd010104460ad825a8093101404084010086005c02480bb0f26067c3d4409f888204943f04049822206bc3988863028e3ae406983530091020604084030802027c088c00f046e32f40d5409f8806027c0078081080a010c0d88cb7021f218c3ff8ed510150206201801707fe0c6c040409f821e100400b800f080a0ffc0018043063605ec3c986230fc2071c0c587a91e4a072c088810d030a16146688d2b013e022a0c5c04316da1c920bdc003002e06bc0a2410f802e003c3f88003021d058e65e800e825304a412d415b8c2e003a094c0290a76336a092c95b157a292a087ccb710c1018e001880a805b00b4007405d80ba018c27840f7800601a206cc409009502963f88aa110c101c60cf88f08097101c03f8071000602942a8810f0095029620380f7080e01fc00180b900220a942c780d90a7613340528ce881b3000c0088273033e1ea4244818080ff01c46e483c11d660a9405c8003080e1544014812500fe04a432180d918620d74096cc0900d904a609280711d660a9443c8dc91ca23c541f4412580e23acc15288791b922df41f1818f1ea6031a05cc4070aa2049413882cf000601a409b8011033e09bc49480a901710496203800301ee01a2087c2cf060503de008812080e3101c0218071021e1004120824d0006004424480f700520514007819f02f223e456f88f0821f101c0088551021e100422281d3049a010c6dc816102fa1a8467440f5810e))) (q (q (ReplayFast.packedGroup 6 0x152c18083050436050404e8039038a001c0694039801a152c1808141022a0a7a018c40b001900b6662800100fe0a8a014c4950019008e203800c803f00340008003080e08dc00f81c7004600a4256882d09622134043861d01ad00a60068003080e007c24b811a804700340018407046e007c0e38001092a125c426882d010e00342a58a8901d10086006840b0c9a125c203828b014e01f200fc00d022e101c2a5849705720c140ea8c4d003b003463085271e2d006e21585c501a500660268236802f306c1f2401380060ac40758cce8023123c006400f892e00360008003001a004c26c814501ee0036006801d00221ea400d801311f200a412081b3001e24a400b8cb502ea076c106820500ca23c400c8d24803b007400bc01111f2005c5878746803b004400d81ab002609ac0c081f10039006e06c800c8023095400d826f002e00340088e9480370084009801b003e1f4a010c01b0026005c5a28725003f3c940bc800f003b071c010401b803e003c00984d9038e02fc0cc84dc802f004c0068017003600740d5863d1252008c0188b05003201d460a80d3025e06a2011c017003a23e4494800d003606ac009800f004623c400c843b005a10ac020402d865215b2011c017003a23e400682411c4205d40118c770085008e12084b500f60adc74f82fc803b005c1b2801700261364006801b003e003c12081f105da104400e80e5032a138c15b81770c3a0d5c0d082fc803f003400981b30051005e00680170aa2012c7818445045a05841e084e10025005e00b80210052007c00984d9002e06b402840218912004c26c825b0a7628841b8401f8026049c47c87a9035624a40e384410876305421680d306a600a425e84fd0b2213840aa81f318ed00660d583d111e1005e00e800f02f202fc3e940138026124c00b8013001a04dc0018bb2802f004c249815e80270dec4928a11003e249400b801306ca0dea009c013001e2494001886119e63c92009c01714e200c4244825b002600a200bc9dd142200a400b800f15be00640018cf28033000c5088017001e033c006886114fa02e402182b70269005e014800d002e31542448056802f29c404d80138fe2245c0ee8924801b0064009800d06f62c640cf8924801b004c0068003007500360098017001a004c0018066801b00a40108023097a0032011cb4512510036062827300460b4c5898b01017a095c2b88503006e128c1848539001a3ad47b881df09fe149408c853e8047150427f8b12804300a43c4874705a621dc15384fd02160d4c0794017942a23e4001815d00261d9c3cb882e802700640118013004228544f0892912e600b43f98029045e00e404880030156005a016c9290006218c7928175005a08b40148b93001e12cc24480df041d00b6494800310c6067c05d8f2502ea198c09f813900ca01d408587b10052108408e8b93001e12cc2bd846f0636137c24f83848043000c01480470026008441080cd11e10086010800f0412008a010c023097a011c01680130042208447887c904aa12cc68481db1702137a023c013004624f40148021897a008426e402d808e004c49e802300c6235c79281790059011e0148c75004500be04384608027000c017801306ca01a2009c029000600bc0118019008e07740a2804900a625cc0098e0280a7014c22581b680a700bc01184bd1221012618c8028808f00a4011802f0fe61ed40018793054e035427e804186a6034a01cc02903ba34d475b87b4805f0064011802f0f5202a45fb88d6805f00c40078929004603040144023803229c400c837b003225c406689248033006424980408033000c011880b11ae006401180470f6a057401780391279011e01180031016011c46b403b901605743aa8b4511ad008e001802311f220bc01d87d3008f124c0b1403b8162285201cc32902cd00be01880f48047124c07a401f968a1e1a00cc763033d005e0d6800e802705e40db40018806007c009800100d200640ba8017003b32c4007401388061014200801f0046006400982bd003a2d3401781cf018e307c03c81c903c2356200fc01f039a006200fc019002e073c15f803a8033000c01c804708060124011800300d2007c00c8013080a010c02984850105014e0e3818717b901262018019003e000c01c8047009201463f881c70fc1012600b80030806006400f8039008e041c11b81c710c1011e207804a8073101401c402f802e100c0178401078d00e62018013008e008c01c40478806005c00f8019001e004c2008049038e33cc4308f251249007e2028003008e153c00c83c10026093400f84ad15a21234181809702e60baa023c01308060af400b800309b200640078b3b05c6361402380230192100415e804300a206fc32681d5193e23a46e7405182d208dc5d387e08033000c202801900a2011e201801300730af459d82e3080200746ab4019880a014401c8047096a100400c404788060144009804708020ffc05d805d0033005c2018013001e01dc00c40478096011c0288039072a0c6c00b840300262cbc007807708cd014601c80470806005c0078013004610142c2805100e2005c2018053004610041ff80bb00aa01cc7074055801e0e8c1a9802900da112c06d80a480a70e4c1cb838b08020ffc34980d102760714069405189b212b41f0805b00a2) (ReplayFast.packedGroup 5 0xb4493806100a100e60dc800a805f000c02082b3038e137200cc23700322872015c0650056008c009800f005e29840e38586805f008c0078017007200ac0098065029603ec017800100ce0184034879f1142021c10f4069974e326c3ea406180020182033c001000603ac34f8cce802f004c1f2801700090186011800300c1019603280310e2901960188001017e1bda017c039000621442248003000200bc4184039802200e4021c00100621bbc05f870e807300440018a5710b200040328a088057004400180010062014c0158043007200ec032c08714f900ae0008053003a00aa005c003000200c40054063817e22b2030c07b051e3664089403d80260dcc25f89d4800f001c01e405d800e05ba02bc0071a710156003895680a7001c0ae4051800e24ea026c00712c1012e00389548093001c3634047800e1b02021c0071009010600388088077001c3624039800e257201ac00712cd00b600387b28057001c4b2400d8a4e0032002c00d0816001200fc123010e032a002c00d080e00340038d5d000200146728003003e00ac1bc802d1bce021c24a8630805b0c6c0068007092a123c339861704c500ae6ae800519ca3be40468c3c800b00340018bd90042379c00f8495091e17140008035073a00146494025869200045ae40218a421ee423480fe803f357478b800301f603f46728dbb011e000471b80b716ba2f640574017838e277a009c001001a12540138a3d010e003424786171489002e00385090025001e00682b9006200340058495092e0004003800301d6005c6728021038e007c47b8913010e187448f401f802e067c00f40218002005c011801f0a0a009a00bc00d092e00040118011000e000c01586750d3e05b4284400b801a002c000802308160a8a005c023001a152c349829f001a0f9400b837f11fa0e54349802106863bbc1db8c0b001611a419b808a80170bf40038001083a3b3c08f81e70636001c0018001083a3b3c077819d0016028439183f50e41008600b837f0041005e006848f076e31342e28c73002d00760438616800f00342a58305048200342a5830503aa0034205800d003a00b400380230a9622dc0018001092a0cec01c80ed016a186200ec00d005a001c01183e5091e049c00082ed002a00940188495067600ec395801d0392131c2e28761183e310461d8429089900ee000833b00460f941768059006a312c6b6835b1a3d00e648183e50002016401a8de6800f00342a583050602000c000803100d606f400381bb06863d4c54c8f1502722d740444007801a12542a588b7091e00c4000800319ea001c00180010272001464a4007801a)) (q (ReplayFast.packedGroup 4 0x30fc61d80ad01f20ebc7654001806200640028175000e0004001863902060c5c0378649001e002c00d40058016004c00280091849004e00c83b7077e017414c81c3001630fc7538c41186e14f400940098032002c0188283000638440128349060e001461c8c17181e00dc05680f90b2614dc0ab815900123d1c6174005869200540018031004a38442e2800f0002193402d8085073a037402b800500b2005c08d813317c22c8406182d300a5002e007800b00de0004001803116ba0edc1e0804f189a0f941c783eb12060ddc1f880a302fe0d640148f2502ea00cc00f801c801700140e4800b001e171400080d3099a2a240658de8801700140e485c5000200c4010800f00b200a42d78043008a009c0058617038e1c1a013c00300be0e82010c10d009e00c400180211205007665384eb032d006e753803d1881006601480310032003c01580110046006c01d804702da012200dc01900560004011800f003a0044013870b00361962013c019000605fc0158001007e007635480bf0d4d00660118001003200740318026803b007401580110296006c21e4019803a00ac008851f05aa006400d85428033000c01180010031007601180010022014c0168055003a012a016c00100a6008c015800f002200bc00d8039037200d40268cb30892) (ReplayFast.packedGroup 0 0x340118011000a073c00580190002303c14185c5182e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27045 : (runProg 6 (evenMask 217) (s27045,get4 s27045 0) p27045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h99 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u99 Z2217 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2220 99) 107) 108)
  have u123 := (R u108 (R u107 (R u99 Z2223 99) 107) 108)
  have u75 := (R u108 (R u107 (R u99 Z2224 99) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s27045 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5340 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z5778 u127 127),Z1103,Z1103⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6672,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z4024⟩,⟨⟨Z296,Z5438,Z296,Z296⟩,⟨(R Z1340 u94 94),(R Z5972 u80 80),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u116 Z2646 116),(R Z6934 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4770 u93 93)⟩,⟨⟨Z551,(R Z5561 u93 93),Z551,Z551⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z6176 u75 75) u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u57 Z2945 57),(R Z7209 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4880⟩,⟨⟨(R u84 Z892 84),(R Z5664 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6392 u111 111),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z3384,Z7513,Z3384,Z3384⟩,(R Z5045 u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5371 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),(R Z5824 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6787 u80 80),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z363 71),(R Z5472 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1423,Z6012,Z1423,Z1423⟩,⟨Z2738,(R Z6993 u28 28),Z2738,Z2738⟩,(R Z4799 u93 93)⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5582 u60 60) u93 93) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1720,(R (R Z6224 u75 75) u111 111),Z1720,Z1720⟩,⟨(R u57 Z3033 57),(R Z7278 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4927⟩,⟨⟨Z932,(R (R Z5694 u100 100) u117 117),Z932,Z932⟩,⟨(R Z1974 u110 110),Z6446,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3445,Z7582,Z3445,Z3445⟩,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5398,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1219 84),Z5844,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z6847 u28 28),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4468 u127 127)⟩,⟨⟨Z453,(R (R Z5505 u117 117) u127 127),Z453,Z453⟩,⟨Z1459,Z6060,Z1459,Z1459⟩,⟨Z2831,Z7056,Z2831,Z2831⟩,Z4831⟩,⟨⟨(R u71 Z745 71),Z5612,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1762 u100 100),(R Z6298 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7371,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,(R Z4966 u93 93)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5712,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2030,Z6504,Z2030,Z2030⟩,⟨Z3517,(R Z7646 u28 28),Z3517,Z3517⟩,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5415 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1270 121),(R Z5861 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6890,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4724 u60 60)⟩,⟨⟨Z484,(R (R Z5527 u93 93) u100 100),Z484,Z484⟩,⟨(R Z1600 u93 93),Z6118,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7128 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4852⟩,⟨⟨(R u1 Z830 1),Z5640,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1894 u5 5),(R Z6348 u80 80),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z3323,(R (R Z7452 u28 28) u80 80),Z3323,Z3323⟩,Z5015⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5752 u60 60) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2072,(R Z6568 u28 28),Z2072,Z2072⟩,⟨Z3670,(R Z7736 u28 28),Z3670,Z3670⟩,(R Z5296 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5349,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z5782 u127 127),Z1115,Z1115⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6708 u111 111),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z4064⟩,⟨⟨(R u71 Z318 71),(R Z5449 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,Z5980,Z1358,Z1358⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6941 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4778⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R Z5565 u93 93) u127 127),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u1 Z1666 1),(R Z6184 u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2950 121),(R Z7232 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4884⟩,⟨⟨(R u84 Z901 84),(R (R Z5670 u60 60) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1951,Z6406,Z1951,Z1951⟩,⟨Z3390,(R Z7526 u28 28),Z3390,Z3390⟩,(R (R Z5056 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5377,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1175 71),Z5829,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2403,Z6801,Z2403,Z2403⟩,Z4332⟩,⟨⟨(R u71 Z370 71),(R Z5486 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,Z6028,Z1427,Z1427⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7001,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4807⟩,⟨⟨Z653,(R (R (R Z5586 u60 60) u93 93) u127 127),Z653,Z653⟩,⟨Z1729,Z6240,Z1729,Z1729⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7297 u28 28) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4946⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5698 u100 100) u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u7 Z1981 7),(R Z6456 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3469,(R Z7592 u28 28),Z3469,Z3469⟩,(R (R Z5233 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5402 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1224,(R (R Z5848 u60 60) u117 117),Z1224,Z1224⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4516⟩,⟨⟨Z462,(R (R Z5509 u93 93) u100 100),Z462,Z462⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6084,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2849 u23 23),Z7062,(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4836 u60 60)⟩,⟨⟨Z774,Z5625,Z774,Z774⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z6308 u80 80),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u126 Z3302 126),(R Z7405 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5725,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2036,(R Z6524 u111 111),Z2036,Z2036⟩,⟨Z3524,Z7654,Z3524,Z3524⟩,(R Z5266 u60 60)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5421 u93 93),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1282 u93 93),(R (R Z5868 u60 60) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u116 Z2589 116),Z6895,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4738⟩,⟨⟨Z488,(R (R (R Z5531 u93 93) u100 100) u127 127),Z488,Z488⟩,⟨(R Z1604 u127 127),Z6128,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2911 116),(R Z7136 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4860⟩,⟨⟨(R u65 Z847 65),(R Z5645 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z6356,Z1899,Z1899⟩,⟨Z3351,(R Z7460 u80 80),Z3351,Z3351⟩,(R Z5020 u127 127)⟩,⟨⟨(R Z1072 u117 117),Z5765,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2079 u100 100),(R Z6592 u111 111),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3756,(R Z7747 u28 28),Z3756,Z3756⟩,(R Z5305 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5358 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),(R Z5786 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6739,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z4096⟩,⟨⟨(R u71 Z324 71),(R (R Z5453 u100 100) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R Z5990 u28 28),Z1372,Z1372⟩,⟨(R u116 Z2703 116),(R Z6961 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4789⟩,⟨⟨Z618,(R (R Z5571 u93 93) u127 127),Z618,Z618⟩,⟨(R u65 Z1692 65),(R (R Z6194 u28 28) u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2962 121),(R (R Z7251 u28 28) u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4891⟩,⟨⟨(R u84 Z905 84),(R (R Z5685 u60 60) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,Z6414,Z1960,Z1960⟩,⟨Z3422,Z7534,Z3422,Z3422⟩,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5381 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5834 u117 117) u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R (R Z2423 u15 15) u43 43),Z6821,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,(R Z4368 u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z5495 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1433,(R Z6044 u80 80),Z1433,Z1433⟩,⟨(R u126 Z2815 126),Z7010,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5595 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1746,(R Z6256 u28 28),Z1746,Z1746⟩,⟨(R u126 Z3201 126),Z7314,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4950 u60 60)⟩,⟨⟨(R u84 Z997 84),(R (R Z5702 u100 100) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),Z6476,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3488,Z7599,Z3488,Z3488⟩,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5407 u127 127),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1235,(R Z5853 u117 117),Z1235,Z1235⟩,⟨(R u57 Z2521 57),(R Z6871 u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4564⟩,⟨⟨Z473,(R Z5515 u93 93),Z473,Z473⟩,⟨Z1554,Z6100,Z1554,Z1554⟩,⟨(R Z2874 u117 117),(R Z7073 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4842 u100 100)⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5630 u60 60),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z6318 u80 80),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R u126 Z3306 126),(R Z7428 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4987 u117 117)⟩,⟨⟨(R u84 Z1013 84),Z5732,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2044,(R Z6536 u28 28),Z2044,Z2044⟩,⟨Z3548,(R Z7691 u28 28),Z3548,Z3548⟩,Z5274⟩⟩,⟨⟨⟨Z287,(R (R Z5427 u93 93) u117 117),Z287,Z287⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5872 u60 60) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2613,(R Z6901 u75 75),Z2613,Z2613⟩,Z4744⟩,⟨⟨Z492,(R (R Z5540 u60 60) u93 93),Z492,Z492⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6136,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2917 116),Z7158,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4864 u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5650 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),(R Z6364 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3357,(R (R Z7476 u80 80) u111 111),Z3357,Z3357⟩,(R Z5032 u117 117)⟩,⟨⟨Z1076,Z5769,Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z6610,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3854,Z7770,Z3854,Z3854⟩,(R Z5310 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5362 u100 100) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),Z5820,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,(R Z6758 u75 75),Z2310,Z2310⟩,(R Z4120 u127 127)⟩,⟨⟨(R u71 Z331 71),Z5466,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1392 u75 75) u123 123),Z6000,(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6982 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4795 u117 117)⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5577 u93 93) u117 117),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u65 Z1704 65),(R Z6212 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7257 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4898 u117 117)⟩,⟨⟨Z909,(R Z5690 u100 100),Z909,Z909⟩,⟨Z1969,Z6430,Z1969,Z1969⟩,⟨Z3428,(R Z7554 u111 111),Z3428,Z3428⟩,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5394,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1209 84),(R Z5839 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2463,(R Z6840 u28 28),Z2463,Z2463⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u65 Z430 65),(R Z5501 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1438 84),Z6052,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2825,(R Z7048 u75 75),Z2825,Z2825⟩,(R (R Z4824 u60 60) u93 93)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5601,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1758,(R Z6284 u111 111),Z1758,Z1758⟩,⟨Z3229,Z7347,Z3229,Z3229⟩,Z4958⟩,⟨⟨(R u84 Z1001 84),(R (R Z5706 u100 100) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2013 71),(R Z6496 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3500,(R Z7633 u28 28),Z3500,Z3500⟩,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5411 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 Z1245 57),(R Z5857 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2547 121),(R Z6886 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4644 u60 60)⟩,⟨⟨Z480,(R (R Z5520 u93 93) u127 127),Z480,Z480⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z6110 u80 80),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2878,(R Z7097 u28 28),Z2878,Z2878⟩,(R Z4846 u100 100)⟩,⟨⟨(R u1 Z817 1),Z5635,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z6332 u80 80),Z1879,Z1879⟩,⟨Z3319,(R (R Z7445 u28 28) u80 80),Z3319,Z3319⟩,(R (R Z5000 u60 60) u100 100)⟩,⟨⟨(R u84 Z1017 84),(R Z5745 u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2055 u8 8),(R Z6552 u28 28),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z3610,Z7699,Z3610,Z3610⟩,Z5287⟩⟩,⟨⟨⟨Z292,(R Z5431 u100 100),Z292,Z292⟩,⟨Z1328,Z5960,Z1328,Z1328⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6922 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4748⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z5549 u60 60) u93 93),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1639,Z6166,Z1639,Z1639⟩,⟨Z2924,(R Z7182 u75 75),Z2924,Z2924⟩,Z4876⟩,⟨⟨Z882,(R (R Z5659 u100 100) u117 117),Z882,Z882⟩,⟨Z1925,Z6380,Z1925,Z1925⟩,⟨Z3375,Z7495,Z3375,Z3375⟩,Z5036⟩,⟨⟨Z1088,(R Z5773 u127 127),Z1088,Z1088⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6656,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3984,(R Z7784 u111 111),Z3984,Z3984⟩,(R Z5325 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5344,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R Z5779 u117 117),Z1105,Z1105⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6680 u111 111),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,(R Z4044 u60 60)⟩,⟨⟨Z297,(R Z5439 u117 117),Z297,Z297⟩,⟨Z1341,Z5974,Z1341,Z1341⟩,⟨(R u116 (R u99 Z2649 99) 116),(R (R Z6936 u28 28) u80 80),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,(R Z4772 u100 100)⟩,⟨⟨Z557,(R (R Z5562 u93 93) u117 117),Z557,Z557⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6178 u75 75),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u57 Z2946 57),(R Z7210 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4881 u60 60)⟩,⟨⟨(R u84 Z894 84),(R Z5666 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6398,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3385,Z7516,Z3385,Z3385⟩,(R Z5049 u60 60)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5374,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1171 71),Z5825,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u111 111),(R Z6788 u80 80),(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R Z2342 u105 105) u110 110) u111 111)⟩,(R Z4248 u60 60)⟩,⟨⟨(R u71 Z364 71),Z5482,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1424,(R Z6018 u111 111),Z1424,Z1424⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6995 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4800⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1723,(R Z6230 u75 75),Z1723,Z1723⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z7280 u75 75) u111 111),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,Z4931⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5695 u100 100),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z1975 u110 110),Z6448,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5399 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1220 84),(R Z5845 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2497 108),Z6848,(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R Z4476 u100 100)⟩,⟨⟨Z456,(R Z5506 u60 60),Z456,Z456⟩,⟨Z1461,(R Z6062 u28 28),Z1461,Z1461⟩,⟨Z2836,Z7057,Z2836,Z2836⟩,Z4832⟩,⟨⟨(R (R (R Z754 u75 75) u80 80) u111 111),Z5614,(R (R (R Z754 u75 75) u80 80) u111 111),(R (R (R Z754 u75 75) u80 80) u111 111)⟩,⟨(R Z1764 u100 100),(R Z6300 u80 80),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7383,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,(R Z4968 u93 93)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5713 u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2032,Z6512,Z2032,Z2032⟩,⟨Z3519,(R Z7647 u28 28),Z3519,Z3519⟩,(R (R Z5256 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5417 u60 60) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1271 121),(R (R Z5862 u60 60) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6891 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4732 u60 60) u127 127)⟩,⟨⟨Z485,(R (R (R Z5528 u93 93) u100 100) u117 117),Z485,Z485⟩,⟨(R (R Z1601 u93 93) u127 127),Z6120,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7131 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,Z4853⟩,⟨⟨(R u65 Z840 65),(R Z5641 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1895 u5 5),Z6350,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z3324,(R Z7453 u80 80),Z3324,Z3324⟩,Z5016⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5762,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2076,Z6572,Z2076,Z2076⟩,⟨Z3689,(R Z7740 u28 28),Z3689,Z3689⟩,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5350 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R Z5783 u117 117),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6713,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u71 Z320 71),(R (R Z5450 u100 100) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1359,Z5984,Z1359,Z1359⟩,⟨(R u116 Z2697 116),(R Z6949 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4782 u60 60)⟩,⟨⟨Z599,(R Z5566 u93 93),Z599,Z599⟩,⟨(R u1 Z1677 1),(R Z6188 u75 75),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2953 121),(R Z7242 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4886⟩,⟨⟨(R u84 Z902 84),(R (R Z5671 u100 100) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1953,Z6408,Z1953,Z1953⟩,⟨Z3412,(R Z7530 u28 28),Z3412,Z3412⟩,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5378 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1177,(R Z5830 u60 60),Z1177,Z1177⟩,⟨Z2404,(R Z6808 u28 28),Z2404,Z2404⟩,Z4340⟩,⟨⟨Z387,(R Z5487 u127 127),Z387,Z387⟩,⟨(R u84 Z1428 84),(R Z6034 u75 75),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2809 126),Z7003,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4811 u60 60)⟩,⟨⟨Z654,(R Z5588 u100 100),Z654,Z654⟩,⟨Z1734,Z6244,Z1734,Z1734⟩,⟨(R u126 Z3195 126),(R Z7298 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4947⟩,⟨⟨(R u84 Z948 84),(R Z5699 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),Z6460,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3470,(R (R Z7594 u28 28) u111 111),Z3470,Z3470⟩,(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5404 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1225 84),(R Z5850 u60 60),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2512 57),Z6858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4524⟩,⟨⟨Z469,(R Z5511 u93 93),Z469,Z469⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6090 u111 111),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2850 u23 23),Z7063,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4837 u127 127)⟩,⟨⟨Z777,Z5627,Z777,Z777⟩,⟨Z1831,(R (R Z6310 u28 28) u80 80),Z1831,Z1831⟩,⟨(R u126 Z3303 126),(R Z7406 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4983⟩,⟨⟨(R u84 Z1010 84),Z5726,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2038,Z6530,Z2038,Z2038⟩,⟨Z3545,Z7655,Z3545,Z3545⟩,Z5269⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5423 u93 93),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1288,(R (R Z5869 u60 60) u117 117),Z1288,Z1288⟩,⟨(R u116 Z2590 116),Z6896,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4739 u100 100)⟩,⟨⟨Z489,(R Z5532 u93 93),Z489,Z489⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6130 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2912,Z7137,Z2912,Z2912⟩,Z4861⟩,⟨⟨(R u65 Z849 65),(R Z5646 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6358,Z1902,Z1902⟩,⟨Z3352,(R Z7462 u80 80),Z3352,Z3352⟩,Z5029⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5766 u60 60),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2081 u100 100),Z6600,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3757,(R Z7754 u28 28),Z3757,Z3757⟩,(R Z5307 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5359 u100 100) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),(R Z5787 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,(R Z4108 u117 117)⟩,⟨⟨(R u71 Z325 71),Z5454,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1389 u123 123),(R Z5992 u28 28),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6965,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4791⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5574 u93 93),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1695 65),(R (R Z6196 u28 28) u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R Z7252 u28 28) u75 75),(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩,(R Z4892 u60 60)⟩,⟨⟨(R u84 Z906 84),(R (R Z5686 u100 100) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1962,Z6416,Z1962,Z1962⟩,⟨Z3424,Z7538,Z3424,Z3424⟩,(R Z5206 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5391,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5835 u60 60),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2425 u15 15),Z6823,(R Z2425 u15 15),(R Z2425 u15 15)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u1 Z402 1),Z5496,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1434 84),Z6046,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2816 126),(R Z7037 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4816 u93 93)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5596 u60 60) u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1755,Z6260,Z1755,Z1755⟩,⟨(R u126 Z3204 126),(R Z7322 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4951 u127 127)⟩,⟨⟨(R u84 Z998 84),(R (R (R Z5703 u60 60) u100 100) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),(R Z6484 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3489,Z7600,Z3489,Z3489⟩,Z5244⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z5408 u117 117),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u57 Z1239 57),Z5854,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2535 121),Z6873,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4584 u60 60)⟩,⟨⟨Z476,(R Z5516 u93 93),Z476,Z476⟩,⟨Z1557,(R Z6102 u75 75),Z1557,Z1557⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7076 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4843 u100 100)⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5631 u127 127),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1871,(R Z6326 u80 80),Z1871,Z1871⟩,⟨(R Z3315 u127 127),(R Z7435 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4988⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5736 u60 60),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2047,(R Z6538 u28 28),Z2047,Z2047⟩,⟨Z3550,(R Z7692 u28 28),Z3550,Z3550⟩,(R Z5275 u60 60)⟩⟩,⟨⟨⟨Z288,(R Z5428 u93 93),Z288,Z288⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5954,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2626,(R Z6911 u75 75),Z2626,Z2626⟩,Z4745⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5544 u93 93),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6138,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2920,(R Z7160 u111 111),Z2920,Z2920⟩,Z4865⟩,⟨⟨(R u65 Z856 65),(R (R Z5652 u60 60) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),Z6366,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3359,(R Z7478 u80 80),Z3359,Z3359⟩,Z5033⟩,⟨⟨Z1077,(R Z5770 u117 117),Z1077,Z1077⟩,⟨Z2136,(R Z6618 u111 111),Z2136,Z2136⟩,⟨Z3866,Z7771,Z3866,Z3866⟩,(R (R Z5312 u60 60) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5366,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),(R Z5821 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2313,(R Z6759 u75 75),Z2313,Z2313⟩,(R Z4200 u93 93)⟩,⟨⟨(R u71 Z332 71),Z5468,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1393 u75 75) u123 123),Z6006,(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨Z2731,Z6983,Z2731,Z2731⟩,Z4796⟩,⟨⟨Z629,(R (R Z5579 u60 60) u93 93),Z629,Z629⟩,⟨Z1712,(R Z6214 u75 75),Z1712,Z1712⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7259 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4899 u60 60) u117 117)⟩,⟨⟨Z910,(R (R Z5691 u60 60) u100 100),Z910,Z910⟩,⟨(R Z1971 u110 110),Z6432,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3430,(R Z7568 u28 28),Z3430,Z3430⟩,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5395 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1210,(R Z5841 u60 60),Z1210,Z1210⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z6842 u28 28),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4412 u93 93)⟩,⟨⟨Z440,(R Z5502 u127 127),Z440,Z440⟩,⟨(R u84 Z1440 84),Z6054,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2826,(R Z7053 u80 80),Z2826,Z2826⟩,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5605,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1759 u100 100),Z6292,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z3230,(R Z7356 u28 28),Z3230,Z3230⟩,(R Z4962 u117 117)⟩,⟨⟨(R u84 Z1002 84),(R (R (R Z5707 u60 60) u100 100) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6498,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3501,Z7637,Z3501,Z3501⟩,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5412 u117 117),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u57 Z1248 57),(R (R Z5858 u60 60) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4648 u127 127)⟩,⟨⟨Z481,(R (R Z5521 u93 93) u100 100),Z481,Z481⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z6112 u80 80),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2888,Z7101,Z2888,Z2888⟩,(R (R Z4847 u60 60) u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5636 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R (R Z6338 u80 80) u111 111),Z1885,Z1885⟩,⟨Z3320,(R (R Z7447 u28 28) u80 80),Z3320,Z3320⟩,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨Z1023,(R (R Z5748 u60 60) u117 117),Z1023,Z1023⟩,⟨Z2058,(R (R Z6558 u28 28) u111 111),Z2058,Z2058⟩,⟨Z3613,Z7700,Z3613,Z3613⟩,Z5289⟩⟩,⟨⟨⟨Z293,Z5433,Z293,Z293⟩,⟨(R Z1336 u94 94),(R Z5962 u75 75),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6923,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,(R Z4749 u60 60)⟩,⟨⟨Z546,(R (R Z5550 u93 93) u127 127),Z546,Z546⟩,⟨Z1641,Z6168,Z1641,Z1641⟩,⟨Z2928,(R (R (R Z7192 u28 28) u75 75) u80 80),Z2928,Z2928⟩,Z4877⟩,⟨⟨Z884,(R Z5660 u100 100),Z884,Z884⟩,⟨Z1928,Z6382,Z1928,Z1928⟩,⟨Z3378,(R Z7502 u28 28),Z3378,Z3378⟩,Z5037⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5774,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6662 u111 111),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3992,Z7786,Z3992,Z3992⟩,(R (R Z5328 u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5347,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z5780,Z1108,Z1108⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6688,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R Z4048 u127 127)⟩,⟨⟨Z298,(R Z5441 u60 60),Z298,Z298⟩,⟨Z1352,Z5976,Z1352,Z1352⟩,⟨(R u99 Z2658 99),(R Z6937 u80 80),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4776⟩,⟨⟨(R u108 Z587 108),(R Z5563 u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6180 u75 75),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u57 Z2947 57),(R (R Z7217 u28 28) u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4882 u127 127)⟩,⟨⟨Z897,(R Z5667 u100 100),Z897,Z897⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6400,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3386,(R Z7522 u28 28),Z3386,Z3386⟩,(R (R Z5052 u60 60) u117 117)⟩⟩,⟨⟨⟨Z35,Z5375,Z35,Z35⟩,⟨(R u71 Z1172 71),(R Z5826 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u111 111),(R Z6796 u28 28),(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z2344 u105 105) u110 110) u111 111)⟩,(R Z4308 u60 60)⟩,⟨⟨(R u71 Z366 71),Z5483,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1425 84),(R Z6020 u111 111),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6996 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4801 u100 100)⟩,⟨⟨(R Z651 u93 93),(R (R Z5584 u60 60) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1724,(R Z6232 u75 75),Z1724,Z1724⟩,⟨(R u108 Z3116 108),(R Z7294 u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4935 u60 60)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5696 u60 60) u100 100),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1976 u110 110),Z6450,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3447,(R Z7589 u28 28),Z3447,Z3447⟩,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5400,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1221 84),(R Z5846 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),Z6850,(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,(R Z4484 u100 100)⟩,⟨⟨Z459,(R Z5507 u127 127),Z459,Z459⟩,⟨Z1464,Z6068,Z1464,Z1464⟩,⟨Z2839,(R Z7058 u28 28),Z2839,Z2839⟩,Z4833⟩,⟨⟨Z770,(R Z5615 u60 60),Z770,Z770⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z6304 u80 80),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7385 u111 111),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,(R Z4971 u93 93)⟩,⟨⟨(R u84 Z1007 84),Z5714,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2033,Z6514,Z2033,Z2033⟩,⟨Z3521,(R Z7651 u28 28),Z3521,Z3521⟩,(R (R Z5257 u100 100) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5418 u93 93),Z247,Z247⟩,⟨(R u121 Z1276 121),(R (R Z5864 u60 60) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6892,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4736⟩,⟨⟨Z486,(R (R Z5529 u93 93) u100 100),Z486,Z486⟩,⟨(R (R Z1602 u93 93) u127 127),Z6124,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2905 116),(R Z7132 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4856⟩,⟨⟨(R u65 Z843 65),(R Z5642 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1897 u5 5),Z6352,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z3325,(R Z7455 u80 80),Z3325,Z3325⟩,Z5018⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5763,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R Z2077 u100 100),Z6580,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3696,(R Z7742 u28 28),Z3696,Z3696⟩,(R Z5301 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5352 u100 100),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1123 u94 94),(R (R Z5784 u60 60) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 Z2280 108),Z6725,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z4080⟩,⟨⟨(R u71 Z321 71),(R Z5451 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5986,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6950,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4783 u127 127)⟩,⟨⟨Z606,(R Z5567 u93 93),Z606,Z606⟩,⟨(R u1 Z1678 1),(R Z6190 u75 75),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2958 121),(R (R Z7248 u28 28) u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4887 u60 60)⟩,⟨⟨(R u84 Z903 84),(R Z5681 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1954,(R Z6410 u28 28),Z1954,Z1954⟩,⟨Z3413,Z7531,Z3413,Z3413⟩,Z5200⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5379,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R Z5832 u117 117),Z1182,Z1182⟩,⟨Z2409,Z6812,Z2409,Z2409⟩,Z4344⟩,⟨⟨(R u1 Z389 1),Z5488,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1431 84),(R Z6036 u75 75),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2812 126),Z7004,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4812 u127 127)⟩,⟨⟨Z657,(R Z5592 u100 100),Z657,Z657⟩,⟨Z1743,Z6248,Z1743,Z1743⟩,⟨(R u126 Z3197 126),(R Z7301 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4948 u117 117)⟩,⟨⟨(R u84 Z952 84),(R (R Z5700 u60 60) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z6464,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3471,(R Z7596 u28 28),Z3471,Z3471⟩,(R Z5235 u100 100)⟩⟩,⟨⟨⟨Z87,Z5405,Z87,Z87⟩,⟨(R u84 Z1226 84),(R Z5851 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2515 57),Z6862,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4528⟩,⟨⟨Z470,(R Z5513 u93 93),Z470,Z470⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6092 u111 111),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7070 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4838 u100 100)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5628 u117 117),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R (R (R (R Z1839 u35 35) u44 44) u52 52) u164 164),(R (R Z6312 u28 28) u80 80),(R (R (R (R Z1839 u35 35) u44 44) u52 52) u164 164),(R (R (R (R Z1839 u35 35) u44 44) u52 52) u164 164)⟩,⟨(R u126 Z3304 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4985⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5730 u60 60),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2041,Z6532,Z2041,Z2041⟩,⟨Z3546,Z7659,Z3546,Z3546⟩,Z5270⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5425 u93 93),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5870 u117 117) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u116 Z2602 116),(R Z6898 u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4741⟩,⟨⟨Z490,(R Z5534 u93 93),Z490,Z490⟩,⟨Z1606,(R Z6132 u28 28),Z1606,Z1606⟩,⟨Z2914,Z7139,Z2914,Z2914⟩,Z4862⟩,⟨⟨(R u65 Z851 65),(R (R Z5648 u60 60) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,Z6360,Z1908,Z1908⟩,⟨Z3353,(R Z7463 u80 80),Z3353,Z3353⟩,Z5030⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5767 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2082 u100 100),Z6606,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3823,(R (R Z7756 u28 28) u111 111),Z3823,Z3823⟩,(R (R Z5308 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5360 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),(R (R Z5788 u60 60) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2306,Z6743,Z2306,Z2306⟩,Z4112⟩,⟨⟨(R u71 Z326 71),(R Z5462 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1390 u75 75) u123 123),Z5996,(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6972 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4793⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5575 u60 60) u93 93),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6200 u75 75),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7254 u28 28) u75 75) u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4893 u127 127)⟩,⟨⟨Z907,(R Z5687 u100 100),Z907,Z907⟩,⟨Z1963,Z6418,Z1963,Z1963⟩,⟨Z3425,Z7540,Z3425,Z3425⟩,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5392,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5836 u127 127),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R (R Z2427 u15 15) u43 43),Z6833,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z5497 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1435 84),Z6048,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2818 126),(R (R Z7043 u28 28) u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4820 u93 93)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5597 u100 100) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1756,Z6272,Z1756,Z1756⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7326,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,(R Z4952 u93 93)⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),Z6492,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3491,Z7606,Z3491,Z3491⟩,(R Z5245 u60 60)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z5409,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1242 57),(R Z5855 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),(R Z6884 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4624⟩,⟨⟨Z478,(R (R Z5517 u93 93) u117 117),Z478,Z478⟩,⟨Z1560,(R Z6104 u75 75),Z1560,Z1560⟩,⟨(R Z2876 u127 127),(R Z7077 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4844 u100 100)⟩,⟨⟨Z811,Z5632,Z811,Z811⟩,⟨Z1874,(R Z6328 u80 80),Z1874,Z1874⟩,⟨Z3317,(R Z7438 u80 80),Z3317,Z3317⟩,(R Z4989 u60 60)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5738,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2052 u8 8),(R Z6548 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3608,(R Z7696 u28 28),Z3608,Z3608⟩,(R Z5276 u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5429 u60 60) u93 93),Z290,Z290⟩,⟨Z1317,Z5956,Z1317,Z1317⟩,⟨Z2631,Z6919,Z2631,Z2631⟩,Z4746⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5545 u93 93),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6148,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2921 116),(R (R Z7173 u75 75) u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4866 u60 60)⟩,⟨⟨Z864,(R Z5657 u100 100),Z864,Z864⟩,⟨(R Z1923 u117 117),Z6368,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3372,(R (R Z7480 u80 80) u111 111),Z3372,Z3372⟩,(R Z5034 u60 60)⟩,⟨⟨Z1079,Z5771,Z1079,Z1079⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6626,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3868,Z7775,Z3868,Z3868⟩,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5369 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),(R Z5822 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6773,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4224⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5470,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1421,Z6008,Z1421,Z1421⟩,⟨Z2732,Z6986,Z2732,Z2732⟩,(R Z4797 u60 60)⟩,⟨⟨Z632,(R (R Z5580 u93 93) u127 127),Z632,Z632⟩,⟨Z1713,(R Z6216 u75 75),Z1713,Z1713⟩,⟨(R u57 Z3029 57),(R Z7266 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4901 u60 60)⟩,⟨⟨Z915,(R (R Z5692 u100 100) u127 127),Z915,Z915⟩,⟨(R Z1972 u110 110),(R Z6438 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3441,Z7572,Z3441,Z3441⟩,(R Z5220 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5396 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,(R Z5842 u127 127),Z1212,Z1212⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z6843 u28 28),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,(R (R Z4416 u60 60) u93 93)⟩,⟨⟨Z446,(R Z5503 u117 117),Z446,Z446⟩,⟨Z1443,Z6056,Z1443,Z1443⟩,⟨Z2827,Z7054,Z2827,Z2827⟩,(R Z4826 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5606 u60 60),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1760 u100 100),(R Z6294 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z3231,Z7362,Z3231,Z3231⟩,(R Z4964 u60 60)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5709,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2019 71),Z6500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3503,(R Z7643 u28 28),Z3503,Z3503⟩,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5413 u60 60) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z5859 u117 117) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2556 u117 117),Z6888,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4688 u60 60)⟩,⟨⟨Z482,(R (R Z5525 u93 93) u100 100),Z482,Z482⟩,⟨Z1584,Z6114,Z1584,Z1584⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7112,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R u1 Z827 1),Z5638,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1888,(R (R Z6340 u80 80) u111 111),Z1888,Z1888⟩,⟨Z3321,(R (R Z7448 u28 28) u80 80),Z3321,Z3321⟩,(R Z5010 u60 60)⟩,⟨⟨Z1032,(R Z5750 u60 60),Z1032,Z1032⟩,⟨Z2070,(R (R Z6560 u28 28) u111 111),Z2070,Z2070⟩,⟨Z3633,(R Z7733 u28 28),Z3633,Z3633⟩,(R Z5290 u60 60)⟩⟩,⟨⟨⟨Z294,Z5435,Z294,Z294⟩,⟨(R Z1337 u94 94),(R Z5964 u75 75),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u116 Z2643 116),Z6926,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4750 u127 127)⟩,⟨⟨Z547,(R Z5559 u93 93),Z547,Z547⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6172 u75 75),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2939 57),(R (R Z7196 u75 75) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4878⟩,⟨⟨(R Z885 u20 20),(R (R Z5661 u60 60) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,Z6384,Z1931,Z1931⟩,⟨Z3380,Z7506,Z3380,Z3380⟩,Z5039⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5776,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u108 Z2177 108),(R Z6664 u111 111),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3996 u93 93),Z7790,(R Z3996 u93 93),(R Z3996 u93 93)⟩,(R Z5332 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5348 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z5781 u60 60),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6706 u111 111),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z4056⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R Z5448 u100 100),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨Z1355,Z5978,Z1355,Z1355⟩,⟨(R u116 Z2693 116),(R Z6940 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4777⟩,⟨⟨(R u108 Z588 108),(R (R Z5564 u60 60) u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1659,(R Z6182 u75 75),Z1659,Z1659⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7221 u75 75),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4883⟩,⟨⟨Z899,(R Z5669 u100 100),Z899,Z899⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6404,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3388,(R Z7525 u28 28),Z3388,Z3388⟩,(R Z5054 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5376,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1174 71),(R Z5827 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2346 u105 105) u110 110),Z6800,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z4320⟩,⟨⟨(R u71 Z367 71),Z5485,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1426,Z6026,Z1426,Z1426⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7000 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4803⟩,⟨⟨Z652,(R (R Z5585 u93 93) u127 127),Z652,Z652⟩,⟨Z1726,(R Z6236 u80 80),Z1726,Z1726⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7295 u80 80),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,Z4944⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5697 u100 100) u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1977,Z6452,Z1977,Z1977⟩,⟨Z3449,(R Z7591 u28 28),Z3449,Z3449⟩,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5401 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1223,(R Z5847 u117 117),Z1223,Z1223⟩,⟨Z2507,Z6855,Z2507,Z2507⟩,(R Z4488 u100 100)⟩,⟨⟨Z461,(R (R Z5508 u60 60) u127 127),Z461,Z461⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6080,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2842,Z7059,Z2842,Z2842⟩,Z4835⟩,⟨⟨Z771,(R Z5616 u127 127),Z771,Z771⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6306 u80 80),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u126 Z3301 126),Z7387,(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R Z4977 u60 60) u93 93)⟩,⟨⟨(R u84 Z1008 84),(R Z5715 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2035,Z6516,Z2035,Z2035⟩,⟨Z3522,Z7652,Z3522,Z3522⟩,Z5258⟩⟩,⟨⟨⟨Z267,(R (R Z5419 u93 93) u100 100),Z267,Z267⟩,⟨(R u121 Z1277 121),(R Z5866 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6893,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4737 u93 93)⟩,⟨⟨Z487,(R (R (R Z5530 u60 60) u93 93) u100 100),Z487,Z487⟩,⟨(R (R Z1603 u93 93) u127 127),Z6126,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2910 116),(R (R Z7134 u28 28) u111 111),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4857 u60 60)⟩,⟨⟨(R u65 Z845 65),Z5644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,Z6354,Z1898,Z1898⟩,⟨Z3326,(R Z7456 u80 80),Z3326,Z3326⟩,(R Z5019 u60 60)⟩,⟨⟨(R Z1070 u93 93),(R Z5764 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2078 u100 100),Z6584,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3754,(R Z7743 u28 28),Z3754,Z3754⟩,(R Z5303 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5357 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),(R (R Z5785 u117 117) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 Z2281 108),(R Z6738 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z4092⟩,⟨⟨(R u71 Z322 71),(R (R Z5452 u60 60) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5988,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6953,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4787 u100 100)⟩,⟨⟨Z609,(R (R Z5570 u60 60) u93 93),Z609,Z609⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6192 u75 75),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2960 121),(R (R Z7249 u28 28) u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4889⟩,⟨⟨(R u84 Z904 84),(R Z5684 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,(R Z6412 u28 28),Z1957,Z1957⟩,⟨Z3415,Z7533,Z3415,Z3415⟩,Z5201⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5380 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1197,(R (R Z5833 u60 60) u117 117),Z1197,Z1197⟩,⟨Z2415,(R Z6819 u28 28),Z2415,Z2415⟩,(R Z4364 u60 60)⟩,⟨⟨(R u1 Z392 1),(R Z5492 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1432,Z6040,Z1432,Z1432⟩,⟨(R u126 Z2813 126),Z7008,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4813 u93 93)⟩,⟨⟨Z663,(R (R Z5594 u100 100) u117 117),Z663,Z663⟩,⟨Z1744,Z6252,Z1744,Z1744⟩,⟨(R u126 Z3200 126),(R Z7302 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4949⟩,⟨⟨(R Z969 u67 67),(R (R Z5701 u100 100) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),Z6472,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3472,Z7597,Z3472,Z3472⟩,Z5239⟩⟩,⟨⟨⟨Z141,(R Z5406 u60 60),Z141,Z141⟩,⟨Z1232,(R (R Z5852 u60 60) u127 127),Z1232,Z1232⟩,⟨(R u57 Z2518 57),Z6869,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4548 u60 60)⟩,⟨⟨Z472,(R Z5514 u93 93),Z472,Z472⟩,⟨Z1553,Z6098,Z1553,Z1553⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7072 u28 28) u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4839 u100 100)⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5629,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R (R (R (R Z1843 u35 35) u44 44) u52 52) u164 164),(R Z6316 u80 80),(R (R (R (R Z1843 u35 35) u44 44) u52 52) u164 164),(R (R (R (R Z1843 u35 35) u44 44) u52 52) u164 164)⟩,⟨(R u126 Z3305 126),(R Z7417 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4986⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5731 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2042,(R Z6534 u28 28),Z2042,Z2042⟩,⟨Z3547,(R Z7688 u28 28),Z3547,Z3547⟩,Z5271⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z5426 u93 93),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5871 u60 60) u117 117) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2611,Z6900,Z2611,Z2611⟩,Z4743⟩,⟨⟨Z491,(R Z5539 u93 93),Z491,Z491⟩,⟨Z1614,Z6134,Z1614,Z1614⟩,⟨(R u116 Z2916 116),Z7140,(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4863⟩,⟨⟨(R u65 Z853 65),(R (R Z5649 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R Z6362 u28 28),Z1919,Z1919⟩,⟨Z3355,(R Z7474 u80 80),Z3355,Z3355⟩,Z5031⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5768,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z6608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3824,(R Z7762 u28 28),Z3824,Z3824⟩,(R (R Z5309 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5361 u60 60) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1158 71),Z5817,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2308,(R (R Z6754 u28 28) u75 75),Z2308,Z2308⟩,(R Z4116 u60 60)⟩,⟨⟨(R u71 Z330 71),Z5465,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1391 u75 75) u123 123),Z5998,(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6976,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4794⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z5576 u93 93) u127 127),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6202 u75 75),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7256 u28 28) u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4896 u60 60)⟩,⟨⟨Z908,(R (R Z5689 u100 100) u117 117),Z908,Z908⟩,⟨Z1966,Z6428,Z1966,Z1966⟩,⟨Z3427,Z7552,Z3427,Z3427⟩,Z5209⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5393 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5837 u60 60) u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2454,(R Z6839 u28 28),Z2454,Z2454⟩,(R Z4396 u93 93)⟩,⟨⟨(R u65 Z421 65),(R Z5498 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1437 84),Z6050,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2821 u117 117),(R Z7047 u75 75),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z683,Z5598,Z683,Z683⟩,⟨Z1757,Z6276,Z1757,Z1757⟩,⟨Z3228,Z7337,Z3228,Z3228⟩,Z4953⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5705 u60 60) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6494 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3498,Z7618,Z3498,Z3498⟩,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z5410 u60 60),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1244 57),(R Z5856 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4636 u117 117)⟩,⟨⟨Z479,(R (R Z5519 u60 60) u93 93),Z479,Z479⟩,⟨Z1566,Z6108,Z1566,Z1566⟩,⟨(R (R Z2877 u117 117) u127 127),Z7089,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u1 Z814 1),Z5633,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R Z6330 u80 80),Z1876,Z1876⟩,⟨Z3318,(R (R Z7444 u28 28) u80 80),Z3318,Z3318⟩,(R Z4990 u127 127)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5741 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z2054 u8 8),(R Z6550 u28 28),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z3609,Z7697,Z3609,Z3609⟩,Z5285⟩⟩,⟨⟨⟨Z291,(R (R Z5430 u93 93) u127 127),Z291,Z291⟩,⟨Z1322,Z5958,Z1322,Z1322⟩,⟨(R (R (R Z2634 u35 35) u52 52) u179 179),Z6920,(R (R (R Z2634 u35 35) u52 52) u179 179),(R (R (R Z2634 u35 35) u52 52) u179 179)⟩,(R Z4747 u117 117)⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R Z5548 u93 93),(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨Z1637,Z6152,Z1637,Z1637⟩,⟨(R u116 Z2923 116),(R Z7176 u75 75),(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4867 u127 127)⟩,⟨⟨Z873,(R Z5658 u100 100),Z873,Z873⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨Z3373,(R Z7491 u28 28),Z3373,Z3373⟩,(R Z5035 u127 127)⟩,⟨⟨Z1082,(R Z5772 u60 60),Z1082,Z1082⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6628,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3976,Z7782,Z3976,Z3976⟩,(R Z5323 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5370,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),Z5823,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6783 u28 28) u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4228⟩,⟨⟨(R u71 Z361 71),(R Z5471 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1422 84),Z6010,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2735,(R Z6992 u28 28),Z2735,Z2735⟩,(R Z4798 u127 127)⟩,⟨⟨(R Z646 u93 93),(R (R Z5581 u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1718,(R (R Z6222 u75 75) u111 111),Z1718,Z1718⟩,⟨(R u57 Z3031 57),(R Z7267 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4903 u60 60) u127 127)⟩,⟨⟨Z917,(R Z5693 u100 100),Z917,Z917⟩,⟨Z1973,(R Z6440 u111 111),Z1973,Z1973⟩,⟨Z3443,(R Z7578 u28 28),Z3443,Z3443⟩,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5397,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1213 84),(R Z5843 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z6845 u28 28) u111 111),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z452,(R (R Z5504 u60 60) u117 117),Z452,Z452⟩,⟨Z1458,Z6058,Z1458,Z1458⟩,⟨Z2830,Z7055,Z2830,Z2830⟩,Z4828⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5610,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1761 u100 100),(R Z6296 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7364,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,(R Z4965 u127 127)⟩,⟨⟨(R u84 Z1004 84),Z5710,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6502,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3505,(R Z7644 u28 28),Z3505,Z3505⟩,(R (R Z5254 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5414 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1265 121),(R Z5860 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,(R (R Z4716 u60 60) u117 117)⟩,⟨⟨Z483,(R (R Z5526 u93 93) u100 100),Z483,Z483⟩,⟨Z1585,Z6116,Z1585,Z1585⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7122,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z4849⟩,⟨⟨(R u1 Z828 1),(R Z5639 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1893 u5 5),(R Z6346 u80 80),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z3322,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3322,Z3322⟩,Z5013⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5751 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2071,(R Z6566 u28 28),Z2071,Z2071⟩,⟨Z3663,(R Z7735 u28 28),Z3663,Z3663⟩,Z5292⟩⟩,⟨⟨⟨Z295,Z5437,Z295,Z295⟩,⟨(R Z1339 u94 94),Z5968,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6927,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z4769⟩,⟨⟨Z548,(R Z5560 u93 93),Z548,Z548⟩,⟨(R Z1654 u94 94),(R (R Z6174 u75 75) u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2941 57),(R (R Z7197 u75 75) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4879 u117 117)⟩,⟨⟨(R Z887 u20 20),(R (R Z5662 u100 100) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1937,(R Z6390 u111 111),Z1937,Z1937⟩,⟨Z3382,(R Z7512 u28 28),Z3382,Z3382⟩,(R Z5040 u60 60)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5777 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2187 u105 105) u110 110),Z6670,(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,⟨Z4020,(R Z7795 u111 111),Z4020,Z4020⟩,(R (R Z5338 u60 60) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27045 ok27045)
