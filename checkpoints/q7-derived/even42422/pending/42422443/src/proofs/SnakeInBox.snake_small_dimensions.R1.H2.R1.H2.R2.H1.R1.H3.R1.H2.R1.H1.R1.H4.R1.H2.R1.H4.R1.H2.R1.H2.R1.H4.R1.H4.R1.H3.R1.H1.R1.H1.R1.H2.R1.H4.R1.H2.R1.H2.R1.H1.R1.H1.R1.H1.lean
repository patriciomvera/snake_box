import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s34487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 1062958370958917700) (lf 57349)) (node (lf 101716705222821) (lf 878304193998700596) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 9297915703657241051164) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 135804450734140) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6198790635083801870468) (lf 3375485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416605737) (lf 123158725681248) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038151) (lf 1144024267119116318) (lf 14967038151) (lf 14967038151)) (node (lf 16980549861) (lf 90169349013516) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 1035935126880305176) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 1144040758518464614) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344076) (lf 9371954890327439704108) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1139548161054703836) (lf 129752707727386) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297089473536049180) (lf 783718703467708456) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8523341883) (lf 131953476108340) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 9372063005305799114848) (lf 134706081079461) (lf 134706081079461)) (node (lf 3416479) (lf 84666959233050) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3244369) (lf 1153030364848586822) (lf 1335431)) (node (lf 1342130966965354530) (lf 1116991672963498036) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15906480269) (lf 1080962877084827676) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017742) (lf 76974940848136) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7526974222789667537028) (lf 86871083409438) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 1026937272601968724) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950549) (lf 8264979106917989695528) (lf 16711950549) (lf 16711950549)) (node (lf 8658034805) (lf 8117261023746805940236) (lf 8658034805) (lf 8658034805))) (node (node (lf 120407194837147) (lf 837755301926486044) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526441) (lf 783712106733486108) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 9297996781644673400884) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 11811815472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414891845003001860) (lf 1026927928699289640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592305) (lf 1144019868133081152) (lf 4362592305) (lf 4362592305)) (node (lf 1108016365720846502) (lf 990866692798906376) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522841) (lf 8781650062872800903194) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122437) (lf 3293533) (lf 1122437) (lf 1122437)) (node (lf 59927477755949) (lf 131953878720570) (lf 59927477755949) (lf 59927477755949)) (node (lf 22549364817) (lf 1035937875927810076) (lf 22549364817) (lf 22549364817)) (node (lf 1007699) (lf 122054918258696) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 116561319952468) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 1117010364661170262) (lf 417811) (lf 417811)) (node (lf 6241869907) (lf 1080987067146305576) (lf 6241869907) (lf 6241869907)) (node (lf 16980598971) (lf 891789696731414540) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878285) (lf 1134992877333479452) (lf 4093878285) (lf 4093878285)) (node (lf 1126004372998078618) (lf 1144001176435408926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 9150593972437638709312) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926620958785) (lf 14764703812) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125906229436549) (lf 109964250415148) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 1135030261064368224) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876643) (lf 12013928496) (lf 876643) (lf 876643)) (node (lf 3457321) (lf 8191345250811324891172) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188963496369373188) (lf 3309935) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433647) (lf 1026927930309902400) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 1080989265364287516) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 891787497708158984) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838675991) (lf 711652313336627224) (lf 5838675991) (lf 5838675991)) (node (lf 516119) (lf 1144037459983581280) (lf 516119) (lf 516119)) (node (lf 1810525) (lf 7822257251347178405932) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1152998479011381260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122056462254230) (lf 1008913529518686238) (lf 122056462254230) (lf 122056462254230)) (node (lf 68723839311901) (lf 864785696119324716) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772459235) (lf 131956832010342) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751809) (lf 122060555403356) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11745419399) (lf 878307492130979886) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 6198817663272125448220) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873069) (lf 16577822828) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522869) (lf 1071953475720052784) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286727) (lf 3342661) (lf 122052099571780) (lf 286727)) (node (lf 6789194545579406164104) (lf 109964250480692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695939) (lf 900814493943431196) (lf 1695939) (lf 1695939)) (node (lf 13503584176538450182222) (lf 12013142084) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7379454317793767399558) (lf 3359103) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369129474381414440) (lf 126457260564582) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9076798001593970114710) (lf 6862963506918730334248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 108861046964236) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253513) (lf 1116999920173121560) (lf 1253513) (lf 1253513)) (node (lf 3825639449) (lf 138554572365948) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 9298276000423524368428) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023726655) (lf 11006345252) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 303139) (lf 837761898996252712) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 1008908580776837178) (lf 12953575611) (lf 12953575611)) (node (lf 134155788370084) (lf 9298194966416557129828) (lf 134155788370084) (lf 134155788370084)) (node (lf 3211529) (lf 1071941381091983386) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3375445) (lf 8781650087062056714310) (lf 1597579)) (node (lf 3288702989) (lf 1144013270727770164) (lf 3288702989) (lf 3288702989)) (node (lf 6376005711) (lf 8412553052910864777244) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 630578719991365640) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 97316510998665) (lf 94567664803884) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607913) (lf 131955624009812) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852185) (lf 1080969474959999016) (lf 16711852185) (lf 16711852185)) (node (lf 16712114361) (lf 738667308729532428) (lf 16712114361) (lf 16712114361))) (node (node (lf 6862900449933387776138) (lf 109961632899100) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622825) (lf 963856091828633628) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 1080969476167958586) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 130853695766576) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517145063587) (lf 131954482937896) (lf 99517145063587) (lf 99517145063587)) (node (lf 8657575997) (lf 16107765904) (lf 8657575997) (lf 8657575997)) (node (lf 8121016421) (lf 9396215820) (lf 8121016421) (lf 8121016421)) (node (lf 3277083) (lf 8117360116132747804708) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 59926403915789) (lf 1135009370007896122) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 1144024266984898588) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 6051225685288554807304) (lf 2007267) (lf 2007267))) (node (node (lf 14295474329) (lf 125353990381668) (lf 14295474329) (lf 14295474329)) (node (lf 1466515) (lf 1144031962425442390) (lf 1466515) (lf 1466515)) (node (lf 6107586587) (lf 9298194933431208296488) (lf 6107586587) (lf 6107586587)) (node (lf 16846250171) (lf 891789696731480076) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361549) (lf 756691608145297438) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 837761899331797032) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 1135039060378615872) (lf 6510321745) (lf 6510321745)) (node (lf 141304359002361) (lf 17180917828) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412526037914533249156) (lf 1026915282369413164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 1144039659342381156) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 16577511494) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 891809487940780080) (lf 3309867) (lf 3309867)))) (node (node (node (lf 84122371432583) (lf 3424627) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403519221927) (lf 131954483134528) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810645) (lf 9150620974244193681436) (lf 1810645) (lf 1810645)) (node (lf 8121131093) (lf 990866690986770440) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671562903) (lf 864774700667502616) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 131956697292900) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 8265006130714777223212) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 8707863078881247084556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581552459926) (lf 1035935127282958366) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570745373) (lf 131952939237420) (lf 68723570745373) (lf 68723570745373)) (node (lf 8634112179769926238370) (lf 139654084493438) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956250849) (lf 129757271130206) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1384489) (lf 1026916381881040942) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 9150296715071022415900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057823917) (lf 17181335680) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522871) (lf 120952453627964) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 1071977664975962180) (lf 548899)) (node (lf 828759099802173576) (lf 1008905281906409524) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794243) (lf 8486276978811053899804) (lf 1794243) (lf 1794243)) (node (lf 140203907735787) (lf 130849266237491) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 97318524493969) (lf 136352865214584) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150809) (lf 8412490009113151242280) (lf 14430150809) (lf 14430150809)) (node (lf 1040503) (lf 129751768203276) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 1144021517937393688) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 1135043454868357240) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 1080969475362652206) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457101795695841518534718) (lf 120957285662756) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1017911383462019235) (lf 109964250382376) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325103) (lf 1135009370343440442) (lf 12819325103) (lf 12819325103)) (node (lf 7449927779) (lf 1135043461646352504) (lf 7449927779) (lf 7449927779)) (node (lf 3195149) (lf 999883785980379162) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 1062971565098647632) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 109964250529850) (lf 7315234853) (lf 7315234853)) (node (lf 7449862223) (lf 900825489059872796) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363505) (lf 84671522357256) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11812348044) (lf 107214061830190) (lf 11812348044) (lf 11812348044)) (node (lf 8855301943827497320616) (lf 1008923973604081750) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711753881) (lf 1035937876733116456) (lf 16711753881) (lf 16711753881)) (node (lf 8523849851) (lf 8781388846397831544844) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618172539877081226) (lf 1026906486276390940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124059) (lf 131951865495580) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161194654) (lf 8486511182484352008250) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 655420) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 99517413531813) (lf 1135014319756378152) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575985) (lf 1008922874427998292) (lf 8657575985) (lf 8657575985)) (node (lf 197918938923048) (lf 1112497969007476748) (lf 197918938923048) (lf 197918938923048)) (node (lf 3522847) (lf 990882084149493796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577741) (lf 109964048818240) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 8412679153700431380508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 738665110243147784) (lf 2023651) (lf 2023651))) (node (node (lf 810733705035399300) (lf 16107724944) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11363716799950966136882) (lf 1035951068926492768) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 8264925065921484406828) (lf 16846135515) (lf 16846135515)) (node (lf 70926889607277) (lf 891789697402585100) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 120956816408716) (lf 837756401438113822) (lf 120956816408716) (lf 120956816408716)) (node (lf 33539064438813) (lf 1026913083681701928) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490653) (lf 1144031966519083094) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969585) (lf 129755660517446) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 3154452519) (lf 131954482970668) (lf 3154452519) (lf 3154452519)) (node (lf 1459221260487139394) (lf 138554572406908) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68726792429613) (lf 2023504) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211569) (lf 1062946276330995760) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (node (lf 130853696299174) (lf 1135014321366990912) (lf 130853696299174) (lf 130853696299174)) (node (lf 52232641470535) (lf 1080956280149180446) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 8781541966586139164680) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 1135032459752079460) (lf 1466535) (lf 1466535)) (node (lf 12839366271999406669852) (lf 9298023798844391161900) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719085) (lf 90170288537626) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362330137) (lf 1116979578335592478) (lf 4362330137) (lf 4362330137)) (node (lf 95509714830349899516968988) (lf 864786795630952494) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162520101) (lf 1080987070233313366) (lf 59930162520101) (lf 59930162520101)) (node (lf 9482770506747171700960) (lf 140753461313646) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 3288670245) (lf 131953073414190) (lf 3288670245) (lf 3288670245)) (node (lf 13490503816) (lf 900812294920142876) (lf 13490503816) (lf 13490503816)) (node (lf 139104127590605) (lf 98416626008090) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309885) (lf 990900775847247932) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1071986461069115460) (lf 1335429)) (node (lf 7181131823) (lf 1035926879670681652) (lf 7181131823) (lf 7181131823)) (node (lf 1925259) (lf 900815593455075356) (lf 1925259) (lf 1925259)) (node (lf 140203907735727) (lf 135802974240838) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1206988891270258692) (lf 107212585435160) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132503030849681) (lf 139651399532611) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868617) (lf 8264925063722461151272) (lf 16711868617) (lf 16711868617)) (node (lf 2089207) (lf 693631312455745548) (lf 2089207) (lf 2089207))) (node (node (lf 10404369013426501156891) (lf 774704907143184412) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526453) (lf 1144052853146370172) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 1080987067548958766) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 140748495257636) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894308389) (lf 963877533915988008) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 1035933477075992640) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 806234502379896840) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 999883785980477466) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 8781650099156684619868) (lf 2483134469)) (node (lf 33538393350181) (lf 1026922978950807610) (lf 33538393350181) (lf 33538393350181)) (node (lf 184724396580942) (lf 9371810766343270563868) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731837104) (lf 9127362568) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812127763) (lf 105562781081664) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827363070096) (lf 1035945571368353878) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117015867253129368) (lf 1144024267790204968) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523833403) (lf 792710505600253964) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241361947) (lf 131951865454620) (lf 6241361947) (lf 6241361947)) (node (lf 104466155454618) (lf 963857191340261406) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843297) (lf 1008916280579457088) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 15972810812) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229469349) (lf 878304193461829676) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624272048) (lf 1144031962760986710) (lf 106115624272048) (lf 106115624272048)) (node (lf 893035) (lf 1062947927746248716) (lf 893035) (lf 893035)) (node (lf 3195173) (lf 1062939679261229092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (node (lf 1062946280693858444) (lf 963877535526600768) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509879364) (lf 1080987066340999196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056371) (lf 792708305771692040) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519223940) (lf 138551552508028) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16443154597) (lf 1117015862219309152) (lf 16443154597) (lf 16443154597)) (node (lf 14967070875) (lf 900818893063749676) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 9445624755439914237964) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10551960982613777399830) (lf 109964250300446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738221977629) (lf 1134999474738790440) (lf 35738221977629) (lf 35738221977629)) (node (lf 1859683) (lf 1035953272043389028) (lf 1859683) (lf 1859683)) (node (lf 141304358904001) (lf 14898937936) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11745435815) (lf 1135014320024813612) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504854511682) (lf 1144052853481914492) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788191944845590572) (lf 14899634270) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375413) (lf 8191246178216592326704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 116561655914580) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 9371783745845017919518) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980582645) (lf 9445723832432693313544) (lf 16980582645) (lf 16980582645))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 131956831969382) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 1117002670294368300) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 108861986488346) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509797401) (lf 1144001176099864606) (lf 6509797401) (lf 6509797401)) (node (lf 4362592287) (lf 837768496401563700) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1117024664016584800) (lf 6778560549) (lf 6778560549)) (node (lf 9482770504547611443392) (lf 8191093043734633545754) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 89462576903014139050622984) (lf 1135002772938129454) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 876611) (lf 8412471988117571960860) (lf 876611) (lf 876611)) (node (lf 9298240007368016167116) (lf 1112510065246175268) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3440961) (lf 1153051255569743932) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 1071965570347876420) (lf 155653)) (node (lf 97318121808009) (lf 864790093830291508) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794253) (lf 6641602571436743295004) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 108856349327411) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369121227842879528) (lf 125357748478052) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967038103) (lf 1117024659587399710) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 96766418878476) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253527) (lf 131951597019160) (lf 1253527) (lf 1253527)) (node (lf 1515577) (lf 1144040762276560998) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 8486529189186280128556) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609204256988) (lf 130852219371546) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1297089473536049176) (lf 878297596123529256) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4228243487) (lf 1135006071808557108) (lf 4228243487) (lf 4228243487)) (node (lf 134156258156770) (lf 9372081019704308629600) (lf 134156258156770) (lf 134156258156770)) (node (lf 3514795) (lf 990876586591354906) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3260753) (lf 8191345269503022563398) (lf 1597575)) (node (lf 1417261) (lf 1116999922052169780) (lf 1417261) (lf 1417261)) (node (lf 129757137707148) (lf 7084387479601361141788) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372026984762366017710) (lf 5682227753418909384712) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7527046280383705464964) (lf 107212988088350) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 1026937276360065108) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101239449) (lf 1080966176425066536) (lf 15101239449) (lf 15101239449)) (node (lf 8658034745) (lf 8191048000041778364428) (lf 8658034745) (lf 8658034745))) (node (node (lf 120409073885339) (lf 878304192388087836) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526425) (lf 810733704497758236) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 1080969475765305396) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106334) (lf 120958090969136) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044026257412) (lf 1035920282600914984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8657575999) (lf 123158725263456) (lf 8657575999) (lf 8657575999)) (node (lf 1108012517094375590) (lf 1071931486091722760) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162395) (lf 792723698934480932) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 131954483085370) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 131954818383900) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 129751499767816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147957907) (lf 117660831580246) (lf 12147957907) (lf 12147957907)) (node (lf 1482931) (lf 1117010368419266646) (lf 1482931) (lf 1482931)) (node (lf 8255152219) (lf 9298167911833444024360) (lf 8255152219) (lf 8255152219)) (node (lf 17114816747) (lf 990868890009960460) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241361933) (lf 1135014318951071772) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026805) (lf 774711504548495400) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338129) (lf 9298167925027583557696) (lf 6510338129) (lf 6510338129)) (node (lf 14167680482238421270592) (lf 14898937924) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 6641602578041397330052) (lf 954870334929666092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441873584) (lf 1144037460319125600) (lf 140750441873584) (lf 140750441873584)) (node (lf 1007723) (lf 1466428) (lf 1007723) (lf 1007723)) (node (lf 3522857) (lf 9445723847825856102436) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1188972292462395396) (lf 3482023) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7449485359) (lf 1035933476740448320) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 9150611967044938924060) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 990866690986704904) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 756688309610414104) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 1144037463741677664) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605909) (lf 9150422824656682041388) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 8191345237617185357836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581552459926) (lf 1026907585788018718) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33538661785629) (lf 109962706681900) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772475619) (lf 1117019164847833190) (lf 15772475619) (lf 15772475619)) (node (lf 141304224686305) (lf 129757136912476) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503581351) (lf 109964250431534) (lf 15503581351) (lf 15503581351)) (node (lf 118210990497927) (lf 7895918118056491204636) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639781) (lf 15973376110) (lf 139104127639781) (lf 139104127639781)) (node (lf 3359031) (lf 8191345257408394657840) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 140746078945348) (lf 548871)) (node (lf 828759099802173604) (lf 954862086377865268) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794255) (lf 7822194192156302082076) (lf 1794255) (lf 1794255)) (node (lf 13503516619794991923246) (lf 120952453627955) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524526761) (lf 16107765899) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101255893) (lf 7084324435803647606824) (lf 15101255893) (lf 15101255893)) (node (lf 16443416757) (lf 9395896332) (lf 16443416757) (lf 16443416757))) (node (node (lf 1515673) (lf 1134990678310223896) (lf 1515673) (lf 1515673)) (node (lf 8120639541) (lf 138554572824700) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 9372062976718496792620) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747998) (lf 11006410788) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11208532131) (lf 864783496760524840) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 1026922979286351930) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 9371981942711529554020) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227913) (lf 891797393312874522) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3391829) (lf 9445732873716808532038) (lf 1335443)) (node (lf 7315267629) (lf 1144021519816441908) (lf 7315267629) (lf 7315267629)) (node (lf 7449747535) (lf 8486340029205837201436) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 8117197971152999383048) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 96766755176584) (lf 107213927612460) (lf 96766755176584) (lf 96766755176584)) (node (lf 132503030800529) (lf 1117009265149542484) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950537) (lf 954873083440300072) (lf 16711950537) (lf 16711950537)) (node (lf 17249018041) (lf 738667309266403340) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043492070650799079562) (lf 109964250284060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 1008892088102420508) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 9298023806540972556346) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 140749300564016) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905424130211) (lf 1116985075893731368) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362543153) (lf 136352864796792) (lf 4362543153) (lf 4362543153)) (node (lf 6913040425) (lf 16577036300) (lf 6913040425) (lf 6913040425)) (node (lf 3293467) (lf 8191147092427720228900) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 1135014320964337722) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698602707) (lf 8412670146501176623132) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 693629113432489992) (lf 2007251) (lf 2007251))) (node (node (lf 12147957893) (lf 125357412974692) (lf 12147957893) (lf 12147957893)) (node (lf 1482805) (lf 1144031966183538774) (lf 1482805) (lf 1482805)) (node (lf 8255135771) (lf 9371981909726180720680) (lf 8255135771) (lf 8255135771)) (node (lf 16846119099) (lf 76971183210508) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345243) (lf 878294296917508126) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504365) (lf 864783497096069160) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838173) (lf 1144046259633373248) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002353) (lf 13288210502) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526040113556504708) (lf 1026927928967725100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 131956831551590) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 655411) (lf 16040943843) (lf 16040943843)) (node (lf 3326251) (lf 96762392510512) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92918464454791) (lf 3506547) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458762415) (lf 1116998270033264704) (lf 131404458762415) (lf 131404458762415)) (node (lf 2007253) (lf 9298194926834138529820) (lf 2007253) (lf 2007253)) (node (lf 8121131061) (lf 999873890375729160) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893319) (lf 878307490654584856) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 131956697751652) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 8486367059599694495788) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768237) (lf 8781650055176219508748) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2080612377) (lf 131951999672350) (lf 2080612377) (lf 2080612377)) (node (lf 95507501207548606221221916) (lf 1116987275252531244) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876069) (lf 1135043458961997944) (lf 1876069) (lf 1876069)) (node (lf 141303956250817) (lf 130856782774366) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 3288670247) (lf 1026927929101942830) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 9371657643955939688476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091597) (lf 17181892736) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359035) (lf 129749620391996) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1153042459476590660) (lf 1106053)) (node (lf 828759099802157192) (lf 1008913530995081268) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925315) (lf 9150359765465805717532) (lf 1925315) (lf 1925315)) (node (lf 140203907735783) (lf 130853897093188) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 147336437276676) (lf 3211649) (lf 147336437276676) (lf 147336437276676)) (node (lf 132503030849705) (lf 138551888011388) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255881) (lf 8486276985408123666472) (lf 15101255881) (lf 15101255881)) (node (lf 974951) (lf 130851279847436) (lf 974951) (lf 974951))) (node (node (lf 50031738724379) (lf 878288799225069596) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825541145) (lf 1135043458626453624) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 1008916279371497518) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985967) (lf 122056797306916) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1351717) (lf 954855489308098600) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 109964048859200) (lf 12819325087) (lf 12819325087)) (node (lf 6913024071) (lf 1144050660901109880) (lf 6913024071) (lf 6913024071)) (node (lf 3244301) (lf 1153006175592677402) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3408215) (lf 1071978764487606352) (lf 872488965)) (node (lf 4094009357) (lf 963877535123947578) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 8412580074508629049372) (lf 14966972615) (lf 14966972615)) (node (lf 141303419347121) (lf 90169080578056) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11812348040) (lf 107214464483380) (lf 11812348040) (lf 11812348040)) (node (lf 8855234388183685070992) (lf 1008923977362178134) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867253227720) (lf 131954818482216) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615723) (lf 9445471633052583362572) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 1026927927893983260) (lf 1286173) (lf 1286173)) (node (lf 8254890043) (lf 1116978479159509020) (lf 8254890043) (lf 8254890043)) (node (lf 9371954918371161129118) (lf 8486529196882861523002) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 14764703804) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 95119098552453) (lf 1144006673658003496) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 1135023663994601556) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 197920146898984) (lf 98415686582284) (lf 197920146898984) (lf 197920146898984)) (node (lf 3211553) (lf 1062939679261163556) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 109964250579008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 9150548916650155622428) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 738665111048454152) (lf 2023603) (lf 2023603))) (node (node (lf 954848893111255172) (lf 136349106659448) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11363716797751741530148) (lf 1035951072684589152) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853147) (lf 1080959579623637036) (lf 14832853147) (lf 14832853147)) (node (lf 68727731888189) (lf 8117459182130410602508) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1302559) (lf 864777999202385950) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 1035920282936459304) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821471) (lf 131956429357152) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969569) (lf 130855172161606) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6912548903) (lf 1116987274916986924) (lf 6912548903) (lf 6912548903)) (node (lf 1459212463387459588) (lf 139654084034686) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441399517284) (lf 14764703795) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244337) (lf 1071953475719954480) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110512261111943) (lf 3408249) (lf 110512261111943) (lf 110512261111943)) (node (lf 130854635831471) (lf 1144019867797536832) (lf 130854635831471) (lf 130854635831471)) (node (lf 52232641372183) (lf 7895981169550786134046) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 8191345235418162102280) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 963853892469833752) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 1135032463510175844) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861148) (lf 9371810775139363586092) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 96767358402586) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509813785) (lf 1116999920575774750) (lf 6509813785) (lf 6509813785)) (node (lf 1564735) (lf 1008901983707070510) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 9150621006130030886998) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506747171700928) (lf 6493992588950267789338) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 2751766537) (lf 131954482987054) (lf 2751766537) (lf 2751766537)) (node (lf 745551) (lf 7822176177757792567324) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 1062947928685772826) (lf 139104127590573) (lf 139104127590573)) (node (lf 3350935) (lf 1062958370958917692) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 990900775847329862) (lf 1597573)) (node (lf 1342104577880981538) (lf 1035935128759353396) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8634058124478226382986) (lf 8412499009715336232988) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507191861423) (lf 1112510067527876678) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 95118293082253) (lf 85771571781660) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766697) (lf 139651400097918) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430052505) (lf 1080959579355201576) (lf 14430052505) (lf 14430052505)) (node (lf 2023655) (lf 693631312992616460) (lf 2023655) (lf 2023655))) (node (node (lf 10404369013426366930962) (lf 878296495806578716) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622761) (lf 1144052856904466556) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 1144046258425413678) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358756543) (lf 11811651632) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894341157) (lf 1008898684836642856) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 131954281414720) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526599) (lf 98415417982984) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375385) (lf 1071941381092147226) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 9445732885811436437596) (lf 4630618117)) (node (lf 26941055082509) (lf 1026927929907249210) (lf 26941055082509) (lf 26941055082509)) (node (lf 184724396580942) (lf 954873082634993692) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663541424) (lf 108860778528776) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1237139) (lf 107215269789760) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 1035945575126450262) (lf 1466419) (lf 1466419)) (node (lf 1117015867118911640) (lf 8265096200508301541416) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114833147) (lf 8117360102938608271372) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537051025421) (lf 131954482839580) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451705688242) (lf 1008893187614048286) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332690051153) (lf 131954818678848) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590881) (lf 17180917820) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125905424130181) (lf 864785695783780396) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231119024) (lf 1026943870007279712) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449960547) (lf 10335182874) (lf 7449960547) (lf 7449960547)) (node (lf 3227941) (lf 1071946878650187812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 129754184654988) (lf 1008911878976176192) (lf 129754184654988) (lf 129754184654988)) (node (lf 1531287651155091538) (lf 9150593952646429409308) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1859795) (lf 792708306576998408) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519273092) (lf 139647641542782) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1098979476296319140) (lf 1117015865977405536) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569883) (lf 9297969755648862617644) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 990868890010124300) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076311) (lf 963857191004717086) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311925) (lf 783720902826508332) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 131956697792612) (lf 6913040483) (lf 6913040483)) (node (lf 141304358772929) (lf 15838576720) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11342766215) (lf 1144008872681259052) (lf 11342766215) (lf 11342766215)) (node (lf 12027664488512300269574) (lf 1080956279746527256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399468076) (lf 15838576691) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3391797) (lf 8707755012281399296048) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189365801) (lf 117661167083606) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248573974) (lf 8265006123018195828766) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 8781650052977196253192) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 1026904287253135384) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 1117019164512288870) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 8265105209906579554348) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975724) (lf 10335420442) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6510092317) (lf 1144021518340046878) (lf 6510092317) (lf 6510092317)) (node (lf 8523358271) (lf 864790094165835828) (lf 8523358271) (lf 8523358271)) (node (lf 59930162274341) (lf 1135039062526099552) (lf 59930162274341) (lf 59930162274341)) (node (lf 9482761497348356702400) (lf 792718201376342042) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 97318121824421) (lf 1135014320159031342) (lf 97318121824421) (lf 97318121824421)) (node (lf 876635) (lf 8486258964412544385052) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 1112511164757819428) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522881) (lf 108857020432452) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 1153030364848504900) (lf 286725)) (node (lf 101716168319113) (lf 878307492533633076) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925325) (lf 6862963500321660567580) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 108863664209988) (lf 1957999) (lf 1957999))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369129474381430828) (lf 125357748936804) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430036119) (lf 1144046257351671838) (lf 14430036119) (lf 14430036119)) (node (lf 16980549813) (lf 9395732492) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893321) (lf 131954482806808) (lf 10268893321) (lf 10268893321)) (node (lf 4362543157) (lf 136355549110392) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 9150611975841031946284) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2089087) (lf 140747824168986) (lf 2089087) (lf 2089087))) (node (node (lf 1297089473536032792) (lf 810740301231980584) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523341871) (lf 864793392700719162) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 1080990369707769956) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 999883785980313626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3293521) (lf 9445723866517553774662) (lf 1204363)) (node (lf 3288703013) (lf 1135006071473012788) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 900822190524940316) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 630578718649188360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7527046286980976582794) (lf 92368641548328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030833297) (lf 1035944471856726100) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711852233) (lf 9297996775047603634216) (lf 16711852233) (lf 16711852233)) (node (lf 13872528070710259515448) (lf 8707556834106585333772) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102815008776339) (lf 864776899690758172) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 837755302262030364) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 9298023803242437673012) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099734106302) (lf 122057602613296) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044227608580) (lf 1035935127954047016) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575921) (lf 125357748519012) (lf 4362575921) (lf 4362575921)) (node (lf 1108016365720617126) (lf 9395658764) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195163) (lf 7305703376888051138596) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3162463) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 1116994971498381370) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 1117002669220626460) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 130851011411976) (lf 2023669) (lf 2023669))) (node (node (lf 12147990675) (lf 123154967126112) (lf 12147990675) (lf 12147990675)) (node (lf 1532083) (lf 1135024763170685014) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 1080989266169593896) (lf 6241869851) (lf 6241869851)) (node (lf 17114816731) (lf 1071933684510588940) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241624093) (lf 1144000076588236828) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026797) (lf 783718703803252776) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838175) (lf 9371954901322555981888) (lf 8657838175) (lf 8657838175)) (node (lf 14167680482238152835136) (lf 15838576708) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 8412526040113757855906) (lf 963877534184423468) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1597507) (lf 131956697333860) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 1466436) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 9445795905419894161444) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972293469052934) (lf 3359091) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7449600047) (lf 1035935129564659776) (lf 7449600047) (lf 7449600047)) (node (lf 14832804051) (lf 9298185919634883772444) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 1071931485487333384) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838659591) (lf 878294296514854936) (lf 5838659591) (lf 5838659591)) (node (lf 1515699) (lf 1035953267949748324) (lf 1515699) (lf 1515699)) (node (lf 51133398294557) (lf 9297996777246626889772) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 8707854071681992327180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122058542669978) (lf 1026927928028200990) (lf 122058542669978) (lf 122058542669978)) (node (lf 68723570810925) (lf 1008900884195442732) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007331) (lf 1144040762612105318) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686273) (lf 130856648556636) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503515783) (lf 1008901983371526190) (lf 15503515783) (lf 15503515783)) (node (lf 127007083520135) (lf 8264852999531353325596) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091621) (lf 15972884590) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408183) (lf 8781650074967428808752) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 999920069864292420) (lf 286739)) (node (lf 792726454291169416) (lf 954870335466537012) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925327) (lf 8264916049926136627228) (lf 1925327) (lf 1925327)) (node (lf 13503584176538449985582) (lf 120958292295748) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 16107765955) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150857) (lf 900814494748737576) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040562678857908) (lf 120955675049996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393353) (lf 1135014318682636312) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 139654083993726) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 9372080991117006307372) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 108862657576996) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235063971) (lf 878307491728326696) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 131953878761530) (lf 12953575583) (lf 12953575583)) (node (lf 134156258156708) (lf 1117024664285020260) (lf 134156258156708) (lf 134156258156708)) (node (lf 3326217) (lf 84667764604954) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3490133) (lf 999920069864292432) (lf 1597587)) (node (lf 4094009381) (lf 864793392365174842) (lf 4094009381) (lf 4094009381)) (node (lf 6375989319) (lf 9150422815860589019164) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363565) (lf 8190984947447971807240) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731932296) (lf 95667176431662) (lf 9731932296) (lf 9731932296)) (node (lf 132504104607889) (lf 1117009268907638868) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101141145) (lf 1008916278968844328) (lf 15101141145) (lf 15101141145)) (node (lf 1153058410315284664) (lf 738667310071709708) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539944263818) (lf 963877533110681628) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9150449853405299277976) (lf 1026906486611935260) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161194702) (lf 131954818629690) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2105473) (lf 557116) (lf 2105473) (lf 2105473))) (node (node (lf 99517413499043) (lf 1116999921246863400) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862534705) (lf 138551888052348) (lf 70922862534705) (lf 70922862534705)) (node (lf 8121016361) (lf 98415686418444) (lf 8121016361) (lf 8121016361)) (node (lf 3326235) (lf 90164517371940) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 1144016569262653498) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 9150539909450900865052) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 6493992579054663139336) (lf 2007219) (lf 2007219))) (node (node (lf 14295670937) (lf 126456924602470) (lf 14295670937) (lf 14295670937)) (node (lf 11363464596172608782372) (lf 1026943869671735392) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967087323) (lf 1117024660258488360) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 999876089398984716) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572230797) (lf 878296495940796446) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 109962438246440) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838161) (lf 1117009269243183188) (lf 8657838161) (lf 8657838161)) (node (lf 141304359002337) (lf 120959567364166) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113757855876) (lf 1035935128222482476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 1117019161089736806) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 1466448) (lf 16846282987) (lf 16846282987)) (node (lf 3440943) (lf 990888681219326000) (lf 3440943) (lf 3440943)))) (node (node (node (lf 110510650499207) (lf 3539315) (lf 110510650499207) (lf 110510650499207)) (node (lf 104465417232550) (lf 1116999922857476160) (lf 104465417232550) (lf 104465417232550)) (node (lf 16443482325) (lf 1117024659453181980) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 1152996279988027400) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429659287) (lf 109961364463640) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 1117018061242564708) (lf 2023609) (lf 2023609)) (node (lf 68725718556701) (lf 1080969475228434476) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768221) (lf 8781713105571002810380) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4362330141) (lf 131951999082526) (lf 4362330141) (lf 4362330141)) (node (lf 95509714830349899919687724) (lf 1135001673762045996) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6778806341) (lf 1144050658216755320) (lf 6778806341) (lf 6778806341)) (node (lf 141303956119745) (lf 130857722298476) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 2751782921) (lf 1035923581135798318) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 6346436651858344083484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091565) (lf 806234503587856410) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195197) (lf 130849266237500) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1071978764487606340) (lf 1138821)) (node (lf 3959808045) (lf 1026919680415924276) (lf 3959808045) (lf 3959808045)) (node (lf 1925339) (lf 9297933718055750565916) (lf 1925339) (lf 1925339)) (node (lf 132507192058031) (lf 135805658841156) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 147337511018500) (lf 3309953) (lf 147337511018500) (lf 147337511018500)) (node (lf 106114751783057) (lf 138551888470140) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950551) (lf 1080958479843557416) (lf 16711950551) (lf 16711950551)) (node (lf 974935) (lf 140746884644876) (lf 974935) (lf 974935))) (node (node (lf 10404224882845128286226) (lf 756690508633669660) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639529) (lf 1144050654123114616) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 1117002670428586030) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985951) (lf 129753378816036) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 29140078370853) (lf 954870334661230632) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 1008911879311720512) (lf 17114325179) (lf 17114325179)) (node (lf 7449927751) (lf 1144052859924365436) (lf 7449927751) (lf 7449927751)) (node (lf 3260685) (lf 891797393983979546) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 1153043558988234832) (lf 2483101701)) (node (lf 7315365933) (lf 1008908580441292858) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 1080969474154692636) (lf 16040714439) (lf 16040714439)) (node (lf 140753663541484) (lf 96766150443016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96766755176584) (lf 102264246198330) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855301943827497320592) (lf 1026938372113596502) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008923978503880856) (lf 1117002670025932840) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389615707) (lf 792710504794947596) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378253) (lf 1035913685531148316) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 1134992877669023772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918370892693662) (lf 9298185936127558189114) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 14898937916) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125905692598437) (lf 1144021519011135528) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 1008923973939626070) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 1112510063635562508) (lf 1925227) (lf 1925227)) (node (lf 3277089) (lf 1071946878650122276) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 96768634421388) (lf 954870336271843392) (lf 96768634421388) (lf 96768634421388)) (node (lf 51132995625029) (lf 9371909845535072895004) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 8117306057544056471560) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519273106) (lf 136352529252472) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622757) (lf 131956428857440) (lf 12416622757) (lf 12416622757)) (node (lf 14967070931) (lf 6862999537914772619308) (lf 14967070931) (lf 14967070931)) (node (lf 70926889558125) (lf 8191246158425383026700) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6375596059) (lf 878307491057238046) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860061) (lf 131952670801960) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821469) (lf 1117015866312949856) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969537) (lf 140750776959046) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6912598055) (lf 1116999921515298860) (lf 6912598055) (lf 6912598055)) (node (lf 1459221259480481796) (lf 1135043455203901560) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639370194860933164) (lf 14765416540) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3260721) (lf 891809488611885104) (lf 3260721) (lf 3260721)))) (node (node (node (lf 110510650499205) (lf 3424633) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176731410598) (lf 1144021520621748288) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104422856248672326) (lf 8264916051025648255006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852564533) (lf 8707854069482969071624) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429708439) (lf 963877532842246168) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 1144039659006836836) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 1008916279237279788) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 10335256602) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6510092319) (lf 1134993976845107230) (lf 6510092319) (lf 6510092319)) (node (lf 4362592315) (lf 131953073455150) (lf 4362592315) (lf 4362592315)) (node (lf 7315693605) (lf 1080990369439334496) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 738675005310926874) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 3825606697) (lf 1116988374428614702) (lf 3825606697) (lf 3825606697)) (node (lf 876623) (lf 7895963154052764991516) (lf 876623) (lf 876623)) (node (lf 130307497500845) (lf 98417297031204) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375425) (lf 1071965570347876412) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 999907975236288582) (lf 1138823)) (node (lf 1342130966160048162) (lf 131953476067380) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15906611405) (lf 6862999529118679597084) (lf 15906611405) (lf 15906611405)) (node (lf 140203773485287) (lf 1112511167039520838) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112711552868493) (lf 85771571191836) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390276241) (lf 963886881576763476) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711868569) (lf 1080962877890134056) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 7305604284502109274124) (lf 2023639) (lf 2023639))) (node (node (lf 87421711769747) (lf 878297595318222876) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 756690508969213980) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 7084387492795500675124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824415) (lf 11811717168) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88255274414894044227608610) (lf 1008913530189774888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9371810785588751483038) (lf 1116998270368809024) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143297191) (lf 98415418146824) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408153) (lf 8191345245313766752282) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3195229) (lf 9445795936206219739228) (lf 4630814725)) (node (lf 59926672416805) (lf 1035930178205564986) (lf 59926672416805) (lf 59926672416805)) (node (lf 22549241934) (lf 1008916278163537948) (lf 22549241934) (lf 22549241934)) (node (lf 140753663525040) (lf 9127460872) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1269907) (lf 13422952587) (lf 1269907) (lf 1269907)) (node (lf 434227) (lf 131955757768790) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 1080980470076440616) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 8191147079233580695564) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 1116978478823964700) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004372998078618) (lf 1026907586123563038) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 1144024269400817728) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590849) (lf 13288128580) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 99517413499013) (lf 878307491996762156) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 131956428898400) (lf 140750441922744) (lf 140750441922744)) (node (lf 8255299691) (lf 12013748250) (lf 8255299691) (lf 8255299691)) (node (lf 3309861) (lf 9445624768634053771300) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891803995751907463) (lf 3211631) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 129753983254668) (lf 1008913531800387648) (lf 129753983254668) (lf 129753983254668)) (node (lf 1531287650685304900) (lf 9371954881531346681884) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1859763) (lf 8117360100739585015816) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 139651064135806) (lf 1237015) (lf 1237015)) (node (lf 516153) (lf 1135030260728823904) (lf 516153) (lf 516153)) (node (lf 16846119067) (lf 7084387488397454164012) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 999876089399083020) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592731) (lf 963877533244899358) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221912093) (lf 810742500590780460) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181475939) (lf 1117018065336205412) (lf 7181475939) (lf 7181475939)) (node (lf 141304224751857) (lf 15972810832) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15503532199) (lf 1144021519279570988) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106338197510) (lf 1080959578281459736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057873125) (lf 15839158380) (lf 132507057873125) (lf 132507057873125)) (node (lf 3473717) (lf 8781541988576371720240) (lf 3473717) (lf 3473717)))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622125) (lf 117661167542358) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038163) (lf 1080969474288910366) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 9445732839631948070920) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910025) (lf 1026927927625547800) (lf 1677910025) (lf 1677910025)) (node (lf 2023591) (lf 1135033559263707238) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 9371909854331165917228) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 120956614574106) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6510092313) (lf 774711504212951080) (lf 6510092313) (lf 6510092313)) (node (lf 4228341807) (lf 109963243552820) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 1144046261780856928) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3252619) (lf 792718202181648410) (lf 3252619) (lf 3252619))) (node (node (lf 92919941079177) (lf 1144009972192886830) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188972610) (lf 1080956280014962716) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8855504637150434525356) (lf 12013043772) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3547567) (lf 990900775847247940) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 120952453726276) (lf 155655)) (node (lf 101716705222793) (lf 109963243511860) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679499) (lf 7084324429206577840156) (lf 1679499) (lf 1679499)) (node (lf 69826438291503) (lf 135802974158916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430824) (lf 126457260105830) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976533143) (lf 9372080983420424912926) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547861) (lf 9395798028) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393353) (lf 1116976279800709144) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 136355549569144) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 1144046258291195948) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023726687) (lf 96768029491236) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 878300894658461736) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 109963646206010) (lf 8523341855) (lf 8523341855)) (node (lf 129757741858980) (lf 9150621013826612281444) (lf 129757741858980) (lf 129757741858980)) (node (lf 3383707) (lf 1062934181703024666) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3342673) (lf 8707863110767084290118) (lf 1335435)) (node (lf 4094042157) (lf 1135014320561684532) (lf 4094042157) (lf 4094042157)) (node (lf 5436465223) (lf 8264979100320919928860) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 7305541231908302716936) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7527046286980775231620) (lf 107213659177000) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751733905) (lf 1035944475614822484) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295834777) (lf 8265006128515753967656) (lf 14295834777) (lf 14295834777)) (node (lf 17249018101) (lf 8781343810401557757964) (lf 17249018101) (lf 17249018101))) (node (node (lf 120409073901723) (lf 878307490923020316) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 864776900026302492) (lf 12416524441) (lf 12416524441)) (node (lf 123710025097375) (lf 1144024268595511348) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445881521099733975230) (lf 129754184122416) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552483) (lf 131952670761000) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 126457260146790) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870067985174806694) (lf 12013633548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244315) (lf 792723699739787300) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723173) (lf 1116999922454822970) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 1135017067730141212) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 140746616209416) (lf 2056437) (lf 2056437))) (node (node (lf 12147990681) (lf 123158389719136) (lf 12147990681) (lf 12147990681)) (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 1080990365681238056) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 1152998479011217420) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569869) (lf 1144021518205829148) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 810740301567524904) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313297) (lf 1117024661869101120) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680481138641207360) (lf 15972810820) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 8412490009117514285188) (lf 1008900883859898412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 1117018061578109028) (lf 565315) (lf 565315)) (node (lf 15906726115) (lf 13289021510) (lf 15906726115) (lf 15906726115)) (node (lf 3195179) (lf 96761587138608) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188972293469052932) (lf 3391859) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11142328850567662002214) (lf 131954281373760) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 1080990364875931676) (lf 16443482325) (lf 16443482325)) (node (lf 8121131109) (lf 891787497708224520) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893331) (lf 774702708119928856) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 1035953271707844708) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 900825490133614636) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 8781641047976964751372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122058542669974) (lf 1035914785042776094) (lf 122058542669974) (lf 122058542669974)) (node (lf 68723570810909) (lf 1026915282704957484) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772442787) (lf 136355549610104) (lf 15772442787) (lf 15772442787)) (node (lf 141304224555201) (lf 140752253354076) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8486285992611741450374) (lf 1008913530592428078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 8412426952121298173980) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057823949) (lf 16577839214) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506487) (lf 108856349327420) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 1062970465587003460) (lf 548883)) (node (lf 828755251310133384) (lf 963877534721294388) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695883) (lf 8412490002516081475612) (lf 1695883) (lf 1695883)) (node (lf 132507192090855) (lf 135804584968260) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 106114751783081) (lf 136352864755832) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868629) (lf 8264916056523206393896) (lf 16711868629) (lf 16711868629)) (node (lf 991351) (lf 122055186694156) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 1143997877564981272) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 139654084452478) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701915) (lf 8265006131814288850990) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457138711704186634616894) (lf 11006509092) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15235080355) (lf 109962438205480) (lf 15235080355) (lf 15235080355)) (node (lf 17114341567) (lf 1116994971833925690) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 1117024664419237990) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 990876586591420442) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3539285) (lf 1153042459476590672) (lf 1597603)) (node (lf 3020201997) (lf 878307492936286266) (lf 3020201997) (lf 3020201997)) (node (lf 7449731143) (lf 9371783744745506291740) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 8707493781512778776584) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96766755176584) (lf 95667175841838) (lf 96766755176584) (lf 96766755176584)) (node (lf 7084346957107568115856) (lf 1135023667417153620) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711950489) (lf 1026930677478359080) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 8707601870102859120652) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 1008913529384468508) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 1035913685866692636) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 1144024268998164538) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 13288128572) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229436579) (lf 1134999474403246120) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575993) (lf 139651399680126) (lf 8657575993) (lf 8657575993)) (node (lf 8120999977) (lf 135799081762828) (lf 8120999977) (lf 8120999977)) (node (lf 3490079) (lf 891802890870947876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 1144021520219095098) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 8265105201110486532124) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 738665109706276872) (lf 2056439) (lf 2056439))) (node (node (lf 14295670941) (lf 16107307147) (lf 14295670941) (lf 14295670941)) (node (lf 93091568025198314593337380) (lf 1026943873429831776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 1135039058768003112) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 1062926485121695756) (lf 2072701) (lf 2072701))) (node (node (lf 14832345229) (lf 878300893987373086) (lf 14832345229) (lf 14832345229)) (node (lf 68723570860085) (lf 1008898685172187176) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321437) (lf 1144030867007455316) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002305) (lf 122059079008326) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368103) (lf 131952939196460) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 136355549151352) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 974928) (lf 1941613) (lf 1941613)) (node (lf 3178801) (lf 999895880608284720) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731410598) (lf 1135012668542779456) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 9298275991627431346204) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8191246156226359771144) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546515) (lf 109964250251288) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 1117018065000661092) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861204) (lf 9150449846254446313516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180253) (lf 9445795892225754628108) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509813789) (lf 131954482855966) (lf 6509813789) (lf 6509813789)) (node (lf 95509714830349899919622172) (lf 1144008873016803372) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930162520133) (lf 1144052857240010876) (lf 59930162520133) (lf 59930162520133)) (node (lf 141303419248833) (lf 140753327095916) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 26940786647049) (lf 1035935128356700206) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 6862945485923151052828) (lf 13490512009) (lf 13490512009)) (node (lf 132507057627309) (lf 98416625942554) (lf 132507057627309) (lf 132507057627309)) (node (lf 3277117) (lf 140746078847036) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1153043558988234820) (lf 1204357)) (node (lf 7181033517) (lf 1026927929504596020) (lf 7181033517) (lf 7181033517)) (node (lf 1794187) (lf 7084333436405832597532) (lf 1794187) (lf 1794187)) (node (lf 140203907735759) (lf 108863664291910) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 147337511141389) (lf 83572548526104) (lf 147337511141389) (lf 147337511141389)) (node (lf 132504104607919) (lf 139651399639166) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255833) (lf 900815594260381736) (lf 15101255833) (lf 15101255833)) (node (lf 2040055) (lf 6493947545257412608012) (lf 2040055) (lf 2040055))) (node (node (lf 10404368998033204142098) (lf 878294296783290396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639513) (lf 1144050657881211000) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451415) (lf 1144024268192858158) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887647) (lf 130852890460196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528357437477) (lf 963862688562855976) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 1026926277821235264) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 12013600776) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 990876586591518746) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 8707863122861712195676) (lf 4630585349)) (node (lf 7315234829) (lf 1008913531397734458) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 9298023790048298139676) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990128) (lf 9127297032) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1204243) (lf 107214867136570) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497287824) (lf 1026938375871692886) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117015867253227672) (lf 1135017068535447592) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615675) (lf 7305703363693911605260) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878299) (lf 1035935127148740636) (lf 4093878299) (lf 4093878299)) (node (lf 138001528610971) (lf 1144000076923781148) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371950412022486253726) (lf 9298194943326812946490) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 15838576700) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517145063557) (lf 878300894926897196) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197695665) (lf 131955757809750) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449976939) (lf 999876089398845452) (lf 7449976939) (lf 7449976939)) (node (lf 3326241) (lf 990882084149559332) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 13355786375) (lf 13355786375)) (node (lf 129754184655012) (lf 963875882702389312) (lf 129754184655012) (lf 129754184655012)) (node (lf 64327672045637) (lf 8412724189696705167388) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056403) (lf 8191093033839028895752) (lf 2056403) (lf 2056403))) (node (node (lf 954862087250788484) (lf 138548129915004) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 134702591025317) (lf 131956429316192) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 7084360466799689891884) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 8707754992490189996044) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6375858207) (lf 109961767116830) (lf 6375858207) (lf 6375858207)) (node (lf 35738221977645) (lf 1116985076229275688) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752589668572) (lf 1144037464077221984) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358904033) (lf 14764703824) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11342766243) (lf 1135001673426501676) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 1144050654458658936) (lf 1630279) (lf 1630279)) (node (lf 1639378441399517228) (lf 14764925020) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3309873) (lf 8117459201921619902512) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (node (lf 130854635823270) (lf 116561655455828) (lf 130854635823270) (lf 130854635823270)) (node (lf 12618104422856248672278) (lf 9371720695450234617886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 8781641045777941495816) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642887) (lf 1008889888743620632) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 1144039662764933220) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441811996) (lf 131954818514988) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 10335322138) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362313753) (lf 1135014319085289502) (lf 4362313753) (lf 4362313753)) (node (lf 4362592303) (lf 1116988374764159022) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 9298194964217533874272) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506746634698944) (lf 738675005847797786) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 3288670217) (lf 1116999921649516590) (lf 3288670217) (lf 3288670217)) (node (lf 745539) (lf 8264898035527627112476) (lf 745539) (lf 745539)) (node (lf 139104127393965) (lf 135800692539428) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408193) (lf 1071977664975962172) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1071965570347958342) (lf 1204359)) (node (lf 1342130966965370924) (lf 131954483036212) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14832738445) (lf 7084360458003596869660) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 1153057307581481030) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6346382602072256233604) (lf 107212853870620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833321) (lf 1008922877850550356) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101239497) (lf 7084387486198430908456) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 693631313797922828) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 774704907478728732) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 1080966177230372916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824383) (lf 108863462883376) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274378863047984037892) (lf 1026913083346157608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1135012668878323776) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 990866690986631176) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490073) (lf 8707854079378573721626) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9445804944504986124382) (lf 9463472261)) (node (lf 33538393350157) (lf 1035935129162006586) (lf 33538393350157) (lf 33538393350157)) (node (lf 184724396580942) (lf 1026930676673052700) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007733) (lf 120955406614536) (lf 1007733) (lf 1007733))) (node (node (lf 1728659) (lf 13423370384) (lf 1728659) (lf 1728659)) (node (lf 483379) (lf 131955758227542) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 9298113868637915480104) (lf 6376104027) (lf 6376104027)) (node (lf 16980599003) (lf 76970377838604) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 1116999920441557020) (lf 51131384569883) (lf 51131384569883)) (node (lf 137451504287898) (lf 1116979578671136798) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510338141) (lf 1080987068756918336) (lf 6510338141) (lf 6510338141)) (node (lf 70926889394241) (lf 655428) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125906229502117) (lf 109962706640940) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922736) (lf 1117015862554853472) (lf 140750441922736) (lf 140750441922736)) (node (lf 909419) (lf 12013830180) (lf 909419) (lf 909419)) (node (lf 3326245) (lf 999889283538616356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1026926277485690944) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531287651155091524) (lf 8486529180390187106332) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1728691) (lf 8191147077034557440008) (lf 1728691) (lf 1728691))) (node (node (lf 2080579607) (lf 878287699444989976) (lf 2080579607) (lf 2080579607)) (node (lf 466967) (lf 1135030264486920288) (lf 466967) (lf 466967)) (node (lf 9224371956933029675162) (lf 900822191598682156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1071933684510752780) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 104464276209814) (lf 1008893187278503966) (lf 104464276209814) (lf 104464276209814)) (node (lf 68723839311917) (lf 837764098355052588) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504023779) (lf 1144039663100477540) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751841) (lf 17180917840) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15503515811) (lf 864786795295408174) (lf 15503515811) (lf 15503515811)) (node (lf 127007486189767) (lf 1144024266716463128) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091627) (lf 15838666860) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506485) (lf 999895880608383024) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 123158725222496) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134471) (lf 131954818400286) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 84671790792716) (lf 16712114357) (lf 16712114357))) (node (node (lf 1261038683667218440) (lf 1035911486507892760) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023575) (lf 1135033563021803622) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 1080987067414741036) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606910172) (lf 122056126218266) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1297089471254331416) (lf 878296496611885096) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228341791) (lf 1008905282241953844) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 9298276029010826690656) (lf 130307497681061) (lf 130307497681061)) (node (lf 3318163) (lf 8117360110635189665818) (lf 3318163) (lf 3318163))) (node (node (lf 97318121824393) (lf 1144021519413788718) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695949) (lf 9150341751067296202780) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 16576446524) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178821) (lf 999907975236206660) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p34487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b456e873d14b507b639d874114dd037606e8a0303da11a482c41ed83da023408490c0a1c703a4866c39b02bd42a6012801508d203620b2c38d02bd05860b082f702c92aae152863c940743940f680dd1556009400a8a0301a12c4634c90cc95830e3c1de4aab81ba023c0468151004a005406c4a8f8f2221fc3d94a6b8d0217942c186550df123ce1cd90a881bb07b4871893d151e23cc55580dd011a031c483831321da1384535849309fa2b04588844301c219bc22d882b0f021e7407f805f218129ae56c90b502fa29aa85acad906320ef41c690b4a1db07b487190e5127943ae34286fca1d31a14873c6bb0df94396047808d02a11fee3c287faa1c707b454788f31556105c203808f011a009400a813301a612b456c850309d2438c75081411f05438e09a81371d85438615680b0a1bb0e3c1e050db8abe160a479c1ed11e6127c54750cb87120ce285fc79b01fd42d60b98970a153023c07a90b495930c6434582c3004e005485448f383da2c140f68ad90d160b0c013801511e60c645648b150e622c44854c2db08d21c0c2f285ed038d2b261c7907894530ab404083f093a708544e948f394d623cc4838a03894e2a3a479c17d15b107b60f683a311e6129450348f3874607b4479846f0d2e037420b840f011e42a450890cb0cf61ab417382eb064a280c5648739217e28a2865c3a3142211bc0148025082e114434b8419004e285486586ad05ca0b9c1928a0315921ce450e8a290d76198439286130ad1432e34b86470cf22b245128731143a28a41c787250c2616ac50c50a9874612ac50348ed8d2e19ec86b82e90d590e8e34b867f063e1ab20f6c697004a005416588ed0d5a19f44d580dd11e61a5c47686ad0cc619ec33c867d074607b4323846f0d2e42a42588a930e622a5c1c790caa1530b2c82c43a3802a0b2c01290db14fd07b618382bd0d2a43748708acd15ba06641ad82cf0fb61e043ce8a7f096242a407080ff074607b2870d0dd0e7e05f485484b11525437e442879ca1bb0054165802514a2436e25880d691db0b2c0128015065623b486cc4a501ad21963c388650c8542fe35d90bf0e4d4356868879ca1a705f456648ed86560c9486984a121aa23b286bc55f0b45169630985a4a1ab29440be8a7ea1a7005419582cb004a035a868c8850fb542ee17582e7011e057a855c6c70e4d07b618382bd03e607b482d82d2a0c31e1c3f182e294af128406b48f38d2e295c47986aca0b3009400a80d69593289439f8a0294af19fc00a867d004a295c24e80d69563009c00e87250e4e186430984832175295e33d86790c8e1a5c06e8ab5158a4164558873f0e62295c55e8ac9071e16ac39286131571416633e867f002a00944d5c4af01ad23ce192832b1356123c2508a5711e605f455849ab804a005418f832b01ad03764d5869721a2266c06e898b215619e4356832b02fa238a1a0c2e320b21e6a06ed0d11336269c34b808f004e007419286ad0c8e1934331867b0cf219f433f899f135e264c4c28731057a26cc1c787270e4a0d0428686190c2626244d181e70d6e1a4c2ad830101ba120c4cb844320c2413a868c01d002a12bc25588a5010e4312867c6790d5943361c786bb2197430c39349fd93fa276c10a8a4ca193196418050c78d761982862c08d0159430e20b840f011e00a4013801d002a14bc842815ea18302b446950bf82be14ba85ec0f9060142ee0f38300a173023c0468025002a42de0a880d28f3f1e0c3cf50b58a5605a2824c2c5209142ce16286990d8e1982858c2c305b542be0468027002a42b612d81c6a15726bc4c5873f133542a647b890b0e7e23a2853c109010d42965888b150e6629aa851c08d01614286445883084e71aec392427184e20bd4139509f8316079a84ec4d30255426e162833b0c9e0c02381c7030c8e1bfa84cc2c50d820cfa6c9c2c50671163634187008b0f1a6c0ef85650b410f0e2c386490b190efe1e182e7077d36466a38d910e66364a84bc6870b051d6e3ad838f0e4d0c9e1938210a12b023402280a0a1270edc1da8300909f12041f445b1900e16c43bfc77f109d424604682530842011c051485590aa200e4378802a11f0c8410882f5077511ee34a847aa11b107c022814f01410fae1e583eaa1172c5456c873914d5422612680a2a10f0b24077904a842707742d2420d841a0ba4109508581d2039c29784170061420e0f1855f0b412a1e4c785ad150d42063c8887f0fa141fe43e87c4a0fb0f1c2b9803707a91df604a87930efa200c1ea507b8ae6175283cc319077941de3ca907590be20fa839c3c70af600f41ea47c98efe1f220d1c03d078e0f540d19071900e1ef642487bca0df135433047c790fe1f1a836c4d90835414e01c9053012941ae0268062843b16fc131821ca0d300f40f88579033d419e0428083064e082a832c3230781418e23b90618c8620cc82fc88510cd202e43e880aa0bb16e42ea505b85c61f6482cc88b0fc5415e1018084a09b0e6c35d904c8f4721f43d1505590b221243cb5053833e1e4c3ddc86f0f754146273866f0dc5413e2218476a09b1a64294874d0e4d412e34d81dd060141261ca90478d8e0cf20ddc1ab037600c26c7c1e30b4d33366c785ab1999411624480ed0975410e14e809b04bd35ce34986951ae541061828343076506ce0d381b30061) (ReplayFast.packedGroup 6 0x66454589bf150617a412e42d1857a20e416887858f0a1f82473c3150616261243cc2bd05a10aee15784ad12520abc15d810911ce21e247fc6990d761c8a473c08d015a238e0b688b890f30abc06e84ad021221e486288a10a522a5c39b8a5090f3023c0b0895685770aec0128015055e128c06c82c306461a1416d83bf0212023401380ad119e0a8c0e385e50df61f8e32a85828577037415784ad05762a4c39e8a50857703741578109095a0aec54b872f1612235c04682ad01551e1e439837f910a20aa15dc2af021612b41c783c1149222f2157c0dd055e0aec1bf8b190e7a29cc58690f9077d1bfe43c80fe86ff037415d87370e5e2c245379107077d0aee37f82bb06fe1d6e27e90e486ff009400a80d285770aec37f84f921ca127c5458025002a2b24068437d8d36435a15dc2af0dfe037415d90b9093e0df439b8a9686fb127c52842bb811e153c27e816105761cdc487817112f10aee0478161124a23a40b58952855f1bfc06e869906fe1aec157837d0a9e13f450c875b12d60aec492816b11d10df606e86ff06fe0abc046801d002a233c0568abd010d0aee0b8890284b30a9412c42af8576286435d8699055e153c27e87230c260df43f1878702e205ac49245a58b5a24d2157c2bb14320abc1bec8e711c50abe1be85a505760aba2d2c7210aad0abe1cc82f50d3202342d685af0c7618d42f685e5055e2a0c57280ad07de16921bec2bb14321aec34c88f30e4a1c9c30986190a1a148c47f83171282239c1be82bf145a05c44a848e7931605c44a442bb94321aec3678699071e1d6c52688f30a9e0aec4be90ef13110aee34c875b0a4629341c788f30a1a1c9430988ff12820c5c1be82bb057a269c18c894486fb1a3c2d689ed147a2ae40e8837d05c61f9c3c18837209e2a9424f8a86916b222c438437f8d321bfc06e88e7071e22d447984e10a9e28643ad87290d5e273c5268613135e19941bf88ff91c61f8e2d688fe86ff0dfc4a487878b5a259a1bfc37f131216b451e437f81be0c5c34782bf06fe1e1c4c089a303aa0b8c3f287e70f021e0c4338837131e127c2498993132e110c321859308f11e1e18b868f143a1e1c3f182e303a607444f64a1d905216b4543849f09262a9455c89f18886116a4e7ca41011a233c4f880b1054208544e748e781ba239c584873d14cd239e37f88e7143a242c5378171143225d250ec0dd0e7a262c34c91030b5a16bc32a8a5114c6297c30990830c76167c15783ef2189239e06e88e710c7235c39e88b88f83218c3e048e781ba0a9431e863b0bd2184c47389af935e16b457e48e78e7a43044c548b5811a239c45a89cf21c222a245ac38f116a27c4467838f116a27c452688ac93e3023450e90e113e1287614a8a1c916b1bfc45a8ab1157b127c85c4ab1811a007400a8087015629261568a8a916b0e3c479821511692866047852902c1269e34c8025003a1c943938ab1143214a485e48f3811e0b1482348e7871e239c47989a705462922473c2231206239c524c79b12b70c641dd48f381ba0e3c524907911e5250607080df12b523ce3cd89f103a2250407080df157a23cc4b54a49851a28761368a1185d20eea3cdc08d05461e6c12d4941862a432c3478a41057e0df417187e30f0e1f645848a1d0cca0d3c168479b811a009c00a82a30bd2072412a46ff81ba0234013801521ee25043cd89c713f21bfc0f68a11071e0a8c12d8255077617a418c81c88dff271c4fc86bb15aa17b437f49f9a1f6275c56a479b928243dc06e873b0e6a44244be879b13b64164878497d935e25f44d389d78bda1c0a3cdd109071e037439d89410d1e023c18a910113ae284448582a3149a27e40e88ac5221e444407f879b0f0e1f8c171837d1b262922888c08f05760afc19c8a48a21f023402f80af11ad2b1607080df158a23cc4ba5101a1ee4402886c6830df9442606e87410e6a250487b81ed1376299c53985ed0d761bfa4a0c0dd128243cc8848ae194e61d04570510981ba25040f690f72212266c56a85af14d62b32885c7f910eb21dc43a510981ba07b435d874114ce44164c591038d3216b42d78a6314be43fe309855f0b420bd43924941a1ee250406e50fba1e22b843978adca1e31cec39a8b18949b0a5c8784a19804e0074309861903cd284656a873b161125162d68a18928343ec39d8735128226bc88089b29283088c87d873b0e6a43fc8658941149229341c791049283088c87d873b0e6a43fc013801521ca25141c7910512820d4488383bb0632070c50881952205441e15688d6a207023c0469102a20b1a6438186bb0bca1c9430985ad0b5e2b924a2c223011e02340138015128a2c641a887030bca071c57a819722073ec47ba813d1d51440601280150d761bf4341868501ad43fe20c8407161a2c2438186bb0bfa43f634086fc93cb08544f250fba1fa0efa87bc0dd0d3e009400a8469096e035c87b83bf06320ef41c790fb21fb2b5415688c4a1f71cd458690f9855a236a87bd0f321ee43cc47b8a5b15c223cc0b8895e93b71cd458682a313b543de3a088e914e623cc87ac17312a521e63cf8878a1e71cd439b8a5aa1e3186413850ef842a2602865c08f058a432a876c6bb0df543062d78a5ea0b3023458689db0bda096a473c8e70546240a512c5e50df52846508873b1449280e868887283db)) (q (ReplayFast.packedGroup 6 0x2c624afc86311a5206e40d83fc9217200440f48f780760254471c43b11b71e643f9882691af0e4c19c48b5812a1e4c450c0630f1721bc3c5489784da078c310475b91b6428c46b8897077e1d6c44b874f02ca266a3add0a311b6235c3ad90a3112e1d9c4e988a08eb7428c4fa875b116a05bc4fe854f11891d6e4fa90a3112e236c3ad816511ae1d3c1df475ba146236c3ad88d6916b428c44d4889916a222244bc897214622e244bd0a3011e238c0b084171216103c47b852d12be281c44b495f82fa23124a9c87f10a505b6396816c91ef0234058808f11c6058446d88d70aa605b479548e39216236c4718f2b12a623dc79588db082e103c4af89f50a6e023405884971325257e0b6897492a7238c795890b082e103c29989f512be254c39c897891c7242c20b840f11c614cc4cd48e3811e0234058899b11c615440a8490b9416236c04789850e961d5c5378add02ea242c8718974930b3cac46d90a302da235a47bc16d14dd23a603d80aa91c3023c1c680f502bd120e2418a5b130a23da241c48311c223a2241c17d21e9059620b808f081e14cc296848302c9265e1c787590781236e46d808d016223144cb89f9112e05cc4ed90bb14330e341dc49f99336265c46d808d016227e4503c49b117927e620b840f21860e3c296499b811e05844fc499791b6023405888c50d9e105c047840f11721cfc4cd899702fa3cac3ba8161112e127429648db811a236c5038a19077d287624b85369433236c0468a19140d27f6047808d13fa3a5c0a18f7e94331dbc505c08d0162233a19ac2bf0669281e05888b893db0bac173815e93a7023c4e948db811a281c795873313da286405888da93db27b44ed4a0793da023c4ed855302c127f609a81391d75222e445888893db27b41cf808f011a054c058815111c527b62a789ed13f327d44edc08d13b527d6792808f02aa3bca4f6c08f011a28640b0855101623cac39988da93cb26bc04a480190fe20024d3c08f134d277e42a83d493b702c445049d3871a0f04175815e939f1e3c04949c78f461e3a4d9c9b3012526fe234850293670f4c4d7c7990fe620224d3c39704da0bec0af49a3908a21f440e498fa146266c50c898f1325266e0478029004e005400e840f132e0584295839b02be4214462817d112d265e45081751189264e4508171112d262e08480828fd7222c3f548e182ea23824c2c17102fa257a485cadd02fa242a3cdc1d904da0b9c10542bb872e09b20b6c79b01ba05b415d808d1302243c4c58985131f12b445e498b811e05842ab84fd11c7226c47188a093030aac058497d811e42623cdc2bb09f2155c15d84f90d06439c06e816d0576122c2078971082e14dc85d879b05520aac4b5c8b911a61cdc46d479b811a02c446988db0e6e1e6c45c490383ba168a0b6c2bb01ba25f4533816d0942128c58289030e6e2c34826817112d505b606e82bb12fa299c04789810a9e13f40b0816d1271260687280dd057625f45338025002a24e406984af160a1cdc586904d02db05b44b5497d92fa0efa3edc38b13011e063c087db10f12626071844308f126162a790b893030764147826c92fb0a9c46749518d2e433a297c4810a5d241e14f863c91cf1184330479b871a0f022c2c109097109de1cc861903b209da15dc58507461e6c06e858505860c6c34282db11ce1aec49a82bb0dfa1bec23484bb096e241c101862f11fe12041f84907811a254403e80aa91cf239c3cd48318cae1bf23cdc0dd0b0a0b0c18d868505b606e40d88419082e101c2fe87030df611a435d85030f36031c1d18831216a241a2c2c0dd0b0a25c634b8329219d259e1cc862490632b54582874114cd16162c280dd15aa2c143a0879b14ce0c845604585811e426406e88e7126a1614149829f12ce25c43a08831146925c651689df042a26ea4b3ca4513a627d24abc6811449252617a82e70421161647380dd126a16144a4808d0156254646988c50e8222e24a4c025002a042406b493586420e3c15483ba91cf0374473890f85520efa473c90f21151616047808d0b0a13fc0a8479b95aa1cd458645858d06023c84c879b0b0a0374473908b0d5b1a5c19486ac91cf037419088e711e71a5c35648e78642105c207808f15b22914510893d162a0d3458282a907760e344b885330a2a04447c2479b8d06023c84c80dd004a00543cd80d12152124458883bf11e60a3c15489fd0e6a2b52418c9e5138d1e6e48785858d7642a437e42bb882e101c34286fd055f031c066850283db22d441840dd81ba16143a0873503da0aec157879b126a239c4d985ad0b5e2c0457a855f128b1a044a0c5e50b0524d65868a8b09362c423cdc935121d16160f682bb01ba009c00a899b12822b544a285ad0b5e2b44566855f0d0217942c2879b0385251615d80dd055e07b44a0894515aa0c8c20b8407004e005416186851592031c1df82db0a0623cc53581c6928b2c4424d8a7e9283037415d899b03da243c35d8ad50d3216b42d78ad121fe2b3249aca670d764412487d0f315c123ce11189db13f1239e1c7878283db037415d81ed21f60e3c157878386460ef215dc2af01ba1e0c15d47e1872a23ca3c1c497095a128c06387830cd219ac5054783931e239c5038a77057a023c046815109c21f8416987df0f0620b422d844314f51f860468193032a) (ReplayFast.packedGroup 6 0x23c0964129811e04a2097c08f025d04c6047813087db0f2c1f643e787960f9a391c6990e450cfe162833e8e571a6439547258d321c92095c08f025511461e68450814b023405240a7811a029a04fc08d013d1ca634c87288b471a6c2d14d8f8d36363a2d3c69b0b4d167e34d859e8b431a6c2d043e987960fa22b4c3cf0ad1064616381908147023405140a1811a0282244c69d091143de3ae897081bb1cb406e508d811a42326b9c68f1ae543d62298502a1e716740f350f1886a106a860c4d1218143961e390e48a5f10cc29750ef87fe102c281486190922182873c049038d439611b8f84a1bf014c86f50e1846e025286fc0550601435e1ea90cf90aa1752862c03b21891e363f9878ca18b10f4045c81f0f22024a044c0890026022a82fc6dd09e51f962a98778839b0b8c321905f0fc907160e680190389430e18c832301a143062678660961b2c34216842f206542f60a88b1e90b3050442c50bb8f921eaa3f4c2e30ffa1fa256ec77715ba1de23d2c87f0f4942d601580d6a15b0c841dc4e999f063a6409c8ec29f0704d40a18f82a1571e243c8c87f0f2142a60da820ca14b0ec45cd50a3879a106a7f7cfe90dae3fba42fca5d14ea1cd4536483f907e217c402508b80ba00c2842d0851dc604fc75150858276051c7ce50838d8a0ce282cc6dd0bad415601981f7012a411e840828893b70e344ed8166867b0b141c9833c9d43050409b81451d411fbe1fa83f30dba1fba81dc6db173d40a632a85cd0b4618aa813c14d02bd407e5d08b950e6a2e7261bc3f30db6152c2794a7f858a0cf24edc2eb077126fe36c86dd1ecd219e3308ff3079e106a42bc54f137d1fbe53f85d6849707dc835406780ce109c1258f30884b219c321424b80ce109c1258f5a86e3046c00682208497092c2128067084e0fd41f98241074a3d5c36e81450bae215c42f87ef107e0dc41b784f50596114c4ed8b19808a052405e80d893b7109c4ed4ab1826e05147cb4a418042071a125c42500ce109c1fa8e8b1eae092c7ad47af90961eba212c067085a109c7ac854f0849276e1988efa90b304dc74f442580ce10b4213827907ea21641df89db011a107c7ac8f5b1ebe133412083a50db2175c42b885f0fde109409981370a0e140c77d8683017a1bec360812e884b10b42138f59099a10bc7ae8dcd1ba2107c046842506de0cbc1988efb029a30dc493812f0a06106c06086831fe5276e21383f51d163d6c7af82430db2276c5314893826e224a42cc067084e3d6c033842d084e21645588f5890b30fd41208a410bae2164424879700ce109c5318e8a9483019c217842d084e10943678a41083e3d647ae84cd163129060338241084e3a2c5208f3e9f0b00ec2b9877c9daf13c4429c83d103d0db6429887f103d019e1b68f2e80cb019c00080649483050452049dfa0f615cc4ef483590ee20d219dc2c50675290604b8797109221641fa907a86db3d2c1b68a411f0929ee38b8a7a94832904214836d203e409c21486d92056107c367814f0aaa3b5a3dbc7f30f6d407e520841f08560db43678425099a3d447a986d91eaa154458cca770e2e141c280852d029a03d40af838d16313fce2e685cb0cc13e167a886dd1e993dfe1d281809daf11a42854ebb802600848564b19891e1dd258ac4291e9d2c4618c83b8960b11a42804a41960a29047a84b0582823a22520ca4107ea3a2479e8b05012d2c36584901f08624072584c42b085240a2415d0df10552c163cb884910b241ea580c22b0bad2bf607d80d295cb192432a870095c31c5c3134add8cf21c0256cc6c106752b561e7866086db0db47a547ed90fe1fb2568c32307712b2629e84f2958b41fc4284abd8eca0efa549c85f0fdd2906120823f1dad224e198836e8f331fcc3cc436d87ea29044498f511e5e175c42c88490f2e215c42f883f0fde214c43f87b308523d3c0a983a515263d342668a631d12023455e8133026e3be405e8045156204bc7aa832f0a9a0db40c182cb01f6034255ec85710be20fc5498f4d10b221243cb8a631d1210a47a783a510a621fc3d98153030215345588f54957315242794ab1899a107c0a78551137d1ed642f87b4954b1f4414247c58f8a21f43e7483d90fe20f2449c42b148210a421283f511263d4c7a88f4f1eaa3cbc53b85d71e9a215c42f883f15270fcc5494a9783ee018a549c54914e529fe42b907509e529ee2a9853294ef133438b85510a652906113822b1fe5224e1fa8f510bae3cbc1d384291e9e215c42f883f10a621fc449842507e615343a18705148229cc7a64a41899a2902539c14509e529be04780bd2139299e13083b10509298e0a0809694b700cc04a4a5183de29362208a49851229163eb88249483153c2994a3d8d3a1a6429b4a358d3a1a642964a2d840a021a512c0370af207cc2d8c5b107a928862a6903a941700cc0314a07846e025a3d4c85f0f5127f6318862693f309b4315424b8dba092c0a385d720aa025a420c5d70a6a21024fac2c9058e00c24edd0550bad274e36785d68faf21243eb49b3807626ca4cdc025002e108405349938a92110229ac84910b114c629a840b0a61184630b861108351c9e34c839521550ce634c872685b70b1416d8339009206b405e8030930b0ca41084979811e235e16288d692eb42944ba8a6f0e5e29ca4bac7370e7a))) (q (q (ReplayFast.packedGroup 6 0x427600f84d3029a04bc84e91630a0d467e210919ea1ab0b4c86a80fe8c070e8c0e145fb8bf61014301521b8c2a078c2d046bf83b2082a096c4d902591af635e86bf083548662f38582a4030e143864d63802600840e54d5d84c6087a6acc6b10e1932d6337830f06b621e2658c6690e6e4804352433d823e0cf2657cd59196a32c42d48cae9ab335742d785ad1ab135766b185ab1ab9268e21484391346146a86bd07d21ae200c1fa88210879485e2e285fea42b1aec19c4ac9897e2b22909c4cd086e106a124c03904920252908c42b0879457e1e4915ea41f0134906cf852417203c4425209849a029a903c143011647b28f0c55523c146862da86cf0bfd21de02388768f13468461b40fd809a00dc1e38789101a207c03083db087603f42a18179012626cc3c99179100619cc1ea5205882a17f2901c4150a05480688583b2a3ff154488451fd808a053c05351fb88c2119c8a851f9829230da8fbd1f511b647b28fac03323e7050c0495109886e44228f8c7c70f2216e411b8813012e025408980050441453e30185fd0d7a453a8f7c7e7103947ae11891eaa3db152421d51eb8b7215d42ea819f0f7f1efc42d515f9f0a16dc40a478d806a457c442878d104d47a638b8530a0d741ac1ee51e7807208bc8ed51e58f22478e40f8884a0a707cc1179052a3c31bd428051df909604c2407c80f1041477601991db910a476646d8094a3af1314409506b8b5641aa8eac8070fae0a22516c1071459474e0c4803d0af241a483883d493bf0f1c4ef51d1803e021a8e7c4d902cd4736054910ea397171431351b18d1246c20cfc189033d472605d830080c70f5440388090f7a1e340cf800900c5471e2dc90d6a38b0cec364841aa3871b3c30051c1a0e2067a8dfc031018a072a8c9c22b232546f62179142a3771e3403151b98abe19828dbc7e910f54176115905c902b203c40a51b5890a0fa28d9c03707a601842298afc90af13340a78856a36306fc85851af825e458c0955119a2320f4a8d6c05707960fbc42751ab883e05340505119907e44628d4c2fb04dd469e2b183eca34b12042d083eca347141c28186830d7a198230ec4cd0902153c1f6861d0a590e5636383950e4946861c9812ea33f02a48cec2510145466e0ef8565032146662a78500a32f04348b9519588621f9a8c9c5b920f546462288660a31f454c04c518d932216bc548518b8b560a0a88cc53f223146260a59187817a04ba8c2c41b025e1b2419d51838f26200c83e5181835e00c28bfc155098e045a8bec5550a01132e2c383ec89931324265845b22f720b440c5179888611dc22d837f106545de08390de821700840e441038216040c180515987964562853c041214d45d60218083010e080c058517382020c028b8c05b060145be05e916d808211a408480d2a2d711f42285169883a1bdc2368508a2cf1714836c08f20d94596284812f22c70e4c4255161a15619828afc1f320d545768a98092a2b710841298047014d45662e290f0a2af023c05e80d1035200c2345c0d10d16034a1ecc42f0b2a0f628aac03b047615e404a9153935e0f528a8c5c9229f171c330514d81a2034c34590b0a29700840405149845216fc52d91478f32206a8a2c813108d450e2df8812a28311fc228513f83d2018a89ec5ab07b944ee23f90ab817e114206dc02b038d035606d801701a9282e52d90ab141544e61148094a26f00248295131883a16042bf9130a26b136c33050a38dee1bbc86090a30cc144ce02481c70056034a898d0c10a0e140c37788e6a25f0e44425511f8b8a093c88f512d883a44ae37a85f8a2531e3c04c472b872a1b1c39551278abe1682892c7490df93e162178f84a2470ffc20685fca243171488fc62f0bf944763d483fca237131408d5119897e13c288bc48701f144563cc8092a227121407c51118af20f52887c047049a027a884c7170a59441e365833ca20b03bc0798030a0db10dc836510380ae00c2880c5b9102543fe3f38850a1f7437c0405089831600c2827c4c5023141162eb83fb09e541061f28030a0531e8c262811b001e1f9a7c2c59507b9334e0218203010130de05e812a961b00cc0494b098486296a56cc43507d129de1318cd2840f1b1c1ca833a83ff07fc10383008b630f1c2d849898c9e40a23bec03b0ef9225634e9044910b109c21e4883878e3e1243fc145186d21f634a8988909f10cc4274877811a42221e9c3c707a50f461e383d087ab0f1c1ea44758d2a11d223bc69508ed21be34a904e8d4b1a3c35244798d2a11e2387c6910e1d1c2e348870a8e231a44388470d8d221c321ecc3c907b10f761e483dc90db16a46b342cd857a0b32167c2bd059d0b4e15e82d287b70f241ed486b86ea4102425c2c515b1205e586842716111ff621b8a768f871ff43e147b18ffa1ec23d0c7fd0f411fce43b88168f971fcc3e547bf8fe61efa3d6c7f30f59204e43f88128f7321fc3dc4837909620da416c84b10591096442842490d322144414849909222523f8c8490fe1203e437880e8fcf21f43f3484590fa2112321c86d0c8520664358642902f21a432143fd902e0ff240ac81507f9204e40983fc902320641fe47e790220ff2171c7e705c543e60478160a1af0f1c2b9803721ad240e34d890284e71a6413949358eb224d284ec08f2139084e34d8212825b) (ReplayFast.packedGroup 6 0x414428a89798692258c4bc8a388907105c207848f0952120a44bc169082e103c44b86650cde2bb4550848f09521284241c52d0905225e4cf889712621b3c541897c912f05a452f827f061a225c5768af506f61ac44be872d06c20ecc3fb88690dc62ba4275876915992a0e20b8407011e02340a885551609225e57a816914be0dec367897d0e5a023c046869f0d4a1dd443d85550ff60ecc1b08151126105a644b816913d1225e57a86b112fa1cb404787db0716267c44b876b052e2bb4138826d0cca0c5430282fb0d4a21c4445870d0e160e1c28692e4912f0e2c44b82951191225e20c840f112e09c20b4caf515d20e14358897d0e5a023c3b7876b159a2bb43328a83133e0c54352887111161c3c28685150a22258c55a838d01ea05a2541c97d0ed62bb43b78acd0e5a0aa43ad82632402223c43a88350d4a0b7c18b88fb1506129c24d8aa1248e2ad252bc21100f223224c7c4af14ad25f64be80dd25e228e49828af525ee297c5748277131e27a414f92f4a5ef4c1457a897d02da037420c8407126a17e497b530592fa05b457880dd0e662ba44878a5ea5e305b457887e121962bd43998a5e9ff34bc451c497d92fa3bbe0468ec781622322759c4a901a125f64be89c911920a9457447eb8fd61f624bec2230832101c0478ec70c0225f44f48215213228e24becec7080e106411185fd011a25f47598f2b05322322759c229044a3aca4bec2230832101c76386010bfa009c00a81cb038e0c6c4be8a39042a27a414981d90422232403e8a829d8f02347638eef04663fe2763c08d046e08d476349a7934e258a981c39104d94c0627e92ff811e02340a88931068e3a6297ec66b059d4bee18c92f98d0a42c297bc7db13d202348658a3925ea0a6c12d52f5842a2722948c66b25214bce10181c6a5e3023c96d43358d6e0cd2977c3990e514bb639992eb8d621c3a974c3910c4d4b9e3388878a5cb05a44b1421fa0fe1e8c10f821b07f6046e006811aa55f131495789c7012d23860478161082e103c47087670e9e14b2971c6b90e1d33763178cdca5c30e341de4483a1f2120a96fc31f0cfe42c2549ca930f294b7620c8407049e17fa12ac419080e023418d81b104aa0974858829f0d121a142fc52db8722364a462c8c7118a00c286ec3250eaa43724c5c041131542061449081012d4b6633d86aca5af050c04b52d583120872969c0b901be045a968c4850b3a0c02967c14921294b3611c92a8a59719847f983cf24254b26209862a87f30e9c1fc4d5d8b7e357242bc41f10ad4b1e2d48b56945b010c516528789024a1a962c46f07d940a619885bf20514ade26292b690a7214c27952c38a12127c28351efa3de10e2960c4f901b13fae76782331fd529060098a40a57f015c1f552bd8abe167a95dc43d103e1e44117809487f31b6c1b743f787ee003c1fc92b706621eac95cc7c904414ade198813f02354ad60a28f7ea56707f40c581c2a56302ec08080d6a55f04f408b528d8b7e4a32956c5810afe1982955c53b085210fa07ec42701f948162019204a0d700dc40f881d10422004405878b20d60f52922c42b087d1ea6922925287fb16e411a833107fa20443d487c90236003491052a9874a0a22953c4c50272045a82fc1450a7e12fc82f52a5845616e421f92a386da1752950c03b07a54a7e20e84150bbe142294ec04d07b943d609990f4a537416c65a511589e64454421484f8796213a94cc223014548d691a8096a52f13348f0c41d23c14a56071886e88bf139c337845ea5271ac4385529186161a928b8c05922e14a3e17d8210a51b1c1c304528ba35a3d42944c54d08814a1e26684330a594a16015801901ad42d602490b503954a0e04d825aa5030ab41df527f871a1e0a93ec7b524f7208c21d50f1879643c293cc55b039949de09a921ca4eb038c8bc5273892e0fa2938cb33165a16bc58e410b8026042a501ca0305a549be15083bea4db1e4c401926b807a4442934c04901ae499e01581c8a4cb0d145bd50c5884e4312931c2450131477633486a4980f13e434186f8980b14a41cd8728971b2e3478585731e292e362bc85751e892e065c08b9b06862e321b1c35d06c60d4468e4c03980a335c6018343180d335e6028347069a335a66ec24f242d33567ad8f5123ba390a602cc0519aa0d6466e4cdba4c633c466d834319c9498e9318cdd069e335a931c34906b63352075c51322f1039e07580e7006149861ea925f921610ea92ec03700c1496e01d8094a4b337746e68d9721ae371292bc7a9104549563c8881f0879494e2b983d48f7718b490b47a78f761e9a838d0710349457601d915ca4a303c4018524f8b360fb2512c3c71449493634d86990c55492e3588d590dc621a444652498f0a190a923c51110dd4916485843ca4871054201862d0bf149063c2888698cf16b463349e5807627941e9523f8d361a64310523d809203423bec3c70ef9472602480d501a60b0c8e4523b9966356c2d78d66a47312241f084baa46f16dc21587e693fb1c5c4fe5235a0ee13c2919c553245548c626284f2a45f12fc2148812a45b154c62b450b891e0fa2282c5050806142a915c481221148a609a8243012d0cf6360833ca44f00ec8f9519f807e467a27ac83f09e948961e9883f09e1488e2109094a44316e4110521f92160f4a90ec03b0125)) (q (ReplayFast.packedGroup 6 0x433e01e857b047a433a9cac2c3058e07229c9c42708523f629c8c2c90586035a9c7c4c7268d4e362b98aea8fcb1c5c3f2538b8b5e2f3a9c4cbcf270f16b45e553858082040405d80d2a70722149c0c90b24d54dfe2ca9340a6fb089c954537b840a07f41804c99850209f464c537981d20c029bbc2d524794dd603d84b6a6e7040405d80f8a6e34d9c21e536f82aa4d829b6d36711094dae4309340a6d315cc01e823d0f520fd4867536786da464a7bfc7b71efd1f3e11387cea68316fc9a053658a561dd29a6c043040a4d329b1c02b03854d8609b8f7ea6bf0e641c58774a6bb14d482e535b848241629acc6d90bad4d5e26293568c1b098c3065349a692176a9abc13909e1297e2348a5ea6ab0ec42a28180a6a748dc40e5351829a4d3e2698508a69b0b540e1534b844e04dc1988d5d21764c7a28ec155098e14729a4d3490511210682f86dd10814d264a987d0a68f04dc1fe47cf874a04dc1988285043e1f3a9a2c0bd0292034a464c4d911914d0e2bd823d0ba94d06131860aa67f05243fc533d87620a22951d2a312f146ee20f91baa67705040c0518989a6462299cc54b266f0ea40c051818382460206dc01701b54cd610082d5038944fe025913f14813e0e0488ea11f054cce4648150a0ef41dc04c533187960fc445f532f880610542ff529f883a17ec94f8600935f02644d783d2a33300ec09d83312332026273ec53b0a8e39f2737c427085239ba996c03b23b3476421e48fb8af2062447d532b8d360fb2994c41d0bf2105428051eb87fe47aa993c04d20d54c968d98978a64710a4990c4c70fcd465625f85bf23294c7e263815502314c7627983f308754c6e16482c5025d03be07780e9247928862a18a20a633150421d53178a9a3cea549c09915260daa98ac205010144d626e9134a62710ac8f6531187a64c3e4858440a61b100c20a860091c7150c21488e2a617238c0495309803600bc0e1440d87fe103430053078712212a982c68921614c0632386550b114bfe34e80f506014bf618c92e0a5ef15e48b252f58d021622979c14122b942762ca909ca5e300ec8d98884a5db207c3c89226a5cb0f54971c90b25554abe0a1915c91f700f447d5029827e40a286ac30921a9455e024915682d319b40b4528d827a4aba84ec4312519335e20f909c86c70d8c66b51a5884e47b230ec43323490fde219861c802300441fb51c78456471a95cc39702cd445e02c9116a563010495852b386164bf294ec043256549ee1bd92ec87030e04971524f886a493a8b5c4d522d5433e86783d4a3fb107c8fe51eb881a17fa8e1c5bf04412f665eb8ba10e7a2f628e0d1b3087946ee26990f0a367242c1ea51998f2e16fc95c516f829645ba8c1c7c9244145961ea890b2421441e27185d2a1f31a242c150f5821245d2160c2c1057e446a4b3c9670c41438e02192f2a14f0fbc85350d38a8e10fa844d2a121ea48724d9c3c71365415e2a484f094df052c5375053884e4a727fcc4cd23313bbe215925f22213b1e2bc915c9963010c82b4af58866106a578c0c300612bb625f84f295d306242bc905295ab090c4414acd88362ad61e68ad4954300dc11b918301292a0e0fb862920f9297e20f814f017a134c8b291f894af012c8d94a39829202f48d94a1589e616d48e149e984a618024e4d2a3110925f601a897c934f0f2425f842d0fcd267e294833892fb07cc8f549798a8611024b1c4f1085224c683a927a824f049c88348fba3820f52464c0bd026118a68dd88088c4718a42068622912f108405347f9817a04a23fbc3cb00b642223fac6b70dc51d4e33a88788917023c04684839d423a6212ac513252905a61af85d10dc1059618b91dc815702ac578897d02ca297c3b28ae882cb02ac5788165011e426451c8343142a0d1c49880c711f6434c04780ab15e2059484c8a39068e4c0449841659dde059452f827902d21fd444587f910ea023c0558af1213228e41ba897d0e5a4bfc2aa8acd04aa2bd43a48aed06221a943348469154109564be872d25c6143428a90f912c505960558af112fa1d9c3a78acd15ea23840b289630a2a3cd20b4c08f01562bc484c8a3912fa1cb41ba83b3061a0c444cf8aed21ee2ba2055c97d015605a452f875915d105a60b48acd04aa05f447d425582d22b34055808f02ea438c4b1416981561f8451c8375069225f439687530fee095457687f90cca21d435240ab82d2297c05589e909060d247fc4483815627a40b48a5f0d9e25f424587770eea1aac241830d061e267c47d81d90526295a241c48b159a02ac4f4816914be120c13c8175134d122e05589e915ea05a452f837b0d6225f439685530fee43e44b182550fea222c38692ed0c0a14641388ab504f2122c24a8aa119622bb212ac97d0fee1cb4046897881572bd40b48a5f06f625f4396808d112e095405587f7119225e61d982791d8d23264be872d0ff221d4574876915da199435247f786220c3c57684af11f509561af8255139102ae4be81690d9e1dd45668a5f15ea1ac439680ab05be0c3c47d84a9093a2a8455a9051248e428444040ab959a225c0b48a5f090609e4464808d02fa02ac03c88fa84ab0d6c12a8a14890725f40b486cf0eea2b3457a8a5f06f61cb42418aa10fee0ecc0ba89788fef2bd40b48a5f06f61ac44be872d0fea1fdc445886925da) (q (ReplayFast.packedGroup 6 0x440e16382c90796440aa32c14d28c951be1e582c705920104881546d88d251ae0208109272101d6036807513e91fd633887f4a8d301240e5546797122dfc1a18b9496470b141618b2516460d0c593546589a64c6aa31c09b016140d601d8233013246643c7800d0f464ada007c135001d002e0059236801f1e8c990800f22fd158e2b185a0a05f40bc29f903488ff10ac9df40c188fe0302a30c10325094ffe01993fea7334e6440e545f8db60ea43a152618ad64982a2ec0bd02a1516e23790aaa88b102c284480d901a515a88ec4c7223a4c7a060c0c12889507ea2b941f23e951663199458a3f718cc8fd53298c6617ea8fdc5550dea107499491fb0bf1516637a85faa8af01347c25455865e04c28cec4212339514e11683312385457e262804d085e457a41dd19510762bb29a3c4c500224d1aa28c13b24c700e4931544d845e5132a00d40112f1513e2a6843ea89b10ac8ec944b80024832041d1970105318611882371d5530866308bfd03323082a11c9b70332272a8e1c18923854bde119822f1f594bd61e78401082617fc97a85fc9a0b010ca114d03807a4bda648cd03192216b46825071a4d615e483853f981d24532418c64b10614ee634e84b6a70b00ec3c8880101260f541e9813327094e9e3bb84ab0ee54bb697691a4a19311a48f04163871a03a40b14a218a922882827c54b20593ece32790c89f0f4c5c7984d67846e3eca66ac14302823cca52bcd671ac216b4659411988d2458a08ac115023200341fd8220839b04d40a08f8680c3439401d904f00c202543c8881f1eb625e47b48885251501868728f370282413c01d80950f22207c3ca90751c86376c6ef809119aa3d6c056921112f23db47b4843514ae3d8c0e680611ede3c0424085530e2e13642964a57807602543c8881f1eb625e47b48cd5028245742bb856d171a1e4c401878b0f1e1e8c4f293f91e02023c99884531c8601249d3814b017a295c9dc80d8a7f300ec04a8791103e1e3c3d187970f920cc41f9843ca74f13346ed8ddf163e052c780854f27f20cc49d3852ea893510406d5447a39e04ba7d9c2331f6551162308450a88713342975441840207ec1805433963a16ac597504fa1ca413a9c2c56b08a64a7a98ec427087545a61199432a2c308cc799507784663cc2827c2331e6d39f673e8e730a8239e21fac41d22d21424377916087e70fcc1fa8370959301049c280d905920c0245ac1892331087e01d814720ee04f20e6c5470db64c7209ec6db1591018609e89e508aa00ec04a879310060f54339878b0f1e1e8c3cb87c9043e4adc198800d000e02e4827822100c222d41c185c30aba0c4c0e881cca87b10748c48a6f072650f2a1fc15b060150f619d884b0b9217e26e4cdc71b921982a1dc4150a1150e62158f6a89ef1b6c27b4fb3845e3ecaa1bc84b0bf550d608480d0a61f4c3c1ea5433845e3c22a18d2ab1e2550be10190a780ae429a8bbc08522ee0222a16d42305660ae41c590930f050ade180934f056e50ae1c78626a8530974159542782823cc2a12d2df01ad4d3e134934ea8470b0c16381c2a69f09ac1804e638282050c731516394de46248b1934ea7cf0b0c9f354218aa64422a0fc80b0f1d5076445870ea8371c1480f87370e722efa7cbc14702763e5aa0cc4df08354f362bd93cca82f0e8c0e454158042006404154138b6e174aa08c6990c4513be25f84eea6a74d4c908540f8056006406c53978af64e5c839540d85aa45c2a05c6970d321de2968c4350ef61ddc355871922e20fa496883eaa8130d6c5ae5407a26a04c290fd21f087950162dc93cca25309ac38c8622843f0cc409d821f225142263c888012111239e23388e6a6ab04d40aa9354a8071a443498608a69f052c9a75401826a022a9ffc42b23b1295e00f8a5695db14fc57653fd8662087a9fdc1d913094fe626284c8a7ef0dd40e653f589c613229f9c3b103094fc61e7818d006147a62a991e8a7df16bc63053ed8d02162a9f5c10908d212ea9f4c23721ad187e24083ed0c3e14b29f3c31906014f9601d87a8a73700ec9cd53e38076495489c532188624c826aec3311ab911ae23582d901ad4f8616a80d4a7bf16fc8f7436d86da10e29eec5b90456277a2edc2410dba176a9edc0b7256d34b61988d2ca7b31b7409f84f2a7af0f1c88053d58e9e09ca9e9c6850a094f461c583ba84df0e2c13753cf83e6067a9e6c3d510aa17629d9c15314dd1ece09b936f0f661e949d9506388ae115483153cb8ede0efa9e4c7b50fa94f1e1c78728a743118c9d053c5903e264a9e1c4bf22014d662dc9358a78320844c952cb8dda1bcc96553bf806e1ea29dec6c9067d4eee0aa84c70a3d4ee60d68030a76f16741f653b5826e4ece198931ea76310a43d453a1817e45aa4e9d1fd2742088c4e953af84824aa29d6c18d0ad116c61f6858f0b610fde1e583f6960316e45804afd829202f457e47cf84c61f3a23ec1e903910a1e23e9108842f085c14353ab866204dc61153a9826e06129d3c153023145ee221917b13e14e962db85d6a08b090436e814520894e8e38e86cca743107c0a78508a73f0e94131822705090fde1fb9212a30f05248c3539d806e4e6e21387a8a6ef110c0e6506ba0d62212083c10726ed474e11291d2a733131491b51a985ee46a29cbc8070a6a176a92fd25f20e5) (ReplayFast.packedGroup 6 0x361466285a9198d36162d785ad1b0913766c9833b017a13748c2420985ea0b9c1044a83806e2a0a421c37110852b3626c91f9230e05748e245df8dde177c37b8acc9bc71e3c8fa4ddda286207a6cac03b280113c691b84f09a3b017c0594d01a4da498a233c4671ff1208e411899286370c6c97c46e983b23772372c6e50c7e1ba267ec38d02cd33ee0d892de98eb0d941a98d1c98e731cc67d8c750a323402639ccfd18e6144463b4cfd8a26145467e4d21868a0d7c1ab8d209b23378c6c88d951a9548a679b8d6704623aa28dec0b32121378e3828de29a871cdc6a147f5869e1fd2235c04908d546ee04791baa0a70f248de4789844a4b5233bc57f20a50b4e19282d289b702f43c442458cee0912060c4db018148960299372a41703a495c5185811e46128dfc049237d468e20a91a2902b16fc40a945691f707cc47d52098d86106a8fbc5bf2645262e1f7898a93fb10dc4fe51f18856165444291dba6d620928e7c149013d46e69c0843ca0d700f42bc930e907f0f5441f84f2a0a706346dfc59b1b7d3abe0df80d69c13094c2fe4df592ce09b26f9c62112ce420a6f6c3b11e7537a630c83990e49378e6c88d951bc509d61cb82749b2b1cdc6ca4de38e5e35226cac73d1b2937761cb92fe9a871cbc39a8d429bb30a3c19093d09bab1afc7a285751d551afe2b985791d5d0a4e14986be9b8f122425b412da66604b257ac4d9011e0f2c57a4dc5a60217e2611c5b726b5307e26a84d7082a10dc38b862d0f7617f431086f1237130762a491ed103e20f44a9904498070efc5b0456583be15942d142d38ed623ca122c30905a508ee122823f04763eb2122cfc7048a3e8a1b1cc0306c6308c60e8345183d308e1ab834b1845370e3978b9e9b83506c5e14dbf8b8e15a2285c4a50a1536f6026842720d514962928521083536e620e86f50f7531fe6a98c7f0a2a35a26d6c42723ed29ee21b8a7a9b4f152c9f947cb808e48223d6c22925ad0dc63d687cb06e1366e03a8e089b33482c8294d9790a2001483f9220843b001410e4d0588d203525a1c24f0b112c8e21b8ae0858f0b1c161804903912b262e2841d2425086e198821a8f8b0bc417282c71b2d0bce10e826301fb1f14141407580ea369c17980fd1bba090c564881f0f22025c9148133239e36f2564cac912f2376459188851b8d2c8e2208993164613346ea4b238a7215349158de8959303f456482f300ea03f4591822b045236e2591c07501fa09e417980b105e20bbc136825b16b52b261318de28cbf2914220465d82420542179c0fd1b860e9403a827905e60bbc17283b901622b242f68b9a88fb00ec8ed42f39b8603f403a82f304f20bbc17283b9074a02c45b042f380ea03f411482271b5901d623e842101fa09e417782f30cba0b941dc8dbf1b86094c11383a500e911f607e82f30cba27d401f8dbf1b8e0b1c16184271bba370c21e881f104a254c3eb905d275e15ac23e465d81fa09e417782e5044a197417983b9084200fc04682c705860b246e183a500ea2c8c04d88bb15922e4c01885f300e6197c5cb4b23858a473c9d58dbc80eb00fc04680a319ce26f403a465d9b8a03f49b48ddc85e7341417282f101fa09e417982090cba36645918df503de08945a14d99844603f41798d050cba2c8c6fe8df503de23ea591c0fd074a03f41798d050cba09e417782e507720bc410482c505862dec5c28b4b069a0cc40f78b23029237b232ec27905de0b941dc82f10412197432682c31b32366c11c83a516c2197c5648b970be6162a179c0fd04f202cc84880470cba193416382c305e6424411192589b2f0b0c10881c29a0b03f413c80b295930b141618a6396f62e141a78b9e8cbf2d2c0cc8b7a85e7160c0e540fd9b8203f46ee82f314c6369c5648dbf0cbe207c40090731b89197e32e865f0c9a19646cb88851b91298e32e865f0c9a19641798d971b92478c32e865f0c9a19641798d971b92109c1e48ddd0f2209246df8d05044647c45314d979b8a27d40308da693eb02344fa42f39bba37cc6d38d9705de0bcc6e2803720fa15cc401932522ca20846ec8de32512264c6f48dd50ffa51940af4df39b2e4fa46e24def80664762531ca63012e04cc8e74a639be609246f68d050446298c6f74ac9849a34124fac03f2205194e054908c89e3207492240fd9b8227d49128da705de0bcc087815f09e204d4a368d97161a1e444718dd9099a138432e86590c9a197c2a7852f1b9203f46e244f1826a043c6ea8549098a13c422981510ca513c627892351086088c11787991b7e47d46828d968ca70bc417782e50ca60b0c16480d9159201246cb925d1b8948964fa92251b81473e17782f3058a0b2409491cf2635489691282c5231236f2912d2251b2e36f46ea8da7011e51bc6e3842723da207c3c892d7044608bc6828dbea44b3714912824f1b4e49765748dbea44b0b1c1618dd51b4e050c574915d1b7e15aca3449f59b8209448cf8dc51b2e27d48fe8dd493eb27d4022889693eb152401b8421011a04cc0a48dbd098a489422980452722370c07d89f52782207c41087a50f164adc003925ca783152432e86590c9a197c8d2843b1b9210ac8ac8de293eb10444fa804b24ba1e2c9e04d0584063412a3ac41d22b151ce91393c58f224f12a38c7170aa61dda471c13511c62c329a3c235268d))))) (q (q (q (ReplayFast.packedGroup 6 0x76c5abc3cb0b4521b609381ff052e21b49c38b5490db0e2c34d81e327cd049e0938297179d049e0928b8f024e21b45b54b3f981e057a436c21516ed108e2f38422824f07fc0db81d7035a06fc15180ab15de48ec26e812703b6084e03883e500b907fe0eb82a703720aa45e281b783fe04940eb81a903f606dc10182a70552030c0638213175212b459f8c0f02be21b259fc38d10db21b45998bbf02de2cfa436c3cb0b52233c8208bca87bf10d4313841522823fca109c31d01860a3c15482c307e20adc825821312060e3c1e785cb0c4e103c84542b790da35820ffc1d703fe0adc5ab856b05420a54156807b148213745e3869b018e076c09385650b0e4f9c1ef838f0c4e02b420287ca96af0adc0ff856b03ae2d5c0d682a309ba2f1c0ed807107ca0fc25e3cc0d160d2d5e0eb8049056e12b40eb856b038e062c15b81ff024a2d5c93f878305f20e3c1c5942d018e15ac52080db27e2071c06682c3221e04a45e38bcd27a62fb25e3c587093618bc2988bc71852302c6398c4f0ae63cdc62ac1371d49313e7a28c2f846a3afa614c531039a309c11b8c72984f050479a4bc78a622f8c79a8c0b00c2405c5e38f9098173b342b98ee897db2f3487781a52182140c20e862b0c692f362419432978f0cc46134b578ad6075c09280cd0586424c34d84dd018e18cc3b2910f0a0a2f946058c291b5e37fc8728f36856f15ac91d82ad056d2d465a88bef18020d4c5f64b518a624214639836906a2329215bcbab0b5e2d32107cbf10b5e31120ffc56b03ae005401380c703fe071c150824f0546137434d80c70832105c203840f03ae033418e82c305b2122c28185090ece1e0c37d82f50caa0adc2d041d7819a0c7498292df25f6031c0eb8407082e02ac284820f019a4bec0eb8407018e105c28482a70916226a364c0c7041f122c0ffc93d0b5e24520ebc31d2162192432280c701964bec96f9305024a0b0c0eb93e721260e3c0ff8223041e2d442d185a10796466c0ed83e524760ab4317809f2452359c6ea86c896a313741568b5716a234cc62f8d871b12362c1a8872f1e752d465a88bc696af30a479d8b570b564b1a5abcbcd0b5e33243978cca841f0c74858864925be4c1415482a7041e2d5c03f8d5b10da2e9a0ffc31d03fe0aa414d820f00fe33da5abc31d041e01bc2d183cb185d07fe06380c3071a04a418e90b10c92032c97d92df260a03340ff85a307962d5c91d83e5185f466c0ed4b5787960ab4151919b03b60f945b141ff89ba0ab4151809f19222d5c60581ff1e6e4a7c74c4c0b982616a460841ff8aea3aa47ba8135163d075e18e90b10c92191406380c301964bec96f9305024a033416182f503fe075c09384dd055a0a8c04f8c2f189e302c6484c4fa45230a43644c2f985e1372605c4dd0546302c5abcc4f0b5216bc5ab4c4f9a12304c1aa8ce298170a8c3c1876f0c66141479b85751f623aa40a18c0a985f18cc3c14bff98d216ac5ff4c27984e30b439a8c2e985330a41a9836917de16bc6164c2998520d4460085af18dd30a669b85ab19491b26364836906a234d25a8c5ad16a1303ea2381288d9331946148353181d049e0ef812683ff0bd420484010822104c284812f0d920aa4153828f0536412c0ff85f90c4a42546278a3b139624cc1a89228989f0f2c8af8ea1113d1b2601780230d92079c14b84dc8d930f2c17a81e30b3e1b2431887828d93104c20085f90d920a840538b07181a28ec4e58af306a648a2606c5af13511b2684a9428824b0c741c48125181a42c226eccc5199a3632146c31d05860f2c8b881da824f07940ed412587120c74161909b0f060ee406384dd024e212c103833b0c9e191c32a8fb328820a3409290df03ca1b2496a4bb189da13ac5d846c98d920a8c319858321cd2d5e5fd8c9306d233225a9cb53174e16b46228d151ada35346aa8cf91ad613ac1c286070cde313a5a9cb5716a6325c6568bf1196e32e46468cab070a181c2748665189f0da492546c98aa61dc424e84b10a5a0ffc3e580ad056606fc6ad8cb30b563582092c28d21960c741c4833b1f660ee406384dd1b26049406587f70586193ca2086c90caa081c3c1909b03b6079c2048c4f0c4e167a627c2a30c624af4873428d863a0e2419d8fb30c8e0b0c1dc864f28821b2432a884b2136432c14681e1052e439c0ed84010bfe160a5f2cbe51b6a05146d74be58286050470044dd8712137461b8d9289bb102c20884dc97c72f8c5f28c4f0a3231725f2c5150a2631525f1cbe517c614445f54c0d8c8e0cea5d9cb35176613a45e04c0b981a30542738c0aa5ab0e240b3509b8316426a578d1812609076e0658af083af076c0eb427583b209d295cc6b91116098c9004afd88a62bf2936c5b50c01137620184dca2a700dc8a98a5aa4bb49747964535902247bc3f385350ffe174c27383d0a4bb4394742431b83620c6a0ebc1d700611b0e3618722a4b3107426686f5252e141c2298133136548de1e39194a4071bd428250cd80b2433238dc71b072e14ca0d2c405240506760d28005033948d691a8fa903ee395291ac1f103e6397285dc331276a062485d9220a2bf3cdc2ba8fb11eea3ed4727915f1f5d48ae7d683311eed471632d865509bd361601a93ce958b16e40c485d9158a0882663c03d2799159e01781910cb619542b39418998b) (ReplayFast.packedGroup 6 0x40348e39036832303340ed856b041e12b424d819117c615846268be918de314c33988888ac3199c2d78bf317c230044448bf483b7032c0ed82d922b6158435c90db041d1ae635c8c448ac30c7406684ad09361dc45f189572362160c86d80a70ac20ffc315863692af318c5f38c4b18ca064462886651113139c93a41db819a0c749828c4b18ca2fe41079235095a076a15bc067183905be063816e84b722241c0420f841e30fa12bd4331659076e273819198b6315c2d78bf682df04945e6838d0ff100665e6838d024a04cc3fc801880d30adc6ad401982de049c1df87670ede04cc5da8bcb019a0c7412d808d0322104c2028069014e004c00c81da80d303340b78127077e1d9c0998191080a104c18e8bcb176a1dbc12d808d179a46c44ab9095171e0efc3b6876f095a01a4104923a83230c74066812717962ed40b783bf0ede1d9c12d876d04ae06448d88a770aaa2cf253bc4210bf10646061819084af0c74066812717962ed40b783bf0ede1d9c12d80c30eda095c0c8c31d026602340c88047014e027c20080b300f201a45788c0a8323023418e90b101961924053809f032210045dc4257824e095c4abc31d2362049c0b783bf0ede1db40d884ad2475095e2e7825684b704cc241895714ee189c12d912d236210742ff4a7787fe51120b7c133179a0e345da8bcb024e049406683bf0ff205bc2418505034a43bc37a87650c4e096e12d81cd176608d409b8c2514ee050474b4c2582823a9a5d9cf1b045629dc7c481351d8907360e68f3682df04945e6838d024e2ecc084816e967b2cf45d8c1451e6d05be09987f9019a141418e8c1b019602cc5d89223013e46c459e857302de2eea59ecf37026e3e7a0b7c16f1679306e60d8145026e3e3a60dcfe902723e025d9c08d0266049c066831d25f22ecc84691fd16a630360d68bb9981a076a5d9c127077e1d943b08bb3177201e40594bb98266049c1df87610eca2ecc18e92f922b62b9404680c301962ee4053840118164604606c0690165302e91d807b01652ee609383bf0eca1d8418e92f9063a46c491d81ad019613742d183e516ed2ece099831d25f202340659095013e10048d8831b035a48ec0ed807100ba0f9426e4bb182662ec45d94b41997613b46614b3987fe100c29945dd8bba2ee45a0851116712fb68428f349773144c28a8bb8979b0c7409383b8976b049c18e838b07712e3e18e90b103b619240c841e1871607849f34b8b80b610d49db4b678316071a5a9c4010822140a0e6c1cd18a92cee09c8ef4965f1dac1d14957880a50ea49cc8591e6121b628c92948ca3423415091fc8bbb2f0c5da85191675075e0eb8fef1e6d075e36d86d9201d06de61d8c4709ce30f2093c125019a075c09383a3096212bc06383b50ed61d8428280c3036e443c6218c0f090507fe2458938836f049c1d183b5024a12c424e84af018e1dac3b08755019a141406182a10bba303c29881ff036e0a366238c2506a630220ffcc7f1e6906de5588d53028a04dc2a18f9c824f21b409382ad03fe075c16c8b8b00f60fc40658957024e07fc15680c7019a075c150829510da0b645c58b8f0fc6122c06184dd0b062b9432881af093612b409282c30fee0a340db8bcb21260e3499f853116a62d9c2d68b2e96cf2f345b38a2115612f3679a8f3b0a8a35d25c7c2d90186032c161869b21b6071c0c585650b0e2f2c1ef4b8ba476436c52b495783ae0b644368127055a0a840ff91fd12ae2e2c86d923a9717049c15091fd036d255e156895696a7320c0b78d78965f33040b78c7092af06dc52b486d824e031c15080cb112e042405647e398da319c5fe45dd871a2cfa0dbc07b0159049e0ff81d7024a03340938b8f054606dc34480c7221e17743f1886d24fe1fe45a98957171617943c18483071e126c5978bc8971703345c781b70d12031c2ee87e310da255c0938b5324fe075c8878125054607fc5c58bcb1799255e28289570caa134490c8502979b1c0c3fc8bcd165f1fe424d848316a216b45974bcd8936120c5e4c53117c63cd25c5c2f50f052d9e6bb83551a612d4e344855f17921e0a436c1b70d122e3c31990db03ae06dc3448b8f0fc618cc1da831d10da07fc16181090b060fc43289171213e4f9a3f1c5dd03ae06dc34480c7024a21b45c782a3024e07fc06682c316ce1c145c587e30f061cb43b28b528fc71ae488782f9071a0ed43fc84830a0a44c43f18956971706dc3448b8f0abe2e2c5e4c2f50b4218bc2c14b8b836e1a245c58b8e96cf2d9c5c74b8b8abe1e0c319858296cf2ebc1c787590f051ae65f885ad188117760eb81b70d12030c0928b8f024e07fc06682c30ede1e0c17c82f5071e1ae42568109092e17742af857f16ce18d421a805c8bbb160c2ee85e50c5e1684543840b16cf0f9c02e4a8788a21b3433046b98ede1e0c1c782f505f21a2406181d70382049416184ad092e1ae49f891810822104c55a89410d991ae62078a8707d20df20dbc12503ae21b45c782a3024e07fc0db80cd0586290406580c7038e443c0c58bcb17921ae42568caf0aca161c21a92728d732eec5c587350d722d9c5fc8c1b18960c542d686690d4a317c4388587111618149004b6785462f3479d835116cd2f3684987650a0a2f925e5c699071e4f9a5c7c86d03ae07fc15981b7037e2f125bbc0c327e2)) (q (ReplayFast.packedGroup 6 0x20b444384590d4e19ec6af867f1a4e19e46b7927f1a7a0d6c62985730dc9073e62a8d170cfe349c15e867b1abe35bc3378bdf061221e43ec87df0f0a42844168887039e10b424a8d5709ce117c22d85730dcd10b65ef866f08a62a646a884b50d2a110c070886f08f227c429c855d085a12fc8a2851e839f428433f8d2706120af43248c4102e635946ab84951aa21a5443e842307ae073c2d14c5781be038c5ef849d1aa131561c583251682192433d8c5519720a3c1e04c559abe16ac6b4921b1ac9314e19584af12a2355c39f8d6e989313f43b189d68f03314c3c08d271a7a355c0638c4898a7355c69e817d17bd1e066b68d571a7a1d049488d3d0f02355a624c17b18911e066b683110cd6314c3c0887298a70d641ad8343189235bc697833d02ea32022c6c4ff0b193146190829b0775313e190829b077131363b58d6885a719ec1694c4ba4aa025a623c76f24dd31168b883ec88f71a54171883708f5310634981d5084530fe2d78ae698771d6493741e38c42078c31348678e2e18c488484990ef111b62b285a3079e00c2232c46508da219a230c6f5083a18cc12791fb0bfe4cbc2c0915108c24782616c03d0b7208c44ef4c0b874a05048404c0998163022615c1411c9530a69c291e2984b35e46bd873d1a7d2efe5e08bbf0e7a2e521f3c69d0d360f9a60cc81f04464e12609cd811b061cf46a24c118c5e485a606c2eb05ce059a3fac73b09ce1fd22f1c5e30be2106a605cc0b19e21cbc6774c0b8e6e1ccc6844c099a1a33cc39e8d0a98030c6419081c897ff16e411885d497f7512c8b24bf987e227025fbc6eb0de22ad25fac59514c92fce2d78a6c97d30fec2e94063806e018a104c20921592f9e210804502924b3c5e580b2907f17fc2fe86cf0ad620fa5f1c41f014d157633686b30aba190a5f0c677227619825e6c83d102646842794bcb84a2225a29ac3c70a69258e29d84bf12c52f260a584d314de136c0b34bb989a602f48d74bb58aa249621f5c05b0b3a0faa5d9ced7087103f607e8788972308cc8ec4b8f80ae0fbc6584b83948207140638cd296ef16e411a905896a3151c220421d8452087489c4ae1886e18b45704b43857a0de482d82ce90db13ac1b386e287330e6435d921504e61bf456486fa83db19a443681ed0d492d0619288f2965f0e3c8414b2d872e4de2167c67106b60b3a58ed0e725bd1906221845c8c7f135c296445b8c7e190422d4abd8a320e1c43692eb106e2242543c11f11ad287607b925092af038407f46e38cde21e43ef8785105a221c22d86410dc524f636188ff0bfd24a621590d2922b10ac749481b968617e2217c5bf085e206a444c235102b06242bd85b920e6331c0d18807069e460a3f1c4a5093e1dea392c2271e611b261e4842f10291ae639e8f3a8caf01d470b45a580ea37322d0d35d0f2d158646585058b522352276cb8306862e42274c52b073603d419c86570911108e1c180df20c11066312872487c72efc5e0872f1785076e59081db163d0f863668ab487bf32f42768cce852f0ab41e0428d87160a5c1e042138d8a41ba0c8c0430321083e109820f09d6139c5f94213997e330c2748c00841f2d045fb41b7882e1044018419183fa2d9a093c03f112d049650e8556819710a48dc40c3880e106430040778802104c3004071a27208a48234019863a049c00c82f5077101be28a838725d5006609380190322031c0378b2f021202d4598406f8322031c0618019024e0c740378071080e100403b8af1036d01de00c80c3018e049c037807702de084c1074077863a03340928bcd05f200640618191018e032c093806f00e22ed43449305236201dc256850508460f7a03bcbf1051a3064604827b1e3501be18e820b064e01dc037807f03520702055c933015600c20e0c929125600c2038c191018e00640938071036f083c474927082df05bc5ff8c6282df05bc5fc85a917f505be2d685af18bd01c60b78191018e032c06681270ac24f2c28280c300322f341c682f91796049418e91b10b420f842d281c100e201741f18bc9036e2d442d68c2b18d60d4c60841c1863a1a2498281c1019a0b0c57893f10822104c24d8a868b4b24f42d289148c1f102496443e18d120b0c1be855f224e0f2c1f283e10c1e2bc420b8a868b430c7434491b1024e032c06380190d72436c89387bb077d158606380c300322f3417c8bb5019a0c742b0868907be4c122b0d23b01962f2c09384ad0ee20efa065c0cd176a2f3417c80190186031c342831d25f2049c2d083df12ae48ec3f18bcb058622242b083bf031a1bd406586c90155032e065821316ed255e0848326911303345da8bcd05f200640618191018e1a1418e92f9024e16841ef80cb17960b0c3f190af0ac23aec9f843df97960b0c0dc87e306fa157c1ef45a1824e2af20edc27b163906de6168c6f06a6304a0c8c0c70322049c06683bf036e1d949e58504836f064400c8127077e06dc2aa8c58836f06440468127019a0c7429c850516a642348fe8c0d25f106460c88685018e0c7497c915b0e061d943b08ae50032049c0db81db018600645e682f9176a2f2c06682c30fc615862d183df87be16820edc31d00f208420dbc0c71661064609383bf019a2f340638019071a2ed45e5812702120c9c0c892df096212bc24e853117c6456c0db8e731fc6) (ReplayFast.packedGroup 6 0x8ee11d8ebf1d6a08e4755479b8516083469792d90bca163c092879b1a6601f469aca91152a1cf449a8a529a67049446c88d50e7a24d445d479b882610243cd862a9a632a4454a872f153534be145863a9a4f0f2c70385951c29345e37289e09987089c14dc3cb1fa616547e4428b8516330c14d4d159a2a275265dccbb13613456589835f14d92fe65fc88a69a130f2c7f385951fd90a6e14d8d090bca17a41e583cf0516167c68a812525b20aa465c4d1595fe049400d80230796343457d8cb90e760ab45448ad307e212b40404d0d879e00bc00d86031a1719ec2c44d0985360f2c1e7828b0b3e04946848d0b054617b45328cb915fe1cfc54484ab15a5342e00d83cb079e0a2c2cf829b1a12342c8ce89cd1a1a2a2474383f104064bda686c9cd15ce00bc00d89a5038e065c97b8eaa9a172b9c017801b07960aac15289a5038e27340cb92f715123aac8cf83f09a130a2c6614cf987e22fd62588080965b2a142d48a9085370a2c596841308020a6c2fc8bf515d616a42d58b07198b25c44d44bf585160f3c1e5859f15f12cb61e583cf0b3e049417282ef1bfa381470983bd07522fd214dc41308020494145829b0bfe4bd467183cd255a33145964ce387960f3c2cf8e071c2a165457c4b2d824a0a2c14d92f5165a3176017801b18b9333696c81c2965b0494145829b13a2104c20085ff0d820f2c1e7859f160e2be45878a430e6e29a410a89f3051e206a14dc3cb079e167c59685f30cf631fc14d8ccb960e2be440dc5ad13510a2e1458409082618bc91f8401079e0f2c1d1864d198e0ba419486a90b462ad466486210d76206a664c401079e0f349848589229d331e209840112a223cc33d85f88c9b0b9432688f2851710243178cc70b1e104c31082070c4a48fc2008b07148616a42d68aeb13520a2c3ed8c1113a229a466283451bf9331e6cd8409082618bc91f8125079e0f2c57c89030b462f1c17482f503c62bac66283bd18fd33162098401079e00a420490a30d7643f2661c3cb1e8e165479e4cb999722bfa65fc9d5139a16b44bf4cbd8e6629b265dc98d0e7a26b265ccafb0e7a299265bcaff19632c4c2d689b0995b465c6694cab932232965488c978b5a2a22649c3f1191b294c548873d1529320e5878b070e6e29a2640c54b0a9a401a63fcb0b160e1cf45344c7195ae2c2c39d8b0698df284c39c8a2a98d72c3c3998b0a824b0f2c7aa81251d2a3d2479d8141218a3d7a5fcc5ad11a929fe53f896102fa25524dfc9031319177e0a08c4a824b3d7c7a485df1e560494128919f07963d547238037137e200c41091a523fa3d9a4dfc5df1e5604948cf8251003646741e5841308020f3c1ea856b224217f4155859f07e2264440ac5ab151104967a48f3b0bbe3cac20081250f9621dc05483cb17f220542a481331ede3d544df91a50292207c782883d24612fe62ef8f2b080204940a787ca902b0f2c81e9025273a39e2092cf3b024a08b411a8fc4824b0f2c2ef8f2b024a02a45fc82231e763d2478c88151edd31a6634834506922762634c9bd06a629c24dbc9b7137a0d2c50249b7868a0d0c4db4a7f82e605c452e41258802006c0508f3b024a2a1c63488b711764bf453f88b323560d3c38188d8824b177c79584010036028c79d80a11146049445b8c6f18d622ea637c171068631c2092c8a30bbe3cac200801b1e7602841038c6f117605c40928c719132031c4594c6f8802006c0518c6b85462342092c8a3082200bc00d8023081200b40ba817106b6231444c88d909fa0492634c4010036028454388b706920d0c46c88b30e064be40a689ec8bbf09e42ef8f3b077e0e9445d8c6f1e76026c4938137028a31a22efcc6b04f2177c31e49f98d360be417e869913f1177e13c8f3b077e0e942ef8c7f18e2456c493814527063f0a638c279077e3cec1d28c71117531fe6358279077e3cec1d288bb18e20e9452984110802006c05385ed2585177e13c8c6b077e3cec1d288bb00ea1044200802908120f2c70f8c7f0bbe31c48ad85090a0e3ef42298539007a4c4263fc3cb04f20efc79d83a5117640940a2892718e3026c637c227137931ae13c8f3b077e0e945344c699f26297c8094c678d02160a632c0410152473a631c101222d06f60d681bd00611bfe07083170dfe1a9262fc08f09a651d227bc54709ed04f60a2813c98bb4b643014c5b88524c6262bc1e306fa1882626c69b189931569568c5391ce45aa626c69714ad2f7e17a85a312cd2cb62c4824f0b052a6602b81e50b4529fe4f692e0910f17b43ae870290fb1aec33c87490df50b86288888b21424bac1709246905713fc88647538eca0c6414646e78cf6160a372c9fb0e7a27da371d34d0056041a2aec32307162cb418080ed0a6d0de606f837920c1117622189571056117222dc6650e761a92216c0eb189a2d02184c7611681073e08f8a7e81d719fc693867d1a9e19e46b786a70d5203ac1848d3d039e0d3c697838907790c2633f8d2701d62f7c184867d1a9e0af433d8d5f0cf235bc0b8835b196a1f643ef8785214220b421684951aae139c39f86e281d719f46a7845b190219e46b784af1aae139c24e8d510cc6315c075445b8d4e116c93f8d3c88b719f46a7845b0cf235bc33f8d270cf6357c182835b0ea5116e24e8d51088619e46b784af1aae139c33187df0f0a))) (q (q (ReplayFast.packedGroup 6 0x1cf4250893e9acb2c1c587872f1615358639a8b06998f31846634d5f882610246abc38b285535460a4814b077a4b841c493329a9f100400d80a10542029a6a6c38b04d935164bf85af139534f629487269993006c01680d109460362663cecf045e3ee2151ccc9077e1004663801b0546028c03b8c2f1155156e1e783cb0ab5338e5fc88cc99932344663d26f250201dc1df83cb13a230bc05483f1151930be7f58237185d2f1e5e38aea98770f3c1e582e90642168c6654c0980ee18f2508c01b005a035a4dfc3cf079618546c7498f9e620cc47c6484d82223e0240dd423032a065c50b479b8ea62c6c39c8ade8ea71cfc3998ae28d431cfc3a08b128417082c589874115bd0ca658b8733162509ce1cd827285a73d1c1318f1c85170ea41d88fc684771cec52e420b8e7a1cfc56d40eb934a0e2c1c78983136a183c3038f4680ef0a2c1e783cb00ee082c07582d30bda17941498329047616bc2b0ca8912062642149c3cf005e006c1e58afb15de27542cf89030c2a26b40e389f7032e09ec7d1423b84160b4c2f285ed0b4a01dc145841308020f3c017801b005210241e583290b5e0a4c34c86bb214643ac0e5823b0ab7184c2cf423b8802006c4d289cd041a08ec03e80a2852717942f681250ab61cdc22e8561134a0a4c307863a85270c84017801b0ea6072c1494561879e0f2c20c85a28ab70f3c1e58b03120626d222ec3cf079626fc53243298bca04941e783cb15ce167c2d1861305d20bd457b83bb0e6e2982169c0eb041601dc1458125079e0f2c16983290b3e168c309845d0ab616bc579872f15ed156e17a82e9024a2c4c58b8733078229b222ec3cb079e0a2c03b820b01d60b4c194859f0c2a17a42d18613024a106468b8c0904f63c7220cc2f514210ca609283cb15f62bfc35186a10e762a2456984ad07e2127c249890100be2a9c22e8aba85a703ac1058077051604941698afb19722bfc4d2872f0642265c58142d3879e0f2c2cf83cf0796240c30989ad13621cbc4da40eb84160a2c09283cf07960b4c2cf89030b46486c30988ed05d20bd44a888f301d60f04183ca7114ea1cc452984ab14b903ae1d1801b005e0724092830701d62bcc4fd827f1f46066451340eb824a1cfc3998ae3095603aa183c9b10e6626d2169c3a3041601dc017801b14360b4c2f685e512e219e40e389cd134a0c240ca8d3d14c90b4e1d18077024a006c0168aff05a62c0c398830685a701dc57f820b082610041948a6505a6180461d88cc86530e8c092801b005a1cfc183c98f15a5082e03b828b079e0f2c57c89030b460ba417a8cc7178e0c1c1e08a6880ef01dc19485610ab601dc40d83290ac219342c7828b15d62c1c53483210416366c3cd420b824a104c20084090bfe2c2c0da872f2602082c58782f503b2106240dc413081248fc671479b8be627443408ab51bb21b044f982151485193640d8b068ac3331c1928a68865301dc09285610d2e0e8c3268cc706521aa4664857d15d617cc5858a8d0e7e12ac56b457d8b5626a22b0c077060e156e2d48b06860f0c1c58343298652331a183c39f024a0f3434f873718fe2bac58785f30d321aec97a8d9b255901de092802f003616943cd83070ac2156c03b81cb12e21a144268cbd0afa16a439b8af719871a6435d8ab48afb1e6c183855b00ee25c42be4cbd94da16a4530484d8f36156c183807712e232f42c7828b051a330c684455b860e1e6c2c7828b024a17b42ad85a915e61cf431d828d14c1156e183879b0ab615f65968d3311a9156e6a285ed0f3604942ad8af30e7e2b3c2558a848ab70c1c35686631a8a15840d885ed0326173c092802f0036008c016855b0afa21343c28d4d1a6612ac46c873f1189353654a8a09059f0c141674d458b1e0c1c2b0828b0c760a340d881930f3629b4530855b0516173c20984090d5a198c33e857d109a1e146a290dd1bb218aa6a2ca0514a6295412284b111d532f64ea85a9139515861458307041a1e6c65e8b2d00fa1582146c413081224d4190828d0c5532f614583070652082c17a82930d5a19f432390f70b1e0494200863b0c1e0ce47fc8cbd1a8a23bc2578c811501351600d802d01f6509265ec6ad0cfa083400d802d00fe5092183c79b079632f42f68d450b5616b45798aef150a0e8c2528a1715460c1c33883f1093212c402f8ab708ba23f26a2c02f003626842d48991135a12941d181c9003600b42589424997b1e6c145802f003601dc0e38cab197a26842d489ad074625444c383250336263469ec3571f5932f62d585ad15de0e8c4a88a17064a065453082811f4532ae4e585ab12fd1e6e2f4879b1a1a2fe42f4879b1a1a179414583cf003600b41e5863b197a162498086630d121a1c6558d2f1a6f0fc469ac07b01ad32ae2c78125079626c44d68cbb132a1cbc39d86a3136a2674655838f0672148c1f8807b1332017c22e88e49a5f16b45484cbd8b0217a42c7879b1a1a32fc2f28125079e0f3465e860f216634bc65d8d170b5a08545234d2fa6120a2c18c8996997b1e6c2f493091a1a179414581250c3232f418c93d0997b32ec2d68b13197a2c5a3cdc5e5024a4b643cd8d371a6634d23cdc79b0b0234bc96c85e50bd2163c1e783cd1a7a183c85988ab1162085445b4d3d824a186446e88d90e5e235269bc1251a6234ce1e5807d07e1) (ReplayFast.packedGroup 6 0xfc213bc077024a096415181d7079e160c3408c7f088a065c39e8277155623620ebc57104b2065c22281d712260a8c09283cf005e006c1e581c9120618e439e8c930e820f3c1e5890309fa1e144de46398ae2065c017801b0396072412c844503ae244c092863909fa2b6c4d5882e8c73065c00d8571005e072412c81cb054601dc092890718fd15c612c844503ae244c1518077024a196463f8571197618e439e83290ab632e433a85ab15dd19d61e790f88c73049412c82a300ee244c0eb84450cb215c463f81971ace25da2b8c077024a096448981d7088a19647a28197037206c413b873d15de17444ea4259832e01dc017801b04b2505c27dc3cf0dcd09661d181250ae211140f48cc525b2065c0c981d709c2244c12c8d690e7e13ea2b8c197088a04941d189ab04b113ee50f8ad715d619d416784fb092a1f7c5548abf105a110c22c4259805e006c66681ca832f15c496f8571088a075c48982a300ee0494200801b04b21cf439b865918fe35b458d8f4513b218e4372827d198e35bc051814d040e0aac52589b1032e48aa32cc659024909662b8844503ae244c03b812504b2196627e868521da1d4a12cc12500ee0a8c63f8f4516261b644898fad11aa096411889d48ae311141518077024a1a842b8865918fe3d145138b131446174436c89d51f5a06644d58cba944f15c4350856b0cb2244c0eb8125088a082c27d868d054631fc1e783cd0e7a1cdc5138b1b2166292c1a18fad0332066c4d889ab13b119662b8844503ae244c09284fd0cb2268e56b882f8e822c1a32cc125088a15c448981d709fa1a8441787411446268c0cc819b0cb227544d5c29f0515268e1d48fac905f2b6c417887d8b5e2672417c3cf0796240c3c2c5a915a51d4e3a98ae30e6e2b6a3a9c7410e722c5a32cc99d0e8226b22b8c44503ae244c03b81250ae213f433c865910fa1ab44ce873913691b46587873915ad19662b886791226075c27e86a1088a01dc09286d10cb21bea368c6790d2e2ad443e86c118de06647d68343146e1ce452745718ae22a540eb84110802129425585008ae31a8422281d71226049420884010ae21b443c287530a0216ac2ad84a515111e1603b8f450d42174448984ab1382096445f46d18cda1cfc2708a1f15ae12540cc84fb157e0b3c554844313461f7a2b8c6a10cda1114092873f03ae13844898571143e2b5c24a84fb157e2aa42218459105e1e1465a84af120915c6350866d088a049439f81d709c2244c03b8f450ba21b444d58987133a0af427d8495132a266434a844308b220a441788650f0a15c416749ab80ee104420086ad0cfa1404255863d053e2702350c44503ae244c03b8125003600b43508b051ad62bcc39f8acf09f626aa582c3c315e61cf457746a1879e13f435093ed137b2b3c3a08aee8d4335ac567873910fa2bda222c077088a0f0c15183cf0796298462e86a114e226f44c6890321ee32f453249bd854629841518bf3088a0a8c3508a711226075c27e8a5d137a28140cc8fad00ee19e437d86c1145e26dc00d825d2456026c8d549bd854601dc092868525be1bec53686bb0dab1cd453a46a180ee3d1415185d1137a1a845368c67088a244c1518077208622ea350c2a300ee31747a285d1137a049436c84450d4230244c646a19f5a4b7c0cc8a04888b0a8c2228a6100ee1b545388f450ba226f45828a6d0d4206c4633c5af13191a8653083cf005e006c1e581c912061a82582c6d503ae10442008b0503ae244c00d802d09f60e8c4d549a3905a116236ac44503ae244c15184fd14ba29a41518a61005e006c36a8a6d12e2505a36ac2a3024a1cd453a855b0d4316a4532444583ae01dc1e78c670546064c03b812514e23d1436a86d909c2104420083cf0b06425c344867b14aa14045028a6d0a721cbc95987df105a153c22c8f351e62111422189a283af0a8c03b86a103ae1c0c53841d7824a01dc0eb4c5d854629a2350c077024a075c03b870318ba1a826b3cd670515324e57985a9197109de0928b130e6e2c6c03b82a318fe3d144ec897704ee1b9413e8c93046a3f1a649c3cb0406324a4bbc077079e00bc00d81c721f2070a350c12516261cdc58d82a30d422b7c2ab852912ee05c464684ad1219065e1e78195032e289c579858b8d12162a6b7c2311f4518e603b84010036186466380a3053218e212cc09b04b135b663f83b107523c6c6b3c2a511b131766b38c5d1ad24b7c6b48d6f0d5a19f46b684b1152935be51380771ad62bcc4d881991f6e35bc09284af0a962b7a6b7cd6d094a2a526b6c01b005a50926b5c3cf1ad535a603b83cf0dce00bc00d83a303922c2c604c29f18113176017801b1ad231741d181ca9ad301dc1e792df1ad235ae33d858a9ad3359c57989d9144e0d5c0cd8fac9acf01dc3814943879e160a489c2a300ee04944938d67122624fc6b4873f0e72250c4a386790d761be26b4c913127e35a41d1891e9ad324bc00d802d0596034448984af127d244e1518927024a1cf43a08737128624bc4a3904d122605c446f84ad1255359e1518927024a10440168d671ad224fc3a08737125e251c34c904d0d7616940958ab520921a14491891f06863cb26b4c2a3124e359c03b81251ad224bc39c887d128d35a615189271ace006c01684f9095e034a6b3c1250822100428389430a12)) (q (ReplayFast.packedGroup 6 0x32ea12cc4b114a508ee11d891b06aa26e211dc36906a6248a0b5c111024a1c140b58d6504761cbc53681250e5e0efc15688d4848b104c20882f907120f8211dc24504762bfc0b58cb0848b0444538812502d61c144878d64847705ac0888a71024a1c146b283cf0796168c46c82f505d20a5a105c5af15e505ae092816b09f22c2c3988ad682d7006c016816b096212941d180d682d72a542b085a502d61c14092873104162b3c12284af09422842105c6b1024a1cc434880770cda08ec25884ab094a23e424c83a3153e2acc1058a1284770494398823b1502128453c423b8d620494398869104762a02122c6970826104433f8ab50d9a0e2483c423b80ee19b425783a3092a23bc5048a7d0417110c0cbc2bd0af215b4924824482d71c14088830702490446092839f02221c14399816b04160962088c197024a0e7c6468111032e2c4c092839f18fe2c6c2ad8cb90b5a32ec69988d8832f04440cb8adf041712ac54a419782222a54258817d12190446092873f032e08ec10583770f3604446f486470d5a15c21bbc20b032e08ec250837709f212ac4df8a9b092a37a432386af0d8e12bc356899114f22a144778a7d14622a2418681d30cde038434a8443057e0dd493c4377824a0f3c1e683cb25b219ec47684af0ac231ac55489a9120a2be424a90b30cde0c3434981d3157e290c07082bf06ea0d2483087d910f20e8c50f420b832e08ec2228377041613a42558a9a89d3104c20483cb180a12ac27488ed0ac21892274ca8d13222a143098814841712ac54d820b0c8e1ab21bbc1250e7e0f3c1e5879b13ce13a41bb8ab30d2a14241d186ad1206284c33e8ad3057a0c1454f81d5150212c447c80e12535142609281110ae21e6a222c1970476049439f84450f3604444f389610a1215c62b88acf0ac30de42b04571933a156c2d58ad28a130ddc092873f079e0f2c1d186ad1206284c33e8ad3057a0c1454f869303aa2a0425885d111f111160cb823b079e0f2c28484ab088a088c2b084a10ae20e8c48184af0c72278c4ac8a89141223bc34981d5060a066c06f8b428c732a8c4f5896515ce285c47e83770d26075415e83050ba332d406f905a8ae3065c2848445044608ec2b084ab095e15c454d89910ab620522b8c96502e223f22b0d2d91a19142611d896f095e05c448244f989562a32222c197047612ac4958197047612ac4e081d7117d0de62f484fa86530c3c1e783cb06f231040e888cd1206229a151c3cf0796158211dc1250e7a24fc11d8a47040e096211dc1250e7a0494151823b024a0e7c63f88d5053218ea11dc39f047631fa151c259073e31fc30c823b9a2e23540eb821513a9075e1529462832f04cc00d802d03ae065c1d18eb2832f065c0eb420b8736267a0ebc133024a0e7c00d802d01b2034c1d1820b095a32320cbc1250e7a082c2518177121105ae3cd8a7514e21cc452e41138da229a203bc077074601dc0cb8133003600b475980d882232c2c39f8ad680ef065c1518077024a05ac089811118fe2c4c7a281d70cea2bbc2e889d5155623520ebc445041504460b581970476044c5238329005a04cc208812f024a075c8268973022237c466186850889044e089816b024a1cf4194819702660a8c03b8c7f0416156c65c85a915e619d4664416b865200b40cb8133082208ec09782a300ee04941e78a6d09f231fc5388f450ab61b5c39d8cb914ba05ac4aa839b0a520ce43238583197913e61518a6d0227065c099801b005a044c36a4329854604941948a6d14ea1cbc53884f90cb20a8c19484f914da049453a872f14e209dc0cb8133003600b496044f9824a0a8c1948a6d14ea1cbc0898a70865304941518277005a065c0998411047604bc12c83290e6e293c27c863912f6153c0b044f982261962194c12504b20a8c1948276888b04cc6644329832e04cc03b801b005a1c0c22292c08477065c09982a300ee049400d802d047609dc27c832904b113e609282a3047609dc0cb813300ee006c0168a6d14ea1cbc53883298d8215c460380d884ef1d4c42f423b854604941e783cd216609dc194820b14da08ec5384329832e04cc03b801b005a15c434180d884ef065c0998277209105ae5178133082210040888f8f0a1205ac25188ea84ef1044016812f1a7a04aa12cc3290e7a1cdc58d411380ee15c40cb82a3024a1c0c1618685198600b40998411025e1b3c00d827714ea28bc39a8f4514ba13e4069831d0266100400d83cb21620964053824d131e044c7c58f7b084e0db45804113878a0f2c08981371fce3f1c21385b921fe2c0212cc259028204dc74d425984b23e0213bc2c30d0a330c0168133082204bc200801b0e6e1d4c52784f9068e034c18e82768dab036423486588d431a6435d85a5156919660cb8133003600b406c8683054601dc09286f919921aec3a986d514b918e61a3884c888b04940cb82a314da075c27c80770ae204cc00d802d088a034a2b8c6850d821bea222c31d0d0a04cc2088401005a04bc523834704ef42c47c0828b0f96096609a8ebe83af04cc00d802d0ea61a6435d85a5156a1a0c34280d8832f15c412c8197032611141518077024a0f3c0eb85830c8e1a0463f827714462c4c1948305059e156c6f487dd19721b943e08639197606d44ea8215040e291a31cc1d5079609fc0fc8d2f00be) (q (ReplayFast.packedGroup 6 0x21e614688bb11aa1d04082929110f61fec0ba886b114622dc19e817b113d183e3078cc700c21afc57b8ae713d6181c7768c2d1d6119a61988f7c8553032494886a50cd2283212dc02f0036008c01688c511aa237445b82a91166096c948481b86f60dd4527475386f621c444582a90e1d0c2e4d18a688337066c18586a19296231a185c12506160414468875d11a90c2e0cd86a106160492350c69f0d410c2e4b2828d0ea6032406388c711761cb4082831102ea230445991dd114619a4439833d21a222dc1a188788337041433c819b11aa231c092828d0e8222ea0cdc19b020a1a14459419b820a19e446a81050de21cb43408663051a4a4440d830b10e6064c868825f10f2066c4e5835714c1066e0cd88aa92ef0a3445d46a1851a0414350827692cb0a34017801b004600b445d889f02f623124a5c28d1176041439c86a111b9251e017802d0036008c462810508220f3c1e684091986198446e8a3505523cd24a2ca590a2229d2372c6e51369244e00d802d2185058e1728162920b0bb417c83b891b3104401686c10dda04bc24148a7a5f60342436cd6115ad20be33c8cc28f0b1a0c66144e9879e0f346658bc70d360f0434090c687830f3c1e588eb0b3d0a361468105078213a43c288d08feb19e446a4785820a1aec34c81e9079e0f342d286130cc2233433c8bf8878323744688105079e25141e08785118e1fd446a828d0b5e232a3fac4ab117d1e1609281050e6a0c2446a43c1820a1d9446842a992262412146c8a7051a234408282a90eca18ea146c8a7020a0f3c1e583c112061d9414643c1914e23ac6af8785064204143a783c08f0b104c1e7840907960aa4147882e8df72c3c3038af88dcf08cc78d46e592ca14544a5425985fa0bc45fb416385de0ee2082c6fb114e234437d93310036008c0408085095a12c412c81050eea156c67141058df6006c01193310102021424d8105021a12c425688d904b21cb446886e50eb200643c289770dce1044204852d062a1a94438887310d21fd40b18a0f05c228aa3facab315c62af450c896082c721b43fa816314660e245684163a1420954170897b149e251c08f816292ef1bec00d80232662020404284a7118125ce57785ad15cd25be4ce85ab159d25962868511102a26624aac9fb137e2bfa495c9ad0b522682489c50d0a222054461458b837e162a487c413080217e48d885fe920f00ec8c7466b8cd6206a373c6e711a9241628a88a291d7104c00d80290046102401683cb03c611b431046e78df61b9a2c5c3cf0b1523a634b86990ee522d65838abf0dfe2412437cb0715f216a4575485f879e2d5a426c2631e411bee37d88d0905f240c31246fb8df62362416c2eb251d206e1858a03252120561e683cb01ea12223efc3cf0cc61994336858315dd1f7618b86a48fb30c5c1878a6c8f0b19c43328a228df722fc3c286fb0ea622fc3c2889907960fc402f81d50e5a1da424988d511861f0633286fe8df722fc0ea876f0ed60c8437d86e5005e006c011802d0f0a23544628899062e116c438888b00de2864451479b8c0e480237dc1d50df6075446e87570ea622fc3c2c3cb0f091d4e017801b004600b43a9478580fe0fc23a9c8bb118a05f444c46fb8eb2237237cc111079a0f2c07a84890aa64d92088c11103aa29c20b5c1d502d62c6a372c6e511b20754468829f8802006c319829f266222ac0518203198e0f0c46580611ba91b9637288d50dcf4cc400d80230da91b9646c81d511a21b5e34f83cf079618c42cf8ce28dab2fd404245138a262b2a368c37506920eca348c3cf1a1519f601e8eee848b0e3c12246598176318a170c73105c118e61138d5c885f0f2421745d1855a23a2109c699042515c621089e88ac30d7c63a452380760f52037c73100dd14262a7944289f301149a24275852209d2184c67906110fae21a83ea89d30e3c9ea41d58d9e0752250d40b25a1125633793f4888b100c60f442d807a41c2202c40523450f8609d9034872b10aca274383846622d21bbc14526710c1e119919885c70f3c1e5890284b323640eac1d5024a09641718c7107060ab4017801b004600b446a873b11890b8e17184ad060d0da624f8a10860f0b8c18381d50036008c1e58377126a0da21bbc30703aa05ac1bb8383877e07521bbc2ad11b90da651483be860f05ac58781d5071e0ef412c8c3b03a90b8e546825903aa049417189351a610b8e12c82e31322156c65242e384b234c40924297903626844c3819b12fd096612c81d5064a05ac5608b0e84b307540b5801b005a09641658297085a0b4625890d8852f0c944cb8935055a22fc156801b00460f2c67c425983aa0c9412c816b074628aa12ccac103ab04440ea8259052e006c01690d914a507560888a6d024a05ac53a8297140a19c4185873b14ba07543938a2f069e3234249855714b2138424f8a5510f227c441687de83ab04440928a6d0e76297414b8a05061619c415e816b14ea1434291852914b2255407181d5145e0d3c64682d110de0b8a168c11114da0c2c16842e3893e29520eac0e3022229b4347812518fe05ac53a83cf079a1b1c85983951bd2184c68b8cb90706075417188370b5221bc530868714a90a5e1d18111024a31fc0b58a75052e1a242ad8cbd19710a5e34c82c3156a31fc536855b197232f498081b90b5a) (ReplayFast.packedGroup 6 0x12ac0e9849f095a0c14050801b005a04940698c4924de320a24bcd330141074e01681d308bb0064256801b093e034a15fd2f9029227b20e9c36903a61d8c3af801907960fc41618019014201f427441d386d213f40508019095a0c14208802f003600a40118409005a0f2c09290eb0aae1c0c36084ab092614dc97e8c830bca0fc4699805f038e117497c82e9060611b46b982bd1036125c4848a4715862bec4ab82bf01c2074a24bc7370b5e2bda22ec9b5135a1cdc4c6445b850209ec4f043b394da0a044d64369803212b41b4438187960fc21b0c0a907e10d6600c80a1003600b403d80d086831a5c33c8ab4853f26dc517829f14010cf61e793ec86534a0c050430b8616247c1a38a0086170d641a18922860b1a6435d81050032028400d802d07960fc403d85a50f0a035a177c46d1995074e0e9834085bf104420487150a590b3e5fb825c855f19c416792410dc10aa65588f308547028415282ab0c66033213ac9dd13b227144a68abd138509561778244819b19d4017801b019907b6340828c839f21b458741c18cce1bfa0bac30b0ef204920b9c17315c6144c4bd417382e62584288895c82e7145428c8ab2820b0f3c1e681ec819b070c1e140c981360a5a00cc105150200645298a8d019203345488741024a05cc3a58a9514a62a441888741005e006c011802d02f605d40e089590736116c43d87fb0da228c436381ce82e7294c54080cd15221d040928311005e006c011802d0eea05ec0ba817d0382256447780c7067a28241548a31221621aa066ca5302e2033454d41718b4a05ca064ca8d0b4a00640828171019205ce3a8882f022103260828019151a05c45298a8115221d04092874b02e60954017801b004600b4064425594a62a040ba89590df212ca0b9ca8102e6294a0b8ca5315022a6c39c8125019a2a443ba817102e705f4477417195022a6c017801b004600b40b88a79019303240bd81c082e30c4439c802f0036008c01691dd02f621c40e0888b02ea256419e8a3125720e044f1850d2415033639c8125005e006c011802d0eba2a54066836106b60d240e08a091462031c4778173150e2562066c739024a1d7454a80cd111a21a4358905114f205f425488ee819b49ec037850d0a22256440a8a7c8033041400c80cd02e20e3c3a790650b4a330c3418679097505c600c810515022a6c5468765024a1cd41848a9081db029c05840cd8032028414a82a113c6270498382151461006654a81d500321d645464019952a07540828019132203b40668a8881db03b454a81d502e22a6c5408a7d0a222a5435881d50e5a2a443b88315137e116c4f18871070a5072076ca9515361ac40ea872d150203b4544817115221dc418a89bf08b6278c438838511161c3c037850d102a25620b8c76b078103b654a81d5019b34bc3b58a8c80332a5454d86b103aa1cb40828a8103d20c8454685a50ed60a8c5488665019a0064438888b0f3601bc4f186e912b1006694887dd141223bc0768018819b2a4433281d50e5a29f42888171111e21d441a845b25221f7416f8a0911de491c0668a7882e31ac40ea872d01421e6c0b8929313c625643028274820b04145464171870e1464975410582e226441828a91062a0414396876f0ec61d5c5298a9515360dec33286a510f61fec8c68a85055e0952082c17113220c1454881d5152a04142d78a84860b264405085a5079e0f3434b876903aa2a5433c86610d8228c41828a5306520a6415289e3042a2702194c1d5152a1a5c2d283cf079a19e433086c1146218f42f689c105020d1478d4305a50202820b8c17115221da487b81d5152905c60f482a30d3e05c40ea8a95020a2cb20b8c1e905460284396876f0ec61d5c5298a9515360c4433286b106f61a94438888b24f61c343cd860513c609d44ac851914fa125c0b888ee855f041454a81d50ede294c13f89e3137e325a12ac3b306be0d6c4e08a090bd2162a082c0a10b4a1d8c340812519862a6c39b928114a5028645f80a1095612b4082830504aa1a04465425592ee234412a8125020a0f3c157873712822bba157c5a5020a330c1578af6860b0f3c00d802307960fc404089030a0a233215eca6d197a29842d7845c855f2344082828d879e250212ac0a1020a1d8c46841ed85861a1433040a1851a22ec017801b004600b446280a1020a252c3a087f48143028408282bd09fe23041e783cd024a1bcc376825511660c141578343116e0b1419e90b30cc2228c46e869d0d2e230c0f688d4855f041405086ed0de60aba15ec0a1020a1044200889f0a061a0c35081250dda09544598359055f16944a3429f86ae26e212ac10501421bb437983cf079a0b0c330825508d2096e34b93b884ab104420082ae83371aec33c912482cb144455f40a1820a006c200819b014602841468411005e0f340118409005a0f2c45d88c511a217b444389d711aa1cb43a5868f02ca22cc12d82bd25221b0419e912f10e2163445185331162428446082550652230c44c849b112905960cd88d1020a100400d80a10146275c3a588dd051a22ec44388d50e5a17b4017802d0046231434280c7019e1c0444c88c10d5e1d4c0b2419b820a066c14f86790d4204943ae88d0853f00bc016801b0046231414688bb04f2041446a8741024a21e445982c30d0a330c3bc829f0dad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9743b5801902d612340e684970eb202ac15fc17305da0734208824503aa09743ac8409003205ac1e5848d0a5a0f3c2d182fb19f902ae0e6841101da100428380ab051b09140ea825d003207342088759081205ac246852d1ec102ae0e6824503aa09743b58019092e00bc00d8023005a0a34275893f015616bc48b4299879609140ea825d0ed600641f8805f02d61234253872d039a152456d8ab30f8223e212ec01904ba05bc0b581cd00320284076824503aa09743b8838f07960a641508c4f07720ba41be8cca8533104c20083cf0bfe425a12ec4a502d509160b580ed048a2c4c2528018848b03b40b5801904ba125c4d8820b01420ab41e7802f0796425c2f486870b120fc412a934d077107360b5849f003105ae0b580a1039a0a643ac8244853305ac15f81cd01420a6415382a105df03340b742bf871e0c943aa83bc853305ac1c7801b0052008c01683cb21ba0ee4174832105dd0a5e0c9866a84ef0764312425d81da2c2a122c2ad0c79073607681cd03cf02842098401055a0a842ff41cd8032125c0b590dd01da07343ac855b03aa32da0e6c16b21ba0e3c1e783cb1996168c17483b882d703b4050816b039a1db43b780191a660f0466541d3803600b458880d6839b006405083cb039a073e03d83f0839b03b40e680a102d61dc4156841100360f34204802d0796035c18c83b905ee0e342998dc6839b03b40bac16b0ed60c94050802f003600b49c880d70cfe243c96f8943048a0ee415382a121cd05be1e783cb10de240c5e3416582fa2402092c411081214b479a8ad702ca2c3a089c07d054e0842076c0a1003600b41e58019060a074c08980ed024a09dc25283f1074634d2076c11303a60c1400c816f02ea502c1c080ed17ee1294a3540ed83a60c14089816f02ea0064050838100fa19e407686cf003607344a1939506821bb424c80610822102429688eb014201f400d802f038e026c09983c5271a3ba4772883b1dd907360e98305022605bc0ba817b003202841c0807d01da0cf496f81cd052e073a0e6c1cd0141073e0508f09053e073604d825c82f70b14360834082df00641e583f10032074c076813302de07b43ae8497060a02840eb81cd0032125c0f6801b005e028407681d308221024182817b0a66075c0e3852d091a01ec01682bf01ad073600d802f038e02841e783cb01620a64318859f03cd05ee00c81d301da04cc0b7875d00360f340148023005a0f2c0e6817b0912205417582fb08da073a176c28d0dca0b3e4b985af0b562bea146cacf10fa2b6a0e7c01903da125c08980ed03a60c14050802f0036073c14680b10136071c97c82bd197e0d5c5158a130a2a253a146c0a1005e006c15282990152071c0f3c60f197d073e0508f37039e02a492e41cf9e6e3cc421480a1087a207c4009073005e006c058809b038e3c220bdc019014201ec08980ed03a60c1425b817302f605840a4925d1e6d073600c81d301da04cc0b7875d1e6a0064050807b03da044c07681d3079a0f2c0bd84b709120bac00c849701da00bc00d81cd038e4be414b8f12839b04cc05082230136073476e8883206107361e58e8f218a3d3a0bdc0a1019e1634360829f054a4a0a0b7c4970b4a0284208802f003610241e586f517ee17b42f283f105da28d40e3807b25f2096c14b84531bf237ec4b18df6822702840b781130eca4a020b7c0a1003201f415380b2822703b405081d3060a0064017801b0b4a044c1df89050ec22fdc05880b30136126c1dc831903860cf45e3411383a60c1408981250612073a089c0a10b4a00641e58361076e0ed4204830501420a540e98411005e008c08985330a5a4bfc1e081e682271d8420980a1052a4c1c20483050c4e03b400c8411079e00b41e580ad022604c467e82fb06b1044e3b081510dda1bcc1678ab481db074c18280a1082200b408980ed02de05ec0ba85a5051a353c14a82a1235e4c1c25488d90906073437990e51b562ad2254c91b123a0854491449b814201f40ba83cf0796126a146c1d3060a03b40bd817500320284059807d079e0f2c146849b85ea357c1acc5a719950a360e9830501da05ec0ba8913077105ee0b7876101da074c1468ad702f629a2146c0ed127505be07681d3060a006400d802d024a073c25284b101a503b60898305014210241e585a501da19e43ae834111e618d431e82e905322622076c1d3060a0284200801b02de049413b926f055a03b20b7c11303a60c1400c80a10822006c204802d0e5a1d940b7838100be01ec1ac8685020a0a3436086ed025e034c246852d0382058459e81730ae60af479a83471475117649788f902ee29720b7c64503a6193c089870108d22d4a089c01908020f3c00d83cb0226169424b85ed0bca029c22e849b0dea18b45fb859f17ca05ba24dc45d0032044c24b85ed003600bc2f281c70802029c0e98305014200b409282770ba2229a22ec0190036028401683cb07e2129403d80d28227074c182845d09360494184811289371a5c2d28bf688bb074c1828175039e049437a85a517ee24146a78be512750da62098401079e00a420490a3156a1bb4092863d039d0b3e050807d0d36332a0e0c8df127e24b40e0893283a700b422e849b06d2074c16180a1013612a417682d5059d12a600c83690956074c24d8763063646c45e3449b8032) (ReplayFast.packedGroup 6 0x1bc00c83cb01d6125c0558077079e167c3188177032a03346a28292832b02ac1158f4482ef02ac78e406f8156044c05080eb032a27341528f1d01d62bec0e68aff0cca044c0ca8019092e269418a868f015601dc396841108020f2c0bb839f0ede1d645698b0300de24dc28384eb1ffa401c7058427087a209440e87d710160a141ee86a503a20e1402791b680df02ac03b875916061dbc5698aff0cca02840ca89cd054a006424b89a5062a1cb41e7802f0036026c2e8825f0d4a21c4445806f12d20e3450c81d3212e30020bbc0eb039a02840898195139a0a9400c8497134a299413f89ef02ee186431b417781d6299400c80ab00ee1dd4256890102ee02844e682a528c624da0e6c11301d62bec00c8497134a07b461f41958032125c0558f45005e006c11180cd047505be20984090c4202ac0ea825a8227044c17784970031044e1e5801907e2044c00c80a100fa02ac03b872d178e0f0c5838297143d044e2c5816e81d703ac05581cd1e8903ae0ca80eb0b1e006408984970bd232fa089c19500320284089864d053a0afe03e90a8855b036425380d08537104c20086830d0e17e20e6c1950032173c1e79097005a19d400d81cd01410a664d8827f14e10a364da827f14e903ae07581948477071c105c0ab046a08c47d641958b1e00641678497125503ae11180ab00ee104c2088401079e03ac0f4820b051a0a642ff87bb05460a6c1d9827b0ede27dc56d935f055a1624343868923c208ec51181951f6d0ab62098401044617fc055807705462c44984429981d607a40f6864c851b16b4075425b846a3fb2122c0ab00ee37f46ff8bf681d7088c2c78019015601dc39680a1079e0f2c10581130b4a125c0f682a30c5a0fc44d889ad1a4e01ec33288e50fba0c5c43990d110d203ac2c48689130e0d9497340eb8b9e088c05580770e5a0f3498492ad0d5e1b841af898d01d62c42089c0ab00ee104c20083cf079a102432685ff25ea1a040dc8113247e23ac5fb874f21660a7c6fe4113815601dc12c80190142349c6848bf7058a0b94089829e8417088c066c019014234cc06641d7935a27dc13f8a6c82ff4a540bf41d58df627ca0bcc0ab00ee1c4c47541699b3602ae05080ab02d201f400c416987020062088c29127f503b6213931d0193203c1ee40ab819205a400c80ab09562f1a055c0ed015604440b488e901920f3c1e5877b0eee1a9c0b885a30b3e0bc43898ab482e32bac2be8af882d302ac0ea817102d205e40be892682d303b4055811102d21da40b881d501f611720b8c0ed08261044055816902e2169434b811100321a9c55a86cd0ed2102424c852d03aa29fc08f816083ab03b4055811102d21da40b880c90e5a00642588499094a243447c891111fa23d4478866f09ce0b8435888810ae61b7a0b4c0c901420f2c00c849707e201ec0ea80ab01920af400c849702d202ac07681110eea156c064817d12de2b4a0b4c01901420f2c1f8807b092e03240b481d5921223f42d788e482d300640768497019205a44d8820b162505a600c849f092e03240b48aa3155a16bc4ca416981561f6400c83cb07e2017c07681110eae124c064872d03aa29b45778b17158609144ab86b101421e74434816903ae2752122c177127d075600c8497092603240ea89990b5e2ada0eac01907960fc433780ed0156044402f872d0dfd03260648019079e162434486870142006c01681cd879634da0b5c42b1e71032607680ab022202841e683cb019200640b581d50b4a0a8c0e683f10aa601ec12d87750e2e1c54956863683ab05ac00c80ed0156044406480a1003600b43bd84ad1a663abc20984010bfe03320e6c16b003203b4055811101420f2c24b81cd048a026c066862d257a075400c80a1079603b40558111092e0734122809b019a18b495e83f100f605ac06483cb102e028404d80ed01560444151856b079a32fc14c84b708de12248d4828d1eba0f2c8e0843d0002207440583db1fe90a361e5881701560ab48e0800105190ab6790884d08b6260a14cc56b0a723cc498780011e720f2c146d20d1e5d09769558255a46e20720eaccbf015603b468a81d50b5a26341af89b0848b028407680ab02220a8c058423b955a139c58941cd803202841e583f100f6032400d802d01a505ae00c80c9003600b425880d301da1044055816b02e21a5c08886a70b4a2ad41e58019128618b495e837909561264204852d0962032439681cd09f205840b982751e6a07547b5859507963d3a0eac0ab01da2bfc1af8a64839b15ac099915d082203b40558111054610048be801b005a42dc076841308221b34204852d01560444396811f02e609d475e82271e6905ae00c84b101da02ac08886ab0d4e250c06484010826006c01685ff2362035a064c3cf212e1a1c229856b01da02ac08880a1005e006c1e683cb003234cc24f84a50eea1dec2d28699216618b42f48ab503861c5440b80cf01da02ac1e88803104210f4798823b18d2292a055c0ed01420f3c017801b02d609741568019092e02ac34390970b1209542f48b11038502ae12e80a1048a075400c84970eb207340b58453082200bc00d8409091a14b40558133019e26cc0e482bf051a3b740648fbe851b0afc0b5829908d20a3215fc25d048a07543b58019092e05ac2468759039a0afa055c24503aa)) (q (ReplayFast.packedGroup 6 0x120c85e41e589ea0f420efc5650c5507761018b8283af12fc5d941d5a73248420e9c5b9046a221440f895320f5073e1d38ce8839b042427c41c192521b6c2a38852832b1b2c19f417b8f8e1e220bcc44f255905de2df84c506620dc421741758d3650420b9c71718ad05c626691fe82df07cc03141698dba175c3f7836c82cb192c26f412596a20e9c5244113887a207c4a98b7681fb098c0f7822501f904460ee837c820b053c8fe808d09a603ae00c80bd008a461c09584db02ce303407480f30d160b6c06840cd8e661cdc5ea40c98032052c26980bd235e136c537841f008a46142838527181a4fe40b340ab883a458a050c08b072901de1988f7880df00640ef81e5006100be00c908324120ce2016c42701922212014d38b1789008e91d837d14ad006e1ad82ae8033006c01780ab00ee0064011806f092e12ac3ae8751094a00a41bc8691054600b40e14029805202845798673155d0286014866f0cda2a8a037c0290cc6008c34b8019015601dc6cd8ab500de2bac4a186eb094a2c2c3378aa880df00a401180190ce612945544029804602ac03b802900de1d843ae8a6880df008c00c80ab00ee01bc0508755094a05d2050c02914e202840118697003202ac03b841108020f3c1e683cb094a12ac35384990a02295452e877714b2110c27390b30d2a11647fe8e0d1c1628bc4148ab50d6e21940bc85930b3e2992050c023003202ac03b841108021024255876b0ea2297453884a50932140452a89450a5a139c806406f804612c400c4029803200a4186830f092e008c00c84b111c900a61cf8023003202ac03b80a100521d243ae806f078223ac06680eb1c250336014839f019a02ac03b80230ebe05ec3ae87490d2e00640508bf70932041418d829d024a4a0c1854105804602ac03b87490eba0f041cf806f02e10336055807700461d74209806f080217f43a4801901420f0447580cd203203ae0b881d500fa0442066c023015601dc3a4875d078201bc00c80a1005e006c06681c700fa04440b789d0819b008c05580770eba082c4e8406f804619e40bd8697015601dc4a186eb048a17cc082829e8053008c00c80ab00ee104420483cb005201bc2558751094a12c424c852d019a3d143168633102e03ac1bc802d8822008c00c8499094a12c420982c30d2e19fc55a86cd003600b40698411081214b405580770e5a2a1c0b982751e6a089c7e740eb8822102429684130586008c34b867f156a1b3418f80ab0802006c0168601044642c4069857102662a1c08940cd804602ac03b8019096212940508497003600b42e784fb019a18c4075928301a5044e0b9900918963b32075c023005e2c72066c02309f6006405580a10702125c1e7802f079618dc2cf82a50152438c6638cab139901be01482c300461a5c33f8ab50d5e0e7c00c80ab00ee0f3c1e684ab09321ddc16f81792166006401184a5095612640378695079e0f2c2cf84110802140405580cd2022400c708901508e211cc29f8ad3146e16642c993f6819b006401184a5095612640378695079e0f2c2cf84110802140425880ab15f216542c885971c063ffc7fe853f146e23e454f837501c24dda037c3cf0796167c20884010a0202ac5638a9d15662aec2738ffd0b2a4042014c0190046006c01682d0804700640758029004602ac03b81130ee6124c1e580cd0802104c03785f902d21a6c95e8713156a198c25683f100be1cb445a4113819a01bc0558077079e0f2c316859e81d703340148023015601dc3bd855b0ee9033601180eb003202841e58a65019a2b4c1f8807b02c903360758afb0046299418880ab00ee1cb40148aff0cca00642498abb0d4a21cc1bf8641093e2a9a014c02300de03ac122802914ca033416182c514360d0c51f40cd81d600a40668ad300de02ac03b86f1082210245fb8cc30d3a28d45818abb0a22383a066c0eb005202ac03b876315f100a603780ab00ee096442f402380de02ac03b83cb00461d9412c802905c60df45e34029815601dc011876501d62be2011c06f003202ac03b80a1082610040f380cd0eb217fc2fc8023057e332a011c0cd00de02ac03b8759071e1a640f383cf003600a4011802d0796167c236871305e22ad414d8ad103a5033600c80a10796073c03780eb015601dc39683cf0796044c0bb862d0ede167c0668afb15fe24045538ad30cca1f743c3845e82ef0c6448741139422033603780eb003202ac03b872d079e0f2c1f8805f093e12343b8862d0b3e2bec57f89010f822aea037c01901420f3c00d802d07960fc403d80cd00de162c84b80d680df03340898019014202ac1e5806f07e201dc1e7859f0c6201ec00d802d02ee0ca4068417782261694037869b015601dc1e781770ec6033400c80a107960fc403d805f003600b42cf86310ab61cb4208868506d24a0c8d780d3091a306c0e0417781d6044c00c849701560f2c0378077079e167c3188177032a073414c8954839b07340898019092e02ac1e5806f00ee0f3c2cf863102ee18142ad89bf0e5a1f7c0eb888f10ea1a9418882bc83af02ac03b872d03ae27fc4f0837b1ab1075e05580770e5a0a343589200839b044c00c849701560f2c0378077079e167c3188177137e075a0cac3cb022601bc00d802d004600a423682f505d202ac03b83cf0b3e18c41dc40cd8226) (ReplayFast.packedGroup 6 0xc3c8cf8427062d0c3e213830f062f0b047a2430f808a109c1e484211796094409981491dee38e42a491ed098a483c40f845b1e8d0b8e3eb92a883d708b46c2417382e6000c7a04173800605cc0f58f1c8583044c79641eb83d6109c7a28c1d1e5907ae442881f0fda109c1e4842122b6094c09981490a923cb477b83cb098a089c1988f47179a0fe43168f4882e7000c2138f0b1e3a3cb48f681f1104a038e3eb92cc8007000c0718f63110a207c4a985b920f603b611a8f3281c7000c0768045084e10848cf80e322b64244129813302923c8c7998efd087a0e9440f88250fda1f5c9cf82270662224c7b2828905820dac36781e908a60b2c3dd81c3077e4a1403d8ce681c74e0c788400381da109c1e480e303d602a4171824d239a31948f681dd103e15ac3d2880107aa0f440018173061b3cdc95b8f0085c7109c5c6854923da0c5c40f8f091e2a20f44a9833c83d7109c1e491ed103e2004232842701c647b441387b7103a202c40f87a5107a15241e48f271bb6377c0f5813302923c0479b84c523ae4d5c9b7832925a64ad427986b31ed2054c36d8f6f0aa60b8c7b6845f07b10b8e40e880b103e1e9438b853108de0c341ed41eb81da038c7938ddf1bb6109c8f688270f6e207c41e854900be07ac2018f371e4e051495a815323f23c04262936f09e63da436d8f6f14f6154c31b8c5883d7109c8f688270f6e20943eb8549008a029c79b8223028a0e9495a92a9050a061406f81eb03ea108c85f42c1884e10f440f8825103a487c40087d7101600041e8913d0511038e0768427079210848cf854923da207c41e8801061e456c12981330292038c78d8ef3098a0dfc5e684f30ad61b6c1ea8f2b000218b49068f2881c7109c076919f23da207c3d28801061e456c09981490582207441e880b104a1f5c2a483c908ba0b8c1e084c523ae0dfc9ab84f30d6615ac1ea80010006483401683db254e379407142e3884e47b440f87a522b604cc1608253104e1edc40e880b100220f42a48421011a0f242e282e30d9e1eec2b8830b0ad606140c083d507a2037c00084e3005a0f6c8f786930b261acc831445da2b60524099825323da20943eb881f10021e9441e85490842467c57686cf08ba0f041bf917f0ad6000c1ea43c1a2b60f041cc445d8a1a05843dd83bf0616155c63d8ce902aa089c77a42c1858236ea187d19f084e47b440f880124d60c3c2ca8f07084e476c8f6430f884e47b440f880124d6117421391ed103e20049358f17084e47b440f880124d620943eb8467084e47b441387b7061d119e2e28f091e260e9411381ed050a3c641308ae0861f1524784814526de04244b1830f1de111768cf8f0681db109c1e4845d01da4efc44285730f5236846cf881f103a00044a98801101600b41e883db0b2616e488085d30d6a19bc8bd40ed88ba03b46de8e7488bb03b421383c923da207c400845d08cb15cc1e8817392a605ca22ec42723da4c9c7214315a7c247220b9c5b9220e4402076c0ed1b7a38fa08bc43702e503b62108045084e0f242a491ed103e4c9c400926b022e2f2c1288133062a38cc26280ed08b718bc5e6411787ae109c8f6881f100249ac41387b70fda1e9441e93270a920fc422e845a81db109c8f6881d1016207c40087a5107a4c9c2a483c9098a0b049ab91d706fe13cc359856b07aa0004001920d01da0f6c8bf81171b46038e2c980e288bf16ec831445d829204cc8de8e4f1c9a39241d284c506524d5c9698457079b089c19883cc88b71524022915b2446225c7278e4d028a0e9461e8c43188e30c222cc045179602cc91144439cba474c72a437986f23c4a1e7c437079d10be26b825882ef04fc0bb43818702209220dc3bf06162e4a209c27b1a1d104634c80bd040e501a204c39b239510062da91d683c3008402981e10385038e071906287bb011c0468149017a461c08384db065e437c910818700610f3e26b85cd04b10f3686a836a8797152478e9245078b20943eb939f1e590f068ad814907674e7c77a439982923c0a1c2c03726490e063eb939e867b1b745f4833c86ff20f48ad813323ae13142da84f30d9e15c217fc2ff05f2057c51e41158f4a1f1c08a41a5886e133451a841f011a0a5c2e6814f08ca06921bdc5c522550de64448f3486eb15345de436d8a861eca185c30b1e560ea478d43698a9a150c81f43618dee119a1acc3c927850d061368622867b1b745394293829202f426d829286530e949d4431d8b86204a18dc01723a10c5e8d2803d23650c565f38e30862310dc14c8304861f114c27c430d800e4ada185c3a51bd90c1621b923f05df41bc12c42ed813633b2171c2e109e612f42628259086e2bb477f42e1828a2cea16fc4f916320c7497c423b82661b3c57641bd807215e411d83d4803300640de42db8032178a168c01922090b3e00c8a1c858b00641cc42bf80322b32073c01901cd0af600c8af0855f00648b342a38032149214fc01915910a6e00c91808533006435e42978032484a149c01923090a3600c91be84eb0064836425f8032455a12dc0190c2106ee00c81ba84b3006420d41b3803206ca018c01900610916614822308f908ee4048799045e496a115d211103e08763c887c70439082e90291ae83db22144128849103e200436d8547074e04943a385af0b5a0f54000802c83cf))) (q (q (ReplayFast.packedGroup 6 0x55e0058157218a3d020abc00b084e4bb48f6881f0f22025c1198f2c81c3050c0a08ff6809f03840278fd10016109c0ab8f36809f03840278f1d0016116c21381571fda055c0798f81045204d46254157847e177a079c5c5083a09d407940ff8466312a070c00b00762214862881f02821e4489c8f1a809f013c0058885103e1e440708fcd0dce4b5a070c00b110a207c3c8842701c208a462581411fd103863d6800a809f002c442881f0f22200422d92a1243a114c09980430212034c05e8f82805b314c330400b8006013c74780e11d26002c00180e11d263a1c016845b1d2203fc0ab824f28b2000c0708e93009e3a3c4bc882510c2427474a4157800603840278e8f12f2209443084271d064dfc74940ff8ad62fea027c0030a1a038401684e1084e3a1c7499211241a2074027880b07b200048e0921f0aee45e2070c0e100063a44442881f12a63a1c2dc907b046a3a12070c02d083a01d422d8003084e0384127911f19ba36e42b585810afe1bbc6d58e871d2a4ab486092890a9a207c40e930f1002202c00083d107b6114ca2d40e188b600b4001804901c203cc213843d104e1edc74785431d0639fc9b78e8481e7171420e808f09a6052c53780bd04b2136c0b380f301de006414d91af0819038614f8025003a009c05888cf0c5a3a542a6854f118901462e2862d0c4100b60018427005a3a348d293271d0d00b60018e21084e000c74691ed104e1edc40e880b104a1dfc430881f0a9236946d4802d0a1a0f2418e80e11d26165490683d920a616fc305860900a2013c26084c504ca11dc41c88370f621fa444881590e1e1a8c1d785b30626060a070c42700063a340708e9102263a12070c02d0792109c001845b1d1a47b440f831d0f4a20f42a480430b8a042407f8e830c5e03847468e7f26ae114c85b80b709c5038621391ed104e1edc41288490a921434001810f09b23a140ab888f112220d43d780e11d2a154c4fe8bbd1aa60a5443340e1828a109c8f688270f6e207440588251092207c41e854928be13dc1bb838701c205620abc6050a1a055c74a870b0aa61c5c6be4157a8be0ddc1c3871081ff000c22d8e8d1d0e042421391ed103e20041d585cf07920c7441387b7104a1f5c3d2883d0a9236946d48043005a055c73f813926ae13148eb845308aa13cc2e081f5216e4f6c07f41578006109c8f688270f6e152426c8e85256a089c0a981ed14f63a5207fc64310ca1e8444080ff0dc1038602783db01c205fa07fc3b11b4e060406f80fe805b000c74789790006207c0168e8d084e0d62016c0031d1a000c74883c9103e48bc2e0842700060c7440e88451016200441e83a102ae38846d48dab1b4a3a1c1d5810908b6080c127862f04f212fc302854300ea064c213823b000200b41ed859908de11cc23887f31032190c44787cd0f3e1f0c0fc82dd08ae099c39683af0aae34fc5de82951a3107e60fc80ff17b5115e13c860506060b74133870d0a3e054c912934f19360c4c5ee423b8a864c4498784530ad644cc11d85fa82af0f2440f922f084e0c7440e880b104a1f5c400882700063a0c2e087b70a86000c21381f51b5236940ab8e868743150c220881d00060f242548e9282af0e8401683db0b3211cc2388157075715dc22b83d08743150c0008051009e4c4422b845502af190c3d087e901fe055c1d0818283eb07d41d5821686f71074316837a89c74adc74244c38a7613ba256c4c527b112a68ca8e8c894f005c933442f8b9210ba24dc5bf0c1911b62ab84b688bb01bc2364217842e0a2222dc45d08b6000c74044978c5a2d5218ec4c30639117622d8003110a207c400926b1d0d002e442881d1016209443084270b2a16dc90683d90c12145c005445b88b6479c6de8f0a88b7117497691e708b63c4222ed1e71e15116e22e91e7092e129c24d841d08b6088c890856b25e24bda253c003084e4f94630845a893701847dc449788b61b9c114845ba3ce109c625847d026a116a233c555240511768f3845d1f76479c22e8fb50282431222fc0611e891176908920f241a207c0008791012647cc09a944d1e223bc48b78e3288b73ddc8b78e508847005c8d743f9840e10dc8e543cb81ba3caa1e0c5c515c10dfe12191d886d702a443b4317897e14ec42992aa83473c547a28b8d03450c3e7838d031e510a762bc932483a715d440f895317fd05ce1f88b4c8007000c52f800323fa088c0a7908d083e0f5c0e9805f02e636f418787cb053a36643c685b9139216ac18b430f8006074c68e908c82e7074c0b98dbd1e89074e1878003211a0dfc0548f1d000642341bf80a9061e0dac0e98f1a86ff0dac71c8173000647f40a7908d083e0f5c05987cb054a15cc1f883c31ab50dae1878173000642341b580a91e4d0dae0b98e42867b3d240b88f42861f109c187843d103e254c0018427079216e488084bd08d2274a187c30f02e63d12194c7b903390c3e001814f083e023418784d3020a02f453782bf235e149c283430f82e64db40018f371e020db442b8f6882e705cc1878003029e01145e58f1c862f0fc47bb8fad026e2fc2187c003029e456c0b980c910ae3cb477b836d1e8505ce001814f22b601145e5817327063c1a0b9c003084e10f49c1881f0f4a1f1c0a7915b019202347788f09276a3c4c31c829f1e2d000e00181731e82) (ReplayFast.packedGroup 6 0x147e214854312f246e440f88271e123c4441e87b7074a051482b8afd0309032e78380cb1e49146693e93608a2b13bc8cd851387de4afa288c095053a02348cf851118be0a7c77b8f2d1e863c2c78e82390a8605540f892a927924d82288d19f1e163d0478e81f10a223bdc7968549259a1f543da936f235a3d0a288d19f1e3a10841578f2d1e864b3452292aa853b025414e85130a22317c27ac5151de213d477a4515826a49dc8ae84a90f2215e440f92891e3114462898095235a1442289c095235a3a1c04a829d18be3c2c77b8f4300725002250c555094113ee0588504853b02548d684fb0a2600ec28a8f11053a3d8228ac03b244e1e4c3c88803103e4444a18451389f6144674080cb1d1d141602b898a8a0700f427444fb812a46b47438f0b1e823d0c0a180390a9210a498544f582823402277c041062504b626c8b39040e04b2275c039240d13a6971911089cf124456c44e3981a4b82270c30b164d130e32f92a8812b000c7868003012a130478f8f2f03e2062496687d10f7241a479e4095a33e000c7868e89045e00e404a87931006444479e44c189823e941138fae898308b41128f1a87430e8426f844b171512ce1be862283c3080c02181e1195912a61bd8db90ad6088c483447d903e20f426144778b8a10dc222825888e715e448344718db6214c869446f8bee092e14c90ea81e717ec90291de800703cc125825123fa000a125c0011d16000479880f30496000c20e911f0ad64bcc79f424b8002092c74543db8a8a4cda125c001284e092a079c3db01e6000c0f6c25323f903ce07981ec88bf04fc74f445b8dd61c4c3b843db800603cc00083db083a3a2c157810487b700041ed8f20883704dc5f743f9816642321edc41d01e600042e283db011a0a5c7878f591e62089c77d8f3f03124ed43d3906887b7000475691d31d950f5e05980a481e703cc0008f3e87a3055477d40f387a20244058800301e60004798823f02820e9492d87970fae45742b5837b077e106c7af933d0a8a16bc5ca84ab17390f4607980011e620e9404880b100063d6420e85c5052e133445c90c9077d03ce0008fcb0002000c0de8fa70b8a10743ad82971fbe03cc7be8f3124ee0f264e393b4860b100c2fc4285879e0c120abc53d1dc1000e00080031ead051e1fc88c880e302b45d440038b9e000c0008f31028e01c40ab824b80023cfc7638f0e82af18bc0008f310b9e000c1eb824f02ae093c31785cf0006171400083d704063cfc8ae856b224617ec87185650c4208660cd84dc80e300040388f20832f15e495740718002173c00183d100023d5c00085cf00063cfc01d83db0b8a0f240a1922713661e5c3c987d70f16092c71e82291e620e940388285244e1e5483a87b508aa1e3c0a18577007600046e7826116463d6429f8aed134e06143698219032e2a4a22bc0b5175101c613c803b13ca114c0848457061601c222bc56b03d216bc93483bf06160e8c6a343db8c5a173c001809104f200047ab8f5f01620f6c1d885ed1e62113e1df903a87b718b404882791ebe02c41d8822918050f4679f91551e1d0f267ab92af1e7d0ebe98083588743137c2b3844f00610e1e2d48b9886731b1434c92ad0b021354224844b0672155c17388f326ea12ca1acd1c509be192c2c4431d817e02f426f41ff811e05440ff4313811e02f401841f98e9a4852026cdf50c49000e0008f5b000618bc0f684210b8a09442fe856b233e0134001800103f1059614c81650df9000e0f6800300023c841eb83131c7a0fc405981f7169a4244106431380023d5c79f8f21063a0c4c8e98f0e86273cc46e68421011a17148ad82530292485c2fe8efb0d0215fc18983111eb10c760008f211e620e947ab8f3f0c5a3d7c1df854b0db6091478781f123aa49aa122c62d011a094c1228ce9086e155a0fcc24f03f10c4e29f87b285bb00dc88c42678092035ca2e831484cb2c441dc83250392159426e424599e2339c5b08a6b0bd60a64875807d038907d60fa8e5b03e2394a11dc34f1691000e00080031eb6088c00081f903da467c79f8f0f0af201320fcc62f0b8a0124745808d233e108444b8f571e7e373471e911f19ba2f9c09980370b0215fc1888efb1eb2131429f883e8007000400141f583ee07cc7d3417f8e3a4e84956404d80023cfc71e8f0f009a05fa0f6c0011d1505fe0f98159806e18a41ea411985ea0df44b3404f9d06002e1138e8480071c947904001884e49540ac80010016000c5868a5b185e0564027800b083a050409a81191f0105666de800082af08cc1f88cf681ff11342444001800238e4005847d001600041198e36809f013c7a0800b1b5a000471c804f9b7a013c0008e3e8117050478d404fa5da002a000c0010016013c9cd8143028204d47f4916f1f01013e00091e5140e002a000c00b08be0004045845b049e013c00580ff0266050409a800b2422207c7968ef517724e12045c04f00163354045400182ae3c6c027800b084e48340008b9082af47c402740ff809e022e005920d24220004045404f809e03fc22f800a81ff002c07f813302ae05640a081351fda002c1228bb91f11056607f815701c2002a0abc45b0016055c20e911f0ad603cc0a0813525e23e020abccd5001503fe07f800b218a3d1a07fc45b02ae107488f856b0016109c8ae80ff1e59)) (q (ReplayFast.packedGroup 6 0x18c8e08429045a3cd2094c1bd011a10848ac85c5019646ec0ca809500ea0494106829f0c5a36e411181f3069a3cd42aa854319810496046842122b210d414f85c50c5e0944608923f1b72428c2cd8df28197000c0948f0d0252025471981291e2204a40de80cb00ea07ac78381f700ea07ac783816f1e12089c78481251e31032e04a80cb025238ca065c0cb012a06f40c78358819702540de8129031e088c0658fb11f5248d47e082df885210f41718824819706f411180950252063c2a48be701963e8c7d681f70985063e046842122b209448908199075d04a60948095000638ec0de8075031e07ac09480031e5e3cf478f857903de08e403141eb88421714046843704b20f3c3178251247e0b7a0c7c129000607ac0c7420f88fa4aaa0c7c035031e474c79e41eb800604a47a681bd08420944890800302523cbc2b58b150a9207ac3de88250875063e7eb8fc909d23f620b7c62d041d04a60c7848117160254094816f037a1084157820d011a45640ca844303ca38d471b80b3077e08e40f88b49024a2d2c736834308590d365aa8c951946026c5fe834d068e0d5464e8ca925f6333a0b2c62d02c9063e04a812902de0f7c0c7448d840e4ba419d4443888639a20c7c095025208340b780b3092e39f41df8557031d0f7e91a81f11cb2140c72f4359808a108405980a282df04a404a816f0c5a07cc1068358874302cc1df8b4916b22d2c5a7873f06923cea1acc0b3077e0c2c5a542df88ee0862107c4350b8a48fc046842122b213541e783c10e2e18840f1859b04da19841c586f10ee619ec53b416f837a023421091590b8a04a40b783cf012a12041068b8b03ca08640f9820f08b107961e082bb23d105be0b78129037a02342109159086a0b7c3168165075e4c340f9822311f6079216fc16f025206f404a8045016602342109159086a171410683af14ee0a6416f805b009a0f940f98b4c85bf10d41d042198bfa43f4997420f81362d520f2c2231e823d2478e81251e5906660228149112d05be04a812902de083431681bd011a10848ac84d90aae0efc0f98a21031f0c2c653416f837a04a42e28421012a06640c7856b041a079434086870bfe088c0b781f307be3d020f2c1bd011a10848ac84350b8a48fc03a818f0ad604a40cc8133012a44d42af81e50be60f5a0f2c421086a171410685ff044605bc02681f317160fac249848d041e3d020c7c1bd00ea04a421a85c5247e0234210915914ee063c89a868305bd06662e281bd011a10848ac84d9025212f40cc85fd265e15ac367821903ca05bc79982391e45066621a85c5247e06f4046842122b213640948075033217cc1ac859b226a1a243438b1886b310d404689670c42013401782e917160fac249849907721dea0ccc1bd086a171491f808d0842456426c812900ea025453b818f226a1bc4342820d1842026c2ab8a2116fe2d3c0cc8bba831f10d42cd8569031e0132094c1bd00ea004e009808d086a1714317923f084209448ac932f053217f434086fd08ee05241ac4013811a10d42e2862f247e10841289159265e0a642fe86810dfa11dc5e5899b00260d643408435247e44d42af924f12ce212c60780f5025108667a083171e85079636781e508a60b7a0dec1bd04323c3a254c04b07d90f2e89a915886df2d745af834316c106f610c8f3f043206f4745429d8db60ddc1d4815328aa0dba10cc003053a3c3414e8e81053a0254719809504320a741e5820d015e12a41198f08895300cc8ec8f07085207dc78988a5053d0f2e7858c5f083a0f2c11191210ad64574778813b1e110f2e03a862f18be296c3c987911de23c24401881f0276148c254856b1e32137c62d8f12853b025414e8003079638ea238c3a70a8229321e5c29d012a388410c8c5f053a025471c8039222238c471b88090f32514214ec3cb1d0e0a741e5cae90796000c79e43cb89ea08642388095015e08341e581f3114a0a7c7a143cb812a08341e591551e490f2e14f8bb5114a07bc1e5447188e213d62148035257511c603a862f08e2137c2b581f3045e44dc50544df853e009c01284350b8a48fc20e85f90dee1bbc6df802c88e3317c27a8f428433086478882191d020864a398f0a8433025410c847109be06f473444df843211c45748f4088e3086401c93c523e50f2605a8557169d086610c8e87053b07cc2bc8063045a3a1210cc0951c4104fe262813f08e1014610c8050833f236c220419788524cb204ac29d1e1e025414e819718be0f24046829f0a223bec01e8f31233e15e47ac8f21047207c40cf87a727690f2604a8197053a0f2462f8938879302548d6829d1e1e02540cb8c5f053a3cc477d8f591d160f2493142a983d2429a0cbc095235a145404a85c5032e023421090f1007e467c288829d086a015c1d782a91e1e15e41f78ad907d6112c83384df05321804921809b06160efc6194515812a10d402b8514832f0a747ab8511053a14640cb8f0e8a330a7474545119e7e0a7604a829d011a467c288851918be0a7c065c0cb01c63c4c778836d1e11038e01e8579222207c4992880701c63cd228cc095053a14442e28421011a43c425e919f0a3e14948d685271e123c447898ef10a9210a40aa85188a4f00f42bc906b264a15247b04525a35a032a28fc03f233e108415780cb0a3e3c4c7b0854920d5) (q (ReplayFast.packedGroup 6 0x48fc33b8077017602f418084830b3a095a03bc2d5058645c40248107035a01dc0dec4831661041e18980310906226a077c2b3002610d42e2923f037a012408381fd040a03bc18082c9286903be02b80ee820f01249ca81c90056062c068810722e506f621a85c5247e004c1058049272a06f2159c2e705ea004c04a84fb041909de1cd83970c4d0836024821102160724015940f01a20ab427340f9a09609da077c0bb090a040407780f88417004c0248095016a2cc4241848b017a03443fb8326837b0724015818b06c905767cb845f1db504962fd882b216903ce79882df1366055a04ac4350b8a18bc91f85a50026093c33b820b02ba054404780bd00921fdc04a80cf018e0b6416a913522e20af42fd80f306aa4bfc85586610dd60e8c2364095802605740a8808f017a082c21a85c50c5e48fc2d28125069a429c009815d0092093c2d284350b8a18bc91f8151017a082c0478125069a070c3fb94610026093c31785a5086a171491f815d02a202f4105808f024a0d3404a81330092070c01087f7056615ac2298f3f22ba3b6c76e82dd1c510496009815d02a2023c02480bd0fee04cc10580951e6210d42e2862f247e169412786770bf64cd40e280f306aa0c0410181bd01d2099c056846b08c6127c229866105be1bac0ab89b30249055e76d81571db9082e21a820c836f02b415c412ba26a04aa0aec435041a004c04a8f31086a1714317923f0b4a093c33b842d036e082c03b82d510b2364c8b8829b25ba248448c8345124a41e43a788e103c60572105c0130092093c2d284350b8a18bc91f842d01a20ab41f58102836f004c12785a5086a1714317923f085a012404a8f31223e082c99a840710b245c41cf87f70062057c07481bd062a03bc25281a9036d110e05f846301ad106e23192ac8813009c0e143e99afa35e439b8d3e87bf18bc13591cb0e3243a20dbcbfd27de31b204ac095002610d41068d9302a2120c2e2862f247e169412783df085a106c0db840900ae080c3718659073e05749a7802721e506de009824f0b4a10d42e2862f247e0834216804913da2cfc8b882fb090e03a407781bd216e06bc0dc81b707d1106e0b0841a885b012400f802b017651040e182d506024d3c879441ba85e10262d280ad11360e7c1a682d505720c8c91e43df8026012421a820d012a05442e2862f247e1694127911f266a4814203917107be1fdc018839f060205840de92ff01d203bc85b81a907d346b405682b9093e442483c43df817651221cfc0490fee0572106c013049e08340fa8203015905761809171090a040c07c4095802602540ae808f086a1714317923f0b4a012405e87f706aa085c00985a5086a1714317923f011e02540ae80bd00921fdc1aa834d049e070c01091ad05650a2e1458cdb0ac234941a58d2a856702f426c85a5086a02b415c82b3073e1e0c06b861f075f127c427439f89b210d438b90930aba056c88b436d811e02f402487f700ee0d9608180d086ab02f4127933506a90576317826b02ba051a1aad43f01e50d36100917103750b8e88983008417082c2fd4095802650bc04a41f58c5e09ac0fa428b873e348466d40958026023c02480bd0fee025421a85c50c5e48fc2d2824f0cee02b4106828b05c60b5406380cf22e20c04189829b035217ec07982b901ea41e41848767096d0b8e08182b50026012406b846b093e1294231866105be116c51042df96fe2d941b2834b1782212c5c442b596c62df41b2834b175a212c5c3428b817a01242d2824f00ee036406882ad09220fa401080592882070a04ac013012a50bc71b41f5a3960e3c1584095886a004c127805f015a3cd42e2862f247e169433b8095026607d210bd40d05350836317826b23960e3c15a41f58a8610a421d881f0f222c3474241bd886a1714317923f025209ac2044129a5fe45c456c4095817a012479a807701b2034425182ad0a862e8a03bc0bd011e0b6416a913509b646bc8b8829b0bf5004e03b80031e9602540de8013029e1162092cc812015004e03b8f0f037a02342109159024a0254009819500ee07d410680b31692263c8e98f20824b02545f381bc802706f42d28012819709440cc407780ee000c7868077037a0234065829f012a000c0928e6f2372399a092c00300ee06f404680cb053e2c5404a809b041a07cc78f91b91e9e000c7f383f1047211c4659862d2009026e12891fc80ef04a40de8075019604942e291bb011a0a7c04a80771cae3924726836d1c9d01de09481bd011a10848ac85c5019646ec0ca809500ea0494106829f05be07dc03b809b1f5a48ac65182270c5a0a2a04dc429011a0a7c2e291bb00ea0494210915905be12f41e38037087a470440f88250ad61f5c1bd881326fa3cec1d8821680ef3cd403b8f79044e2d24644809b08350b7e78d8fab1ee6063e4bc9257276904a60c781bd011a10848ac85c5019646ec04a8075024a04a40ca820d053e38dc11c81f1069a18b40f8823923a639ac2388e6c831f06f4065809500ea04940948e3482df07cc2bc822d00c504a60de808d084245642e280cb2376065404a8075024a083414f812903e605bc0c7822505170b8c16f83bf1f22405c1458331193d0b8e79d9317051629320c7cf1b1e563dec7e78541045a0cc46508c89069a2d24623828b193d05be0f980350af2) (ReplayFast.packedGroup 6 0xc7420d80d6859306f421a85c5247e004c02d85810ad619dc11185f505920bc6166815085c7005c9b142dd85aa171421a8d5707710b4616882dd06ba0d445c242dd96be0d1c5b042d1964a2c7c1a28b2681f3252419080f8837b004c02d82d1012a01243e282dd03790b7e78d825f25b22e6c5b4828116a90b7621a85c5247e160433b913509b60db2168c05b002619dc2c084350b8a48fc2fa856b04460b2416681bd825606f2166c08f07950b2603a8d9b1b66454c6ce410f819a043a163cb9b179e1cdc5e9410f9e76043c5b0940916d909f64c28b8b09320faa13acb27166a0d7c58f425f9e76092e5e88bcf0e7a2e6a11dcb4704762d6210acb610e7a2db2108c5ed0bd6092c0e241ad835a0dba106cd291a460d3c6a4412580fa12ea090cf31024a04820edc4411e61076669c827d1a25059e2a385411ec104c621a87f70262081c2468627066e09b2096c20725d2364a095c095016904a684788a912d6043a066cbd9019a370c5ce4123886a184c289410f9e56089c79d4101807626ba079c4d7274503a65d5872f175d031e6098d431afe1ccc6a040bb8d3a4caa02dc09509f6016a03bc43513f1016e03b862d0b4a004c04a8677086a171405a80f305b20b541d180bb003a016c1088a4113f217bc8ac9135032a054406340bb80ee18b407983a300260b6404a80b50b4a19dc05d82f9129204040748151018a033c89a9407066e2f82074c12b01d1040604a80bb12920be403b862d01e60e8c00982d9016a169433b85c507360e4c06381510cba033c04790f10bd61b345f040c781d202f489a812e8177004c07982d5012a02d42d280490cee02ec41681a90362084418981e705fa07640a8815f09062c840b38215164902ee03b862d01e60e8c00982d5012a16940248677086a171405d89f90202054406280c7011e1fdc1714101816a059c3fc80e9890649c205dc62d0746004c16a80950b4a012421a85c513f202ec0a880c5019e031c04787f725fe0c0425b815b0aad02ee05a80130c5a0efc2d28677086a17144fc80e90202364c0af848301762c9c592889b00320d140f3410185aa0b6405a83bf0092023c05e91350fee00648d7812f04da0c04103815b0aae097c79581db020228840a081568203155c05a83c9172a0a045b240e985aa16940248f311e761534080815f09060bec05d80e9165604a424f90b682033cc479d854d05aa0b641df8049011e02f489a87f7025e0c04103815b0aae3702079c09500ee16940098677086a1714087894901e6007c00e8d6300b627e42f782c722b103ce04a810f1292004c02480b500ee18b41df85a50cee10d42e2810113f2048c0998151011e02f40d987f7064e26141338453025a155c10682df08d61044a03884b04be2884079900a84bf506c5ec420d8aae02d47988f87024a2d92096c3af025a09d2091c0b5077e048c0b3c33b1b26191c095c0bd0255048e3fc848309c1040604a810f105a25240098049016a01dc31683bf0b8a059c0af808f017a09d43fb81b30bd60c9c13690b504be0ebc543814702023c6c79d854d172a2dcc13e8b64821f004c0248095016a01dc31683bf032617140e281c90bde17b40158027031645641648373041a0544091810f04ea051c2ab8f871e363cec5ca8b8916fe2f041d682cd0fd60cd2106c2e7041a004a164d159012a16940098677086a17144fc82c7820611ac91e913502a101de03b82b38a0a025405841ad835a0d2c93241ad96f20d5c5c241259e363cd44b182b282433cc479a842912c6312c761407780ee10d42e28095002619dc0d68121024a0b6406282c382a209dc91f9407066e1232092c013009202540908949039200ac08581ad00ee19dc21a82c301ae0494258849d15b10b0e0a885c504ee48fc16186270722501c999868306090b0e2e28719040e1c7c999882b0609049604a8121015e25240144121802602540d68077086a171491f86770242049416a80c522e2054416c808f280e0064a1b402980522d52159c2291d85048604a8077024a054400981ad086a171491f82d522e2033c06282d90092023c09087f7003217ec1368be10d76472a0d6c2f10359095e0f1820b84da189a0aec357068a347a0a3ca6309da0d241ad8b78824b004c0248077086a171491f809502a2023c05e87f7035a04940a3810301ad051e0a880bd0092023c3fb8677086a09b48e58147040e104499986832486420a092c013012a01dc0a880bd0092023c3fb81ad086a171491f8103086a171403b8151011e004c04a80bd00921fdc0d6923f04ce057409241ad85ca0844163415d930a042c2854125886a004c03b8151012a02f4024808f0fee09b48e585c5009a48fc133815d105a059c38e85290e2e14ac09281b307ca12e20aec01302a2047c04a826d011e04848ac84350b8a48fc0e285f702ba0efc1e089da82bb02d41968129093e1f8c01483a082033cc41858b6116f60d2c5c24077812a13ec03b40ef835206c401884070bf901de04a80770b8a10d413b801301de0b6491f8677016a040405e81bc820302d4161812b037901de00980ef086a171491f80770202429a083c15d1e61040616a82c322e201240d4937b036204042fe840701760b4488940778b8a10d404a80ef0586004c16a80f9016a01da07cc82d01f2084203bc01301de0b5416184350b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x430412d8ba8840302bc10083a31682006a100c0e91ea907d67988ec11e6a065c7f341db974a05cc2d58ba6835f064c2e7801b975a2df45d78b930d621ccc00d40e981d22eb2016cdb11c0e386470d802d1c3903ce0098179237a05e400a83f1015e03ca0bcc0150026000c2e2862f049e33748f585fb0842107491f856b0b02046462b872702f2155c0ae805b035e07840ed862483c3004c1278269052a07820edc57f0b460ba41de41af984a065681090251db24014016902a80b7016c02c4179802600541f8862f19ba10740b1c55702ba354a094c2b500b103ce2ab815d174502ee167848880b70e8c5a0828a80b33cc47608ff11e6a3f9c016c03b25c900562d2802d02f2005402b8059086a004c2e283bf0c5a36e46ab825301620362016c17900b200b4046805b0dea085202dc059002a016c31683ef0941016e0168417011a05e402c80b103e900b62e28013086a19dc02c801502f2107402b80bb214643c426880570176133c956857109f5005602c8015083a0d8402c8015053e004c2d2805b086a007405d802518be19dc2e2802d01e6235c284405b886a016400a829f003a02ec01280130cee1bdc377802c802b016400980150252058c0098059002a04a433b84350b8a0654316837b247e016a0cac01300b200541df8129883a10d42e2862f049e447c91f8d571b7216041de8201035d00562d2817900b2004c33b80150c5a0dec37a88e900b702cc2c090c1119e51d200ac17900b210740098677086a17141058015042e428a00ac01300b205e410c8c5f041619dc2e28571016a07d4860816105b2004c02c81790432317c10586770b8a15c405a81f5218213444738129002a065425e8417044610742fc84350d1a051c13e8f311e6a3c6c7c3810b0852076c412881d0fae211402d82750e0a184c962851a84eb051c79d8a670739016e21a802f00b612ac24c85dc83eb07d4a3a42198026082c33b8581218251d410bc08d042b02c40fac30b117105e602c841d002610d42e2862f223e48fc0fa41298d520b5c3464015802601642e2820b083a447c1bd8677086a18040bc85a521460054013808d015e071c4a492150251082e17c820a835f19dc1728319218206bca3a420b886a171417e923f249a18bc13641f58026160420e8677086a171466e85a50dde428c86092ad11ce00948a0415d82ba15342a2904e83b33d0c0aa8ef6837b34fc67f8281198106be024840882f30e8c13e81c480b710d41f583e700b505966ab8256821f0374431810e82bb28848174157a03e506c6e0874117ad04965d68ba30e7e2e4a04ac0950a8e15041148ee2824708545b5411d96aa2da413d8b74812b08a40ab405ba2e246d41804059802619dc21a85c500b60234210909104a6456402c805713ea02ec04a847709aa0f3c10c92ad0cc215c416c8683042201e485a409580b6025402c40f980f2049204ac013212227d4210808d22b2094c21a8199032a05840ae8095242e1eec091928107de10d402b80bb257e0fac5168615073a45cc07c4095886a015c05d91590532047495681af012a112c03d8ad882bb094c210808d0b8a15c40b285fc826318640ec412d82ba34ea02cc01300b642440598013025a160402d8421011a19dc21a85c50c5e33742d2923f0532198487e80bf00b20b5414d83df22e10166009808d008e1604210843519ba0a642d286770b8a18bc91f8661017e1fdc8ac844904a6035c02c81bb03ea040a02cc4350b8a18bc91f804704a642440108059038651041488719239504b602d8421011a004c0238253086a17142b8911f0bfa0a643168211221a43ac0e5818b064e42d2095cce719b20d0c66f411d886a015c05d8043220600c40bc915881f310d402b80bb0086021c56c81ab059e4dea06cc04307722b4498a40958086110a02dc2b3012a03e431683bf00b501de454875b114a09ec456405b812a171403b805b01f203642f385a50026160433b82f0821f4b6446940d980b603e42f2862d0256036434b8699019a37aa06cc12b00b603e42f285e70bd218b42d280130b02025433b82cd01b2009405f9159255a1b1408e82e325b2043a06cc0130cee016c2c080f90bce1694166812b0bca17a4316809501b204761d1848304ea2cd459386b91665036602480d9055a48f41f583270386008427340f9812a04742e284351aae2b44164805b002601243e280f9025a0b740e1802705b504b600981bd0592171421a8095023a01243e280f90242355c91f805b242e101c10b8013037a0b242e28435012a047402487c501f2048490b84070fee355c568923f00b6035c20d8d57077e1c4c1054121818a0b8a08fc20704ad047616481bd0026025402487c5023a048404a84350592004c3e285c5247e06f433b805b0b02047a090c0c500260b5421a85c5247e016c2c08677242e101c14d82c322e1047608e82c9012a004c02487c5037a004c33b805b0b0210d42e2923f023f17c4178411d859204741459217080e4cbc04a8013009206f42e2811f02a104761649217080e4cbc04a801300921f1409581bd00b610d42e282df023a04b490b8407265e004c02485c5023f02f408f8130823b004c0248133086a171491f80952666054413b811d0fee048415d83c082430484229810304cd0b6e0098049086a171491f85810cee17c416d83110532) (ReplayFast.packedGroup 6 0x171400e8043003610dc00a80030d2e0e8c10b81cb26061594a0a80850c5501de009801d000600542e28571005e18bc00d810f055e3d5403b8f1e821f00542e2802f0c5e006c21b8013003a01c402189f9000615c420e85ef03222904058808104320216390919680ef037414f80b104ea054424183a7164d00be009801d0bf6093c2e285f9080e006c21b923f0ae201c400a8003005e1c8403b8f55010a07f403e804d0b46092c32486ac810b000c00a80130b8a00742b885f90bf6093c7aa801b086e01c4203804303160e8c0424077808601dc10281a726f6437c073917480ef010c092402f802617ec12785c50bf210742b88015000601dc0d7401d802a00740388003005e179c0bc8f5501ba01f408740858162092a00ec01300360054001802f0bce17a40428f5502f2007496c81b912ea1f8410b4085802616042bf8437002a000c2e2808d02e5007601785e70c5e004c038804302f20074058808482f3004c2c0857f003610dc00a80030b8a05ce12c83cf09aa3722092c0b122ed047e174802280e300541f88013002a000c2e2811f0c5e01c42b880af17263d5478f83a71e5d01c63178013237a179c00985810afe18bc00a801b0326000c2e780af00e1047e00985c5023e15c40bc411f803610dc2e2811f002600540da92d90372044462b92170c4a108422b8291040e0a2c12f411f8026005400d84370006171408f857102f218bc057817317262eb445e82010bde3d5412c81250e6614845d74201974a07141d185af175505e62fd824f08ad047e00980150036064c00185cf0afe1604017862f0bce02cc84880718402084c45e825a805f004c00d8437002a171491f817f18ad006e00a80130b8a00bc3168071049e05e4021801b0bf20ffc08f8d57189e09920c5c10b094e072422e818b0099076e16784b8823f000c00a80710446004c129802f0c5a171400d85f903ea0ffc0bc81db023e1c649d3411f805e18b42e2801b0bf20054038817907fe000c111801304a6093c0fa81db016248fc021811f028e06c413d802883b7004c1278253016218b42e281db0e321ddc3b98627095e0e4404481b1028d076e009824f04a602c431685c5247e010c08f8147036245da06cd3f12321006e017862d002a006c06c81bf85ea0e3c1c584b281b3004c00a8071049e05e40df81b50006088c12981f5003600bc2bf80b103b62414021862d01b209ec02a8a9904da188c10393890475076e0448bad16fa2b441a78389170d006e001801500e2088c0098253049e07d40df802f0c5a064c2e780b1028e081c3bb87730956006a0bcc01300e2093c129802f0c5a0054063c3f108ad01c6017862d002a004c2e285fb0f7647ac08c817900e2031c1dc8319253a076a13dc4b10d5643ea0bcc013005e18b42e291eb247e17ec00a87bb016a1c4c9568119080e01c402180c7076e078486f8625021b02fc22e40c780260054017862d0bf61eec05a82070b8a47ac91f80710e264ab408c8421080e15ac6dc800300b20a2c05f82d5018d03ce18f80bf018f437c14d4071805e18b400a87bb0842016e1f88070805f004c02d81ed005d021e7ea85411fb100be0178179000600541118197077e016c0bc802f01e610742e28003002a021c2fc82231e3e07d41d38b97173e031c5ca873b0e622e745d083a30e4e051a063c3a7172612ac0668b9d0c260e1a043c2230bd2065c78f80b1214900be0bc83bf0b8a000c00a817900b6107400986011eaa16042bf9217005e02c408680cd0d3243044af825a80b705e400a80031eaa0efc02d802f002642440ae85c50ae216041298421242e155c0468087018e0ce412d408780860e8c96c88f30c060b8c195802121b2021a13acfe71e623b04a398ff080b7016c1118179002a000c079819702ce07d410583a7089e087e80d8ffd01863b4a105cfd51d6e3f249c988f681872c5499640778b8a17e46c883ff0c42095c0f185a305ce1924479405b80b600bc0bc8015000603cc03b8727077e085c1d1855702ba2efc0d740778006005420680130322030c021821f0416077c1d18076843f000c00a855702ba06bc5ca8bc30e662f0210cc1c5074603340d7421785163cba0b3c1671f0e3b4480e8ffb043e406a0efc5c503961f6c0ef420b8b8a036c520845d1a9a18aa04ac20b1e3608a4760405b82f2005400980030b0203cc02d82230bd206d40cb856b1e3e01641d38b9b16aa2d0420c837d271101de2ab815d07c606ba02dc0f3002600bc0bc8015042e1a6402d8b2f071e02540ed826d242e096c49a8076812b010c17481fd021243ea02dc003002600542b585810e4e016c7aa8f1f024602542ab8bbe842f000c00a817901e6004c2c0802f1eaa3c7c0868217012a155c1f1421796d62db43978b6e821b010c96c88f30c0604348a54215874e08320edc37d03b5082e11382331d6d076e2e283ff0bce01320d7d021204a3b64a39900481e705e405840e9889a02ea05ac5c507fe179c62b402f82f200542e280f3083a085410585f9016a03a4309861707e222f4017894903b503a605a8003002a03cc0bc83f1042a10742e2820b0c02088c0cb80e9016a05e41d183bf002600541f881ae816b05e410a80b4832f408476c9005032e40aa10ad1bd0025082e00985810afe005407983f1083a05e40c980030b9e02bc45e82010d32)) (q (ReplayFast.packedGroup 6 0x1e491d82a7175101e62e2857f0b0217c45458284809b00ac02683be80bb0c8402e8dd918a20e3c040862280bb17148918d570775013601580130b8a18bc12780870406013489181c51aae41e2026c0130406010c127862f0056000c00a8657003615ac0df921520f2070c2b28623016a0782017c111051e188a015c05d009a108421b808d0006005432b801b085e0a7c8868013008e00bc12990eb039600ac0e29091010a01e406b4085802601340178421223e46f2026c05d0006005432b801b009a0a7c0b68f54809b000c00a86570036004c017805d01b20214021804d0bda17ac06e82af130202540f340dd886e17140e281c70d0a27e4013818d085e0bba026c08501b2017421b8003002a195c00d80130b8a03740fe8081009903760098003002a195c00d802f00ba10dc06c8085008601c47aa80dd01f31714237818a810b036402e802f0006005432b801b002617141f880af17263d5406385ed0bd6021407c8971175503e645e87410e6e2e8c1518bae81b300bc00a80130c5e093c043820321c607142b283a309b9021e00a862f00b501760098087212200bc210911f22b6000c00a8657003601744b880d909fe13f407c80b281b3004c017808722b604cc210911f0006005432b801b00ba25c4367855701b2042c1f88949242a0574091410b8006005432b801b0d9e004c043909122b604cc2e2802f00ee0364210911f0216155c129805d12e201f40ae8123026233d206cd02120560c5c8124087805e004c06c841d223e000c00a86570036017404382230bda065c0fa81190a72082c1d3811d81622e6a08cc223032e06c44b880b102ae1c9c5c0408780060054017801301b2107488f8657003601744b885c50bfa02540cb81f5010e14e410583a713022d82043c41d0b8a17f4009911f0006005432b801b03ea04740438119074e1a6430b861313764eb4851411d839e082a06cc003002a195c00d805d01b2047411185ed032e07d40b380c704160e9c5cd807d1a75047606c8003002a195c00d805d023a02540cb81f502ce082c1d38b6100fa339a091cd551a721cdc3c0411d92e20fc44a480af242a2eac5c98baf0e6e3d52087d1230b8a072c2b2804c81b3005402e801304060fc4017862f0006195c00d897100d2020648186490caa1bf202ec0030026005432b801b010217b406c909100ba02cc8fe810e82330e9c677873519e5043e009802f0006005432b801b010217b406c915b0d9e0234099805d0aae0574108861b0216043c1228c8f04fe3342087cc990826329a085cfd51fb20c5c7eb40d9802600bc00180150cae006c04085ed038a0e8c02e80850086071c2b28095032e07d464880d9074e043a06ccceb0b56322a042c3f1015e08045a640818b8a004c017807700ba000c00a86570036031c058802900860e8c4a8810b0656020203bc4211c1101c602185c5224617f406d8a41080e064422e804c80bb00bc00180150cae006c00985c50c5e093c88f82b12246036c5208407084209ac90a8621036e010c22e402f8026000c00a8657003617142f285f10afe16040178285086e315c38e923f255a009462986fc805f000c00a86570036179400980490be615ac017807100ba25c40d581b900ee0234848915b00d601f403c81bb02c603a427e84b880ef02c403b8727035a02540fa405d802a000c32b801b0bca00bc00985f30b02171402e808501b2046420791fd0bca17cc2c0856b016201dc162811d012a3cac087c0870415036600180150cae006c00985810be61794017805d010a15ac90a91fd00ef02c416390051e763cac03b8ed8810b1bf42ab815d0d760fa404240cd81622ef2042c1bd1e5501de11f877c80e300541f880030cae006c2f2802f01662ea202ec95111da0ba41739215068100be00180150cae006c2f28013009217cc2bf856b0b8a00bc8cf820305620ae41358269242a315c205840f00ba01b403d884b00e201dc37780b511ce021424984fd07e902d67038e191c3a36c401d9324810b15fc47392ad096e1134041c29b01ad01de2ab815d07d20652038c0490be616042b586570d2e0e8c4a88071181a1bbc999836300b101c61d184a509320b8c06c405d8be61794101919f0092195c626919722ea00840e183a3004500be00180150cae006c2f2801307e201c40b186ef03f6171401782f705f2046402e92ad081e02fc0dd4071802a0fc40018657003617942f982b104d609a4425802307460074797402f802a04442f292150c460a445d4401d825a04aa00dc0150026171400d8437003a00bc31687171aae315c0388256805f004c0178013003a01dc03883be80ef004c00d8015016a1a640bf40718c5e093c2fd402f99ba0efc00ec01b003a18b4a38401d8b8a006c009801d005e180403b81b1055e01c4041807d000600542b88f55021e1ab40668207028e3cba017c07100ee020c03f807d0026000c00a85c5003a15c4017862f083a17bc0d78085012a048a042c3a3094a42d2041c02f0c5e004c2e2801d0ae202c400d8437010a18044fc80770362000c00a8f55055e01c40fe82050086043c35680cd0e42437c041410f8c8e0d8419f814704e9021601785ef083a004c038807703fa081400180150b8a00742b8862f003602c40d78085019a1a64390919721be45d2042c01300e201dc0fe802f0c5e) (q (ReplayFast.packedGroup 6 0xc02d870700d200ec6ca80a1087e050440f879124b6088c49e8bd3015a45bc77a406980a210a42a0843f104e1edc796814107b6054c53781d880bb45bc77b405b80063d1c01d84290a82000c985805982823ce2028c5410e5a000c2ab8051004f1c1c6be93c711fe009c6124051885215040018f4700760384985404d91fe0b9c10a91b10bf100be13c8263005e4bbc6a5841904f2098c1378d1a808724f4683402f9a364f1c688402d84e22dd2015cd7d278e34fa014c6c30e4623fc6e240278e521c8c173864711e500962a98286804718c4894401f8d2a418a00ec23f1815006e1188ac4802b023c15f4013846242ea001c01300060054013862d0cae006c00e801f06121d9c01185c500ee031c021874f004a0c8404a81650fb6103c21b91230c4601340d389030cb602ec2c2807d00e617740d9838d210d00960098003002a00742e280270c5a01dc32b801b003e0c24014401f804e18b401287e50006005432b801b004e1714009862d004601dc00e8095003e00ac01686f501622ea403f8073093e00bc0d881a909de079a017d28501aa13bc0a8402d8006005432b801b004e1bd400e85c5002618b40118077012a07d410f804d004a1de4103802b004e18b4a05801f0026081400180150cae00943bc871921be4dec2e2802303fa010c8cb802d00fa016c0d880ef018a0b42016ca8b097201a4078845c804b004c00180150cae006c01380230056007c3a4875f0d3e1a5c0fe81e90b8a18b403b801d0dd600bc01284370782079424682570c42126424e848f0e36163c22284d919f603540998f2f005a34b474e402d812e1e5c3bf85b2804b000c00980150cae009c316801b003a008c015801f03fa00bc2e280770e921d7c02186f503ea013410f8059021e069c01284ef016201cc0168ba2804b0424367909900ba114c06b8051004a02dc074807d0bba3a24a338153251a14ec7ca405d841e3b447fd81071365016e29f946680b317140d881a90bfa448c203825717be09dc32d80bb18e5014625a92b101fe035a017c5c500ee025200fc013003a009c31680230b8a01dc00f8029816200a200fc013004600ac0218003002a195c00d80270e9217143168077003a01c42fb801f086e0abc1e081e304c2079424c849d091e0c6c0698133012a3cbc017878f012e3a22017d3fd1df1007e00180150b8a004c013862d004601dc00e8657003600ac02180950e921d7c0fa802f0daa007c0848089094a12640698133009a17740a98f4b12f2150c4138f7f0415013680e8fff01863b52017c0270b8a004c316802300ee0074058402b802a009c2e280130c5a008c03b801d018d008e00e8003002a195c00d80270dd61bd431686cf0026171408b802b011a42448ad8133004601348de806b005e06ea011c0130056456c0999091011a171400a80270c5a045c00186570036012400e86eb0dea1b3c8de802300ba01ec036804d255a02fc2318082809b386470e83171c3500be05f92ac8047004c00180150cae006c01386eb0d2e4ab401180150b8a009c31680030cae006c3af81170dea354c016901b0a86408a016c5491e9500ae00a80270c5a000c32b801b0be6007404a80b116d1008e31685c50e92129424c8c57081642aa00ec003002a195c00d80270dd618b400985c5004602340238077233e0fc4015805d06120072015c013002a008c8cf83f12122000c32b801b004e1bd40f585c50c5a01dc023808d03560444148912902ea188ca20819b03f200aa00ec003002a008c8cf80130cae006c01386f503d61714316807707e2011c8ad808d049e1bac158805d189a09ac3af8749255a212c62b8d53081600b400e80cf063e02fc228934f01ee0a6a016cf350a863cc2011c013049e000c00a86570036009c31685c500461d3c01691230c42472c2b2828f21cd00b601380230006005432b801b0e9e0c2400986eb0c5a17142b58049022e315c017840f00de02d40138003002a195c00d874f0b8a18b462b840f002601241db83b50dd64ab40f090df021a188a011c0270c5a004c12780232246000c00a865700361bd4016820321c61594028402d804e18b400a805a8057039c0ed4023804e18b400a85c5022e004c00180150cae006c2b5824f004e1bac37a862d0056080c15882b904d609a4425802d00b24ab4011807b00da02fc231826721720a6a011c1ff004603cc00e402b8026000c00a8657003615ac12780270dea18b41f8802b0372044489480ad025100ae009824f004e18b40db40278006005432b801b002600ac1848027084242441df9281233e447c15383f1037e047c1de4027804e10740158013009a01e414f8025086e000c00a865700361bbc00985c50afe179491f8c5480f3447c1df406f8cae0fc402ecc4d0046295c95680bf00dd009e0158003002a195c00d8013009a10dc03c80810086021401381fd00ba17b46ec8935131243ac0ef4027810a010c21b80270bda17ac06e4027808617146ab807112b603e401381c8810b10dc2e285e518ae1c7487e40818006005403c804d0cae006c015830900260fc40578bab117a02045d285af211e2d32040c5c50afe16042f285f1050901e602684370056000c00a865700261714317824f1aae48fc03c80430406078483c86250aca070a03cc62f009a000c00a8657003600ac184801307e2) (ReplayFast.packedGroup 6 0x169408580ff1e81042e7a0810b1e8e3bdc0838f4303b205842a184c709e242348fe82a512d9042e08280c1829a134c060841f086612042a78af519ae28d48d38404820f107c04684330902133417f850901f209644f6839b188a057c17d856281ff01140a78bcb1e8903ee743800101f6034c79e80031e8a00cc7a0823721c237bc3c88429103e3d0c9448481067903ee7438f472422207c3c88b0d02823cb207cc54f250d036609c84c501b103de0008e7081e706841a5911a81e33c0c0018f0081d32f9c7b640d79ea6000c7a84011898a16fca29822d0f92004440840d58856044a069c0d501ae03a42158ef71e5a40a406940e981d22f9c7a240ef9e8a456c78540e988560b02072c403230d035e07280d681cf093402384d9011a02f40a48c37230e136c3fb815b0676191c32a8fb30b064cd2072c5491e5a03860a280dd8dba08d404440d9895a0cc411a884281af3d1c0018f4481ab3a1c71c93c523e9034e40e9210819b07c42ba9348818f14ec0eb40978b42025a062c4271e3d030e11b8f26817f476405dc42b1e5102d6001830e814310a4a1c4095a32a3a3a01ec03d1d01023e31e80030c7502260b487ef07f6214c21c408788523a3a016c2d3005902162b9930e8107000478f408180023d32012c415004a3fca00fcf8507b20404072801e80ff0fbc2aa814f0212429c8fe93eb19f6341203ec6dd028a0c5a03dc8db049101ce039908d1d2101ce2a1842911ee08fc79b4071a6d23c32037c0011d1101b620184da80b74aac40f8429097e4f5a028c1ef255100a60cf8b08804f1cb401380290086016c7ef83b100a20efc037800320663e6479a8263066201b2028c15d00a1016e2a6805b004e3cd40388381248901c601480271e49016e014872d0086016c18583bf004e3cd40018fe51736297c7d08137186a089c176405b80521cb42ab854d0e5a016a036cd2925b63442034c26304520874552404380521cb41df830b023901062a680cc805300a404d80271eb200a4013800300e2023c2a68f350752010c03480730266050405e943d14de054c2b5842b1e6a0ea42a68001072a3b5441387b7030603ec03c8e2d0082015c606806c80f300dc8e04073804e000c01480711e6a010c2a683a900d20e5441387b727660602034cf351dd600ec0a080690125010e1d4854d1d9a40541ca88270f6e010a038c02700063cd40388f6b00e6050409b8ea280e73a3c01d80a080e30ea42a68ecd202a0e5441387b703b24cea017d21d00571e4440f92108053009c00180291eb209440cc80451e6a2f2c0998f6b1ec207042628efe80531cb40ae8027005e00a4804902d1dba00ec0a192270f2e1e543f887b51e6a1b6c88a84bd017a08cc14e4029805e1cb42ab815d004e000c0148f35075234fc01580711dc636dc36d8d7b1062051462c8709075234fc3968001072a2ef40e0881f104e0a9c14a84bd107a1edc6608d191aa213dc1bb81850c0e07441758303064a0c8c22980df1aea48e423d8d7080e32ef4150823319fd01362729142805f1cb42ab815d004e2fb40a88c58805340547759039007647cc3c8881f16a1009e396802700e200a401783bf009a01be0a6915b019101ae0a6841d024e0f5a026c72d06163cc420e8545000647f4111806b0e0e10c40268f7d0cd204dc0aa93bb022a211a035cfe10f663e6a017c073005201c420e80270e5a000c03c8707005e3cc41df830b00d601340378eb8809b1cb46a587290e561b0c026406f9e620504396830b077e1074001807b0e521cac36188ff00dd01ee39683bf029630e2035c41d0e5a000c49e8d4a805f009c038802900e601e438385450e5a000c1df830b005e3a7c0aa802b00d6352a017c02700e200a4039807900f624e4396830b044610c43838545000600ec04c878f108a4eec0178f7c80f701e4383841d0e5a000c49e83bf0616352a03cc0031dbe000c7f080791f360ec42a2807b0446496c3ca87b500863cc203dc3b10e5a3cc41df823f19d901e69aa8a8f24ed00a6038809b005101a63ca87b500874ecc99d40298006009c03880731e6201e438383a9083a1514396802b00f6010c1278029276601a2021cf31083a000c02182331d1501ee0018f3100f21c1c396893907a2058403d824f1d163bec1c18f0e80f7107449e8c7717d613f42ff8c87277a0d4c63c40798752151476f8141243a1e543da933b02a605545378f9a80e7009c79f4071804e1cb42ab872d00063cc41d4854500e2000c7ae40718e0e00aa013c72d0006009c1d880710e0e00ba038c027076201c413c85410e5a000c02d8557077e01cc63e810502c101ce0aa81051e0501c6013827907621cb405883bf173501462ab805a804f009c028841d0e5a000c79487071e360efc1858d4b0e521cac36188ff127a01be17385f9236201ca028c0270136009c20e80510e5a000c749806f049e01c4394872b0d864f1c47f82e70bf24c14742807387520832038c70717a60a8474283a91a9501be20e872d0e0e1504001893d085210fc41288491d0a0ea43a186cf0bfe47ac2da8429000210fc5e98825015a2184304858f0a263a22036c2bd247a4532035cc0518f901a664284e31a95009e39680030aae009a02dc3bf061634fa013c5410e5a009c21485410876207c41e8f65027a3ce2028c051083a024421485410e5a)))) (q (q (ReplayFast.packedGroup 6 0x16c720404d8022013404580bf1c6e02f426c8149235e10dc149814501861b7404e8b348187000c72140bf802202fc72280c31c6d027611a809d1829030e06a8e42817f009c02680cb0117004407d808b1c5600ec731921d0f26200c05f800324a639d205fce2b1cee398c017408b802203ec05b808a8177018471240b782323882045c01101f6022c7128e630085022e0088e21028a004402180fa809b004471f80110116000c72180b71c62152402640b7802238da045c0111c6203ec00880b71c89010e0178e44808304ec6154031848e4e5a013ce35002300c407d8037004e004402140259e0e011c5f18f1b04464d62008c031002202cc84680110a9e00c40128f2b011e0102012c03101f6009c01b8025008703b43d48f26804b0044021841f011a16942668551004a022c21b87fd02e21c5c14b8a3501ea111c24785cb25961dd4202838d204d00960088551099a010c20f808d0b4a1404379808b086e0a5c51a802481170044021803101f6009c2d280c1017d010e01880fb008603b4741843d103e1e44045921c808700440218171006203ec01380370902031406140438062009c05d8042818700043d48fda817f00047ed847f1fb902ee0618e8280873a0c9ff8f28804f010c018800301763cac31d80268087010c0188003017603a400880fb006e053c90f845308cd010e0188003017603a400880fb1d06010c37a8003006e10f460c80be8087010c79540bb802200c40418003012b133420e80f90a1243242348094802300c407d801101763c8a075c045011a0524967809f080603aa05dc549010a3c9a008c03100223c8a05bc4c5085602da008c003020600c478d80bb17ce46f47948ef300223c1a083cf2504ba3ca2081c03101f6040c0188e82820751cc79140ed88523c92021c63b008502e605c847881d310ac2148fe481cf107c269814d2356108c28340b7878e37749084059866208d41f9402b846600ac92d40318062016404d80b700b203ec076824d01d2039a076c03123fa0162074cb8d0709039e1bc8f6881b310dc2198f52816f00c442b805880db153c266852f07ee433407c4059806203ec03680b700c2000c06c80e712f2207c3c880592439039e03080d90006028420e80372422207c90f879108a64874471814122c63bd206cc0031ed6484440f8791184e487205bc06d006203ec0438e8f070a25e42a1856b104a218442481111d22000c20e8e930af23a0412794591d2a1c1c74283a90e8a1d0c2d486cf24da1822036c03101f600dc036806100062ed405b8f710a9a4a24988881f08a61e4405592771e0502de20e84cd2422207c2a7908880db01b401880fb006e3a44001841d122a0004744921f08a64a5c07c8509012b09cc7fc406d8062133407d93e900da00047498e89010a15349198e9480db11fc07d404d8b720362018c031009a03ec2d28095016e000c000860501ae37840468037008a039c7b492e525562e3440f824d10020f4c2298f37031e03c40a480bd09f2029c3fb806d0205039e0018549008a000430280d701d20934076848101ce041c0518f370806508408940e7898a039c07841078002181406b84810a9210d40018f37020e044e7b792890db6214a083c6310e2e154c296863f082a2b7414a89fc81db000c5d840e98006152401b8b8d261d02de0898095806203ec0018f6301da435a018c115009a03ec01b85a50062028405b8f6b0a764b942b593bf1eda10841288be701e20b8404a40b7814202dc1288421006e01145f38bcb026647b440f881d020e200431983d502ba15ac04a80e8820f10841e3881f103a20041ea856b0bfa1004074d2371dfd02de05080370f5209747b44031800202340188de71ea610cc0838f6d08420944217854901d203c479c82e1098a4e840b78f17255a025405b9075104502de279887f0d9e4ca47b84095878e10ec04a881e806300c41288421006e10ac000808d078e01145f38bcb026602dc2a491ed103e2084400878b07aa15ac04a913f1df20a342408433099502de2158037078e15248f6881f10020f542b580951a063bc204ac83d098a28548eb4031806e00040468045012a15ac5c6824d08fe3d4421984812422207c41087a50f1644fc1f68587062600c405b830c824b011451c411da7e2187208ac115009a03ec1e38f651ec225e440e811d1ec616fc9918be71df9045607d804d022a023401b83c7000204747b1842104a23d947a6843322ca4844681856b103e2084788878b008e44fc2df8813097a09642e3861d024707ec5b3411f9a063c4208ed3bf022b10ac7b2404d81f6013408a81198006018208bc4270b72131429a4085806e021208ac04d00063a347488113820e03ea088c087277d025601b9164809b03ec0268095021b51cc7b240959d26013600080fb006e0f1c215809500de484440f921f0f2248740268f4c812b10ac07d8037078e0254908881f243e1e4490e804d0856458499640958856043407d8037078e3a3474891ed103e207441088010f160f542b58d031d02093c89f8095009210cc24083ed0b0e0c4c73f90291d09043e6818e80821b03ec9f4847f1dce041e83e890b132503ee07d8f1c8183030408340fb81f638e207fc1d312f103ee07f80031e8a034c07d8f41083e053c3e5897d1e1503fe07f810b80023cf207fc0fb01a6) (ReplayFast.packedGroup 6 0x93410183c7015200fc0848c650242334c0ee846b0042160c0e185590caa2b94067833f1bae374c7a68f331dfa109c19883fd046a339424a8ce080cb016c005804b235a01942a48c2d1e12002c36e81450112088c6328f0d1de2109c49884ac80cb002c8d680510101016e00591ad0215014642b804a809f0534283404b801646b403740418152107c43b402d80f625e2015c7bf17fd00a60f8802c8017002c71c800b01f600ac014804100163a1a014c24316121e4c3c581f720aa00a40be80648083012c005804101f5012e0058f410016034a023c241183a05143f7402b8016000401590010006002c000802b200600ac00580fb2422000441287d7273e3f9a015c02b001638e2016c189044a0bca015c00b005600b47a2800b01f609e48de402d80163d1400580fb04f202bc001827105a622bc7a3802d1d0e10ac10e9149103e21747a1843f0a1e126a016c00b01f6000c7a38279015e00b4169827108663a1c21588af115a08a48a48b5b097a17842f782588057002c7a2800b1e16002c07d80fd004f000c7a34019887a207c008c801078e1192005c00b004e004400c802b26e2390a00cc019011a009c00580111c86013c722804b1c7e107c14b85b5008e433c71940478032009c13c8011009638fc20f808d009e391402380b3235600040368e3a8097009c00580111c86264c2a4881f107a254c8228e368033002c00880271c862b547104011802209e4059801900a2012c9b4803700b6107c9d88f13008e4a6486b404b80220064005804f0096019c9df4051802200640278051009602142a485431ec1012e00080d9009501460088019001600047a682b71e5d00660088279001602cc000804f01ae3db400c805100e63da2028c2790902153c0b88f6f011e0dd200ccf630a9200647b492ab28e6209c74887b701d63cdc9b780f08033000406b8f6d1ec6152421a8037090207dc028844128e64c4440f882510423a44229883d0f4a20043eb878b00322a5c79b80f1167a001c95484c509e60d4c88d405b8f522b54043404b806e1204541857303ee012c2d840519e2a07bc5c68a2500b60562027c02704f202cc027908d004e01ac028842b1c7e307471b406b8016390c028c04f0856002c01b8011242209e440f921f12a6114c059806b00a2107c038814d26a202943678223274901c6027801104f2002c059806b00a2107c2db80370856487c2299211104a1f5c40f8953103a0f1c03880470146088c2eb86cf07664c847fc8079a73e3cd2038c04f002209e400580b300d601449b485b700ea484440e80010c0a0f1c0388ef101824c847894051a6d200dc215921f08a64844410878b103e20044a9805100f23c4400cc047011a052409280bd1632027c025801880f3114c611808d008a052409280bd1632027c02580191e110146908882510c210ac2db940300f215bc01b921f0ce60f1c0288dd31dfa13249a94051a422207c4a983c700a101ae90888210f162074422881f04f201ac8468f6280d700042158079006e487c3398453100202341e3854908aa01140358f010292049405e8b19013e002402582cb0032088c0d1406b9bbe376c7a887a50c0a475c09c85bb0b7a1094419806b1ed245fc05c851c80d7143424084750c6e2eda028c1d518463bd2027c04f1c42009c215803b06fe002c721804f8856002c00893e3277e3a4200bc5551745002e00b80030016391200bc051009e002c01382790166424404584d3029a01ac07391ab044614e400b9245025e207c719832f0f8e470a045c027001638dc3e78e3080a3009c13c804f001602cc84880511a063952028c04f04f202cc848800b085647b440f817b1c65013e001800b1c8a002c710822b004d010613c83f88017002c0088279009e0144059909100810146005800100063d4a020c00104f210ac9088079104a1f5c43084c10115002e0278041002209e4001800b014202cc848843d104a1f5c78b80bf00a1002e027800b00ea000c060404f817601060088279008246f4008809d01fa089c78440418022484441288610fae10ac03c804104f2013c045400b801602da05fc2391e71002e0208011044609e41ac800a816f000c05b8f650082004413c800301663a4c84880bf02d63c5c2a483a514a102fe00882790166000c0208e93212210f441287d700a3000c79c80511e2d02ee02080031d2502de008809d8856484403c88250fae2184045c26323164d02020c011008208a4115800314b61e4440f89791ed601365da92891ee10106008822b00060432015c4291c81009e026802b004e010420f814d0f960322015c02b002202dc07d40438b7208d42b992a28057000400880fb008603dc713802b1cc1010e0088e3701f600440218e21028248743c8881f005625e473d40438082013407c82072311010600880fb0086010471b8e3100060f1c7218e4108524e3a020c0430022013402080011c76023420f806c808703ec0088027009a0104000808b008638ea045c3c70116392c7328f350a86131c2788045029e2f2c79b408b9c62107c022814f0f962f2c7218e41002638ca021c5a5009a0304020c0410006004407d80bb00060464045404181f6004471b8e210082010a045ce231c5e0cc42dc8573046a277c6cb85d4809b00440268e3e80b7163c254404d802203ec05f804d0186)) (q (ReplayFast.packedGroup 6 0x456c60b80d10632453200dc01b002e007c014822f0036005c0128027028600e400f84730051009601c801f0052006c00b8ec70036005c09a806e803f00e400f801b008e005a00fc01b002e010401d80990f26200c3c7880b0f2e1f2402b8011049e080c1e38003005e0094080852308a615ac2b690e30086061c2df8307044200c419980ab004e4654853801f004501762b9803880af006c00b85cf00ab018401c40418036017400b401b808200a48cf8011008602a402b908d004e1b7402a801b00620cbc07292ce80af15ec01c4041a39a04cc0208027015209348cf801100861b740a4803103ba16e411a84c5066215ac02b406fa2de00c2036d1ad004501ae035885520f901ae2b9941280cf4ab4520406583ee019400282f280cb098c0fb828305e61f4c00488a080bf0904144405d8282010a026c3a50dba013202dd2ad00ed016602c934680af0dc442d85d880ab0cc400d40538ae65012028c08d083e0a5a00ac41f002a0412027c5750462361200ac4370029013611e80cc80970d3c08d400180022132023c00120ed010e0008f30807b00046e8403980023cfa018c0011df500be0008f5c805b00047ac402980023c3a013c0011ead00960008dca804700047a54021800238f200bc0011d1500460008f5a801b00047af400b9e4200060108017001a000c2e7800b1e8e00ec0008f6525da481c06b91ad0141000600b800d004202442e7800b0002035c27d800d0006005c01085cf00463c5c00080d71e8e00ec6f38075001646b41f7846101420da49308010804700340018f47007615e4888932510063dac410804c8043008400b800d0006002c02f8e93233e3ca40118f650a92264c835881f104e3ce478b87ed10021edc1d28145256a456c1d581850732037c1e64023802e00342e7800b233e000c794800101ae46b407181ed1e2d008600b80270019005e00b80910856008413c80b127c6000400585051e79008600b8091001600840118029004a51cc0404029805a008e0108017004651cc08f40238042005c2158f4109d63c2a010c0170122002c01080250052005c01d80210856002c8ec800122ca088c78f856b0406008c01740298016008478e8203214e042a010c0170856008401d916923b1008600b800b1e1600e408591ad1e86500402e4017804200c401483c7001a002c01e91ad002e456c9088825103a1f5c0a4807923ee0eca00bc00b007a46b400b80211a06484478882551e2500f60148001242220943eb939f1e5d00c6005802904f202c400085051d1100a6005800d0052467c00b802100063c8c04191ad020d00a60058e8300a2043c0104017804200340148279002e07b4681921107023c2200bc00b0162000474491ad07de3a3c5d48543002d00a60068021005207b4005800d233e02d2014c02100163a0c02885bf078e10ac0068e8124d61ffc40187e7104212f4922854d21923a52010c02900620f140104029806200342e78e871e5a1f3c0148ef7029a03ba018c00d00163c748cf8e86804b015c1f790f4802f005c04740238266036c8b640218002002c98989791ffa46b48064011801a093c00582030006438c0e28587074632ba006c00b0022003413c80010042024405885051ea100860068011001600047a88e911e6e00847b18549028a264c41387b7235a3da421480c726de114c0e68f00804300340088f371d2200847b4854312f2209c3db936f020a3c02010c01100160004945400d80223c9c0128061004a002c008800d1d2202a45c78f51084e01047b18549049a47346f083c700ea3cdc0848c6519a60774780802100aa014c1be84c5027e4d341808f6f00464f7c7b6400d801a0184012400d80223c9c005802500223cdc0188549028a3c5474880a90a0a3d441e18b8d084e49ac401882121a63dbc0068f0101d60524916400d804a00447a884271e2a49ac401882121a63dbc40290750ffe1e8c40387c90a9219f47b68145078e13143f38ab90b6a00f47b4917f263e00341a9834f034500f64fe8261031208b410d40318016004474886531ec500967a280118022439400880250002002c13c809109f63cf2012c025005b042c005942f1e390096085800b235a3c2c008802d1e85006620f84d3009d004600c804b007a004401880430ae625e440f883d12a6009482e8f2320be3c6a012c979103e254c2b9819320ba25e440f800112a6002c78f814f00fe0094795404380223c940218f61008e3cd2021cf3504824f748c9800510a241fc082922106623bfa018c031085215cc008854324be4a94783403180223c949b48f128023002c018836b083e016c21480430a8610e440f80111e65016e79a800b06d6107c7b0854901c100c6018842900b6150c92f8f0880b700c4214805b0a86497c03e8f1080b7194c00540319e6a002c054908d1ec21b740188f12807b012c00c808726e23a0c005803d00a3080c853806e807b012c35f8019010e00f48e0404b8032012c0858f431e5a25e441287d700160aa49d7404b80963c7400580011e7a02a4282404b80163ad402582030002429c764404b80323aac07f8ecc808f152402340198016012c028805b235a020400c936713250066062801880970144025805b00ca002c8d680a9239a04cc126806718ca15240ee856b01ba3cbc08b8ef480cf002c8d691cd0266) (q (ReplayFast.packedGroup 5 0x504010801d006600b42188007004e002c00885b7179229bc8c4814b01ea1cac00c8b290a2e2cda005c007004e134c001802f0002005c0a08021005a46240a5872b166e1c1c864800c8007000c00580168007000c02a400b801600a40218007004e000c008802d020a004a005c00b000e0092005c007004e09348fe40078072007401b8043000e000c00886dd00a6000c11a80108013001c017801d0056005c004800b0021002601780070056005c013801d0a9e10742668039012a42244068022800f00740048017000e002e5508038800f001c0048017005e007401c92371bc5001e008800b000e00b2005c01d0012005ca0f802e801300040174007803a00e400480170066001c0118433090247d40a187931d8e45743c580290ad6012400d800b049e44fc1f685870626007a00dc0070012006c00b4021800a02b200fc03107c2010a004c001000f000c0174001803e181400280110042001c00580b3212200a40f7804304e200041d28b4504122dc2003c01f00220944302802b0842001401085a5007a02340228be70146029c01882e100861314003802900720f1c2df83310d92008c01a802d274210cc21792ad0012048c155812100ce0472004c08d084210cc21793a1255a0944004805b229e07ec2e382d91ac6187201ac431223900269d08433085e4ab48a782d90389001e0158005003e00445f3803100860b840108039006a15e40f9926b00c6056440387ff0012001c3de87a301e500ae00f8011004e026c012c027000a0fe200fc005003e00a40128027083e053c84687cb0165009602186dd000a008403580388027004c018401f8aea00ac002804f004100760028020803708a40324019812622748a340058036002c00f80110086009400e80b1000a009c2ed88510f460062002c01b004a0074058800b003e00440218241007216e482e93dd10a2001483f82210662297c018401d803a00ec00c908d004d006600f80110036002c82e885120fe16e400c80290086090401e85a5028a01644208031005a13641ee403b8036002c021801f0022090400b8141012d007600d800b003e00449ae87aa8033006c00581f1003e00442ba8043074a09049a4805f00321f441b383288033006c005801f0022010c0f8801d002e15d41d282412692013402f86cf0db2009c3e8800d0aaa254c3d287b9007200649a19069033a00c41fd804a804b007c02e8010803f006c0058003005e010c1d2801f00d2005a00fc01f004e010c001802f0036002c8b7885700624d2c016401f8006006c138800b005e098c0218227007e0e940a28109003e00c49a5817700da00b200fc149017a) (ReplayFast.packedGroup 2 0x7200040018016800300040028009000e009c2d28051211a00540d293bd008602cc2a8800b07520032005c0010086001c0048027029e194400a93ab0061000e0008119001100060218003005e00b40008017001600c40a0801d006616fc00789ce8017000c0178001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34487 : (runProg 6 (evenMask 217) (s34487,get4 s34487 0) p34487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7738 u98 98),(R u1 Z3 1)⟩,⟨Z1026,Z4424,Z1026,Z1026⟩,⟨(R u101 Z1890 101),Z5086,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,(R Z6512 u94 94),Z2804,Z2804⟩⟩,⟨⟨Z188,Z3873,Z188,Z188⟩,⟨Z1212,(R Z4564 u36 36),Z1212,Z1212⟩,⟨(R u108 Z2201 108),(R Z5276 u36 36),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2977 121),(R (R Z6887 u7 7) u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4104,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1393 91),Z4706,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2376,Z5493,Z2376,Z2376⟩,⟨(R Z3209 u94 94),(R (R Z7065 u7 7) u71 71),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4258,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1566 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z5851,Z2585,Z2585⟩,⟨Z3331,(R (R Z7343 u94 94) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7775 u104 104),(R u65 Z26 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4458,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R Z5123 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2853,(R (R Z6713 u7 7) u71 71),Z2853,Z2853⟩⟩,⟨⟨Z295,(R Z3982 u8 8),Z295,Z295⟩,⟨Z1241,Z4598,Z1241,Z1241⟩,⟨(R u108 Z2261 108),Z5356,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u52 Z3063 52),Z6926,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z648,Z4142,Z648,Z648⟩,⟨(R u91 Z1425 91),(R Z4754 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,Z5596,Z2411,Z2411⟩,⟨Z3257,(R (R (R Z7110 u7 7) u71 71) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z907,Z4292,Z907,Z907⟩,⟨(R u16 Z1614 16),(R Z4858 u8 8),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2642 u116 116),Z6007,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3439,Z7390,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3747,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1110,(R Z4498 u56 56),Z1110,Z1110⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5152 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),(R (R Z6743 u7 7) u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4016 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4638,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2281 37),(R Z5399 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3138 121),(R Z6983 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4182,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1499 u85 85),(R Z4783 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,Z5735,Z2443,Z2443⟩,⟨Z3283,(R (R (R Z7131 u7 7) u71 71) u98 98),Z3283,Z3283⟩⟩,⟨⟨Z929,(R Z4332 u36 36),Z929,Z929⟩,⟨(R Z1657 u80 80),(R Z4887 u8 8),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6122 u7 7) u71 71),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3512,Z7552,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3824,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1148,Z4532,Z1148,Z1148⟩,⟨(R u108 Z2144 108),(R Z5179 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2945 121),(R Z6830 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4054,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1372 27),Z4670,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2329,Z5445,Z2329,Z2329⟩,⟨Z3180,(R Z7015 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4228,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1516,(R Z4802 u8 8),Z1516,Z1516⟩,⟨(R u121 Z2519 121),(R (R Z5779 u36 36) u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3303,(R (R Z7158 u7 7) u71 71),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z979 91),Z4380,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,Z5057,Z1799,Z1799⟩,⟨Z2783,(R (R Z6160 u7 7) u71 71),Z2783,Z2783⟩,⟨Z3570,(R Z7665 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R (R Z7743 u98 98) u104 104),(R u1 Z10 1)⟩,⟨Z1036,(R Z4432 u36 36),Z1036,Z1036⟩,⟨(R u101 Z1894 101),(R Z5092 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2827 u56 56),(R (R Z6538 u98 98) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z192,Z3880,Z192,Z192⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4572 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2222,Z5315,Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R (R Z6892 u7 7) u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4112,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1397 27),(R Z4714 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,Z5506,Z2380,Z2380⟩,⟨Z3220,(R (R (R Z7084 u7 7) u71 71) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4266,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1580 91),(R Z4842 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2591 u98 98) u116 116),Z5855,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3352,(R Z7351 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,Z7789,(R u65 Z30 65)⟩,⟨(R u21 Z1098 21),Z4466,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1960 37),Z5132,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2857,(R Z6723 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z391,(R Z3990 u8 8),Z391,Z391⟩,⟨Z1245,(R Z4608 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2265 108),(R Z5369 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3094 108),(R Z6948 u94 94),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z665,(R Z4150 u36 36),Z665,Z665⟩,⟨(R u91 Z1429 91),(R Z4760 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,(R Z5659 u56 56),Z2418,Z2418⟩,⟨Z3262,(R (R Z7116 u7 7) u71 71),Z3262,Z3262⟩⟩,⟨⟨Z911,(R Z4300 u56 56),Z911,Z911⟩,⟨(R u16 Z1622 16),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2649 52),(R (R Z6031 u7 7) u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3446,Z7506,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3756,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1114,Z4506,Z1114,Z1114⟩,⟨(R u121 Z2096 121),(R Z5156 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2932 121),Z6765,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4026 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4646,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2294 37),Z5410,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3149 121),(R Z6992 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4190,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1504,(R Z4787 u8 8),Z1504,Z1504⟩,⟨(R u16 Z2450 16),(R Z5748 u56 56),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3291,(R (R (R Z7136 u7 7) u71 71) u98 98),Z3291,Z3291⟩⟩,⟨⟨Z933,Z4346,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4893 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2734 101),(R (R Z6136 u7 7) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3524,(R Z7643 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z172,Z3837,Z172,Z172⟩,⟨Z1181,(R Z4540 u56 56),Z1181,Z1181⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5184,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2949 57),(R Z6842 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4078,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R Z4678 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,Z5457,Z2342,Z2342⟩,⟨Z3184,Z7028,Z3184,Z3184⟩⟩,⟨⟨(R Z776 u71 71),Z4236,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1520,(R (R Z4809 u8 8) u56 56),Z1520,Z1520⟩,⟨Z2537,(R (R Z5785 u36 36) u56 56),Z2537,Z2537⟩,⟨Z3307,(R (R Z7164 u7 7) u71 71),Z3307,Z3307⟩⟩,⟨⟨Z989,Z4398,Z989,Z989⟩,⟨Z1813,Z5070,Z1813,Z1813⟩,⟨Z2792,(R (R Z6166 u7 7) u71 71),Z2792,Z2792⟩,⟨Z3579,(R (R Z7691 u94 94) u98 98),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R Z7757 u98 98),(R u1 Z17 1)⟩,⟨(R Z1040 u116 116),Z4442,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1898 101),Z5097,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2834,(R Z6561 u98 98),Z2834,Z2834⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1233,(R Z4580 u36 36),Z1233,Z1233⟩,⟨(R u108 Z2253 108),Z5321,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6898 u7 7) u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,Z4120,Z621,Z621⟩,⟨(R u27 Z1401 27),Z4722,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R Z5538 u56 56),Z2388,Z2388⟩,⟨Z3237,(R (R Z7089 u7 7) u71 71),Z3237,Z3237⟩⟩,⟨⟨(R Z878 u85 85),(R Z4276 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1590 91),(R Z4847 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2595 52),(R Z5869 u56 56),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3373,(R Z7357 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7809 u104 104),(R u65 Z34 65)⟩,⟨(R u21 Z1102 21),(R Z4476 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1972 37),(R Z5138 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2894,(R (R Z6732 u7 7) u71 71),Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z3996 u8 8),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨Z1249,Z4622,Z1249,Z1249⟩,⟨(R u108 Z2269 108),(R Z5377 u36 36),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3106 57),Z6957,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z670,Z4166,Z670,Z670⟩,⟨(R u21 Z1455 21),(R (R Z4764 u8 8) u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2431,Z5688,Z2431,Z2431⟩,⟨Z3267,(R (R (R (R Z7120 u7 7) u71 71) u94 94) u104 104),Z3267,Z3267⟩⟩,⟨⟨Z920,Z4308,Z920,Z920⟩,⟨(R u16 Z1626 16),(R Z4869 u8 8),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6068,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3467,(R Z7516 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1137,(R Z4514 u36 36),Z1137,Z1137⟩,⟨Z2112,Z5166,Z2112,Z2112⟩,⟨(R u121 Z2936 121),(R Z6796 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4036 u8 8) u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1330 u10 10),Z4654,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2310 101),Z5424,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3160,(R Z7001 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4206,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1508,(R Z4793 u8 8),Z1508,Z1508⟩,⟨Z2464,(R Z5767 u36 36),Z2464,Z2464⟩,⟨Z3295,(R (R Z7142 u7 7) u71 71),Z3295,Z3295⟩⟩,⟨⟨(R u27 Z941 27),(R Z4356 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z4899 u8 8) u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2771,(R (R (R Z6140 u7 7) u71 71) u104 104),Z2771,Z2771⟩,⟨Z3546,(R Z7649 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,⟨(R (R Z1197 u71 71) u85 85),Z4548,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2181,(R Z5204 u56 56),Z2181,Z2181⟩,⟨(R u57 Z2953 57),Z6854,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z4686,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2351 u38 38),Z5462,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3195,(R (R Z7054 u7 7) u71 71),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z783 16),Z4242,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1526,(R Z4815 u8 8),Z1526,Z1526⟩,⟨Z2548,(R Z5819 u56 56),Z2548,Z2548⟩,⟨Z3311,(R (R Z7172 u7 7) u71 71),Z3311,Z3311⟩⟩,⟨⟨(R u52 Z1002 52),(R Z4406 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5078 u36 36),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2796,(R Z6254 u98 98),Z2796,Z2796⟩,⟨Z3603,(R Z7699 u94 94),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7766 u98 98),(R u65 Z22 65)⟩,⟨(R u21 Z1057 21),Z4450,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1903 101),(R Z5105 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2841,(R Z6572 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z3976 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1237,(R Z4587 u36 36),Z1237,Z1237⟩,⟨(R u108 Z2257 108),Z5333,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6921 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4130,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1421 91),Z4730,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R Z5568 u56 56),Z2401,Z2401⟩,⟨Z3246,(R (R Z7094 u7 7) u71 71),Z3246,Z3246⟩⟩,⟨⟨Z898,Z4284,Z898,Z898⟩,⟨(R u91 Z1597 91),(R Z4854 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2604 52),Z5974,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3380,(R Z7372 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,Z7835,(R u1 Z41 1)⟩,⟨Z1106,Z4490,Z1106,Z1106⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5147,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),(R (R (R Z6738 u7 7) u71 71) u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4006 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1253,Z4630,Z1253,Z1253⟩,⟨(R u108 Z2274 108),(R Z5381 u36 36),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3118 57),(R Z6974 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4174 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z4776 u8 8),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2435,(R Z5710 u36 36),Z2435,Z2435⟩,⟨Z3274,(R (R (R Z7126 u7 7) u71 71) u94 94),Z3274,Z3274⟩⟩,⟨⟨Z924,Z4324,Z924,Z924⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z4882 u8 8),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6090,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3489,(R Z7528 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u85 85),Z4524,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2138 u44 44),(R Z5174 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2941 121),(R Z6819 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4044 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1353 74),Z4662,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2317 101),(R Z5433 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,Z7008,Z3173,Z3173⟩⟩,⟨⟨(R Z750 u7 7),(R Z4216 u36 36),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1512,(R Z4797 u8 8),Z1512,Z1512⟩,⟨Z2488,(R Z5774 u36 36),Z2488,Z2488⟩,⟨Z3299,(R (R (R Z7147 u7 7) u71 71) u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u91 Z967 91),Z4364,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1786 u36 36),(R Z4903 u8 8),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2778 u38 38),(R (R Z6150 u7 7) u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3563,Z7655,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,⟨Z1201,(R Z4556 u36 36),Z1201,Z1201⟩,⟨(R Z2194 u44 44),Z5257,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2973 121),Z6873,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z560,Z4096,Z560,Z560⟩,⟨(R u91 Z1389 91),(R Z4696 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z5470 u36 36),Z2367,Z2367⟩,⟨Z3205,(R (R Z7059 u7 7) u71 71),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z790 16),Z4250,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1559 27),(R Z4826 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2557 52),(R Z5847 u56 56),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3315,Z7315,Z3315,Z3315⟩⟩,⟨⟨Z1010,Z4414,Z1010,Z1010⟩,⟨(R u37 Z1883 37),Z5082,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2800,Z6380,Z2800,Z2800⟩,⟨Z3616,(R Z7731 u94 94),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7739 u98 98),(R u1 Z5 1)⟩,⟨Z1027,Z4426,Z1027,Z1027⟩,⟨(R u101 Z1891 101),Z5089,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,(R Z6533 u98 98),Z2805,Z2805⟩⟩,⟨⟨Z189,Z3874,Z189,Z189⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4566 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2203 108),(R Z5307 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),(R (R Z6889 u7 7) u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4106 u56 56),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨Z2377,Z5494,Z2377,Z2377⟩,⟨(R Z3210 u94 94),(R (R Z7066 u7 7) u71 71),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4260,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1570 27),(R Z4836 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2588 u98 98) u116 116),Z5852,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3337,(R Z7347 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,Z7782,(R u65 Z27 65)⟩,⟨Z1095,Z4460,Z1095,Z1095⟩,⟨(R (R Z1957 u98 98) u104 104),Z5127,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2854,Z6715,Z2854,Z2854⟩⟩,⟨⟨Z296,(R Z3984 u8 8),Z296,Z296⟩,⟨Z1242,Z4600,Z1242,Z1242⟩,⟨(R u108 Z2262 108),(R Z5359 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u52 Z3070 52),Z6927,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z654,Z4144,Z654,Z654⟩,⟨(R u91 Z1426 91),(R Z4755 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R Z5604 u56 56),Z2414,Z2414⟩,⟨Z3258,(R (R Z7112 u7 7) u71 71),Z3258,Z3258⟩⟩,⟨⟨Z908,Z4294,Z908,Z908⟩,⟨(R u16 Z1616 16),(R (R Z4861 u8 8) u36 36),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2644 u116 116),Z6023,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3441,(R Z7502 u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,(R Z4500 u56 56),Z1111,Z1111⟩,⟨(R u57 Z2067 57),(R (R Z5153 u36 36) u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),(R (R Z6745 u7 7) u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4020 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4640,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2284 37),Z5401,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3142 121),(R Z6986 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4184,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1501,(R Z4784 u8 8),Z1501,Z1501⟩,⟨(R u16 Z2444 16),Z5736,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R Z3288 u56 56),(R (R (R Z7132 u7 7) u71 71) u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z930,Z4336,Z930,Z930⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z4888 u8 8),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z6126 u7 7) u71 71) u94 94),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3515,Z7556,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3830,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1152 21),Z4534,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z5180,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2946,(R Z6833 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u27 Z531 27),Z4058,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z4672,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2335,Z5451,Z2335,Z2335⟩,⟨Z3181,Z7022,Z3181,Z3181⟩⟩,⟨⟨(R Z773 u80 80),Z4230,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1517,(R (R Z4803 u8 8) u36 36),Z1517,Z1517⟩,⟨(R u121 Z2525 121),(R Z5780 u36 36),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3304,(R (R Z7160 u7 7) u71 71),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z980 91),(R Z4384 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1800,Z5065,Z1800,Z1800⟩,⟨Z2784,(R (R Z6162 u7 7) u71 71),Z2784,Z2784⟩,⟨Z3572,Z7673,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R (R Z7747 u98 98) u104 104),(R u1 Z11 1)⟩,⟨(R Z1037 u116 116),Z4434,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1895 101),Z5093,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2829 u56 56),(R Z6545 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z193,Z3881,Z193,Z193⟩,⟨Z1228,(R (R Z4574 u36 36) u56 56),Z1228,Z1228⟩,⟨(R u108 Z2250 108),Z5316,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2982 121),(R (R (R Z6893 u7 7) u71 71) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4114,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1398 27),(R Z4716 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,Z5507,Z2381,Z2381⟩,⟨Z3232,(R (R (R Z7085 u7 7) u71 71) u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u65 Z859 65),Z4270,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),(R Z4843 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u98 98),Z5856,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3353,(R Z7353 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7790,(R u65 Z31 65)⟩,⟨(R u21 Z1099 21),Z4468,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1961 37),Z5133,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,Z6725,Z2858,Z2858⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z3992 u8 8),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1246,Z4610,Z1246,Z1246⟩,⟨(R u108 Z2266 108),(R Z5373 u36 36),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3097 108),(R Z6949 u98 98),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z666,(R Z4152 u36 36),Z666,Z666⟩,⟨(R u91 Z1430 91),(R Z4761 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z5661,Z2427,Z2427⟩,⟨Z3263,(R (R Z7117 u7 7) u71 71),Z3263,Z3263⟩⟩,⟨⟨Z913,Z4302,Z913,Z913⟩,⟨(R u16 Z1623 16),(R (R Z4865 u8 8) u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2651 52),(R (R Z6032 u7 7) u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3447,Z7507,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1115,Z4508,Z1115,Z1115⟩,⟨(R u121 Z2102 121),Z5159,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),(R Z6768 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4028 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1307,Z4648,Z1307,Z1307⟩,⟨(R u37 Z2296 37),Z5411,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3150 121),(R (R Z6993 u98 98) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4192,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1505,(R Z4788 u8 8),Z1505,Z1505⟩,⟨(R u16 Z2451 16),(R Z5749 u56 56),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3292,(R (R (R Z7137 u7 7) u71 71) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z934,Z4348,Z934,Z934⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4894 u8 8) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),(R (R (R Z6137 u7 7) u71 71) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3525,(R (R Z7644 u98 98) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z173,Z3840,Z173,Z173⟩,⟨Z1183,Z4542,Z1183,Z1183⟩,⟨(R u108 (R u74 Z2159 74) 108),Z5185,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2950 57),(R Z6843 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4080,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),(R Z4680 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,Z5459,Z2345,Z2345⟩,⟨Z3186,Z7029,Z3186,Z3186⟩⟩,⟨⟨(R u16 Z778 16),(R Z4238 u56 56),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1521,(R Z4810 u8 8),Z1521,Z1521⟩,⟨Z2541,(R Z5786 u36 36),Z2541,Z2541⟩,⟨Z3308,(R (R Z7165 u7 7) u71 71),Z3308,Z3308⟩⟩,⟨⟨(R u52 Z996 52),Z4400,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1814,Z5072,Z1814,Z1814⟩,⟨Z2793,(R (R Z6168 u7 7) u71 71),Z2793,Z2793⟩,⟨Z3589,(R (R Z7694 u94 94) u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R Z7758 u98 98),(R u65 Z19 65)⟩,⟨(R Z1041 u116 116),Z4444,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1899 101),Z5099,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2837,(R Z6562 u98 98),Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3888,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1234,(R Z4582 u36 36),Z1234,Z1234⟩,⟨(R u108 Z2254 108),Z5322,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6899 u7 7) u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z628,Z4124,Z628,Z628⟩,⟨(R u27 Z1402 27),Z4724,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R Z5544 u36 36),Z2389,Z2389⟩,⟨Z3239,(R (R Z7090 u7 7) u71 71),Z3239,Z3239⟩⟩,⟨⟨Z883,Z4278,Z883,Z883⟩,⟨(R u91 Z1591 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2597 52),(R Z5870 u56 56),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3375,(R Z7361 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7810 u104 104),(R u1 Z36 1)⟩,⟨(R u21 Z1103 21),Z4484,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1995 101),Z5142,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2900,(R (R Z6734 u7 7) u71 71),Z2900,Z2900⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R Z4000 u8 8),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨Z1250,Z4624,Z1250,Z1250⟩,⟨(R u108 Z2270 108),(R (R Z5378 u36 36) u56 56),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3110 57),Z6958,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z671,Z4168,Z671,Z671⟩,⟨(R u21 Z1456 21),(R Z4765 u8 8),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2432,Z5693,Z2432,Z2432⟩,⟨Z3268,(R (R (R Z7122 u7 7) u71 71) u94 94),Z3268,Z3268⟩⟩,⟨⟨Z921,Z4310,Z921,Z921⟩,⟨Z1628,(R Z4874 u8 8),Z1628,Z1628⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z6070 u104 104),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3470,(R Z7519 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R Z4516 u36 36),Z1140,Z1140⟩,⟨Z2117,Z5169,Z2117,Z2117⟩,⟨(R u121 Z2938 121),(R Z6798 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4038 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1331 u10 10),Z4656,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2311 101),(R Z5427 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3168,Z7003,Z3168,Z3168⟩⟩,⟨⟨Z724,Z4210,Z724,Z724⟩,⟨Z1509,(R Z4794 u8 8),Z1509,Z1509⟩,⟨(R u108 Z2467 108),(R (R Z5770 u36 36) u56 56),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3296,(R (R Z7143 u7 7) u71 71),Z3296,Z3296⟩⟩,⟨⟨(R u27 Z945 27),Z4358,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z4900 u8 8) u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6145 u7 7) u71 71),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3547,(R Z7650 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z177,Z3859,Z177,Z177⟩,⟨(R (R Z1198 u71 71) u85 85),Z4550,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2188,Z5214,Z2188,Z2188⟩,⟨(R u57 Z2954 57),Z6869,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4090,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z4688,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2353 u38 38),Z5463,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3196,(R (R Z7056 u7 7) u71 71),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z784 16),Z4244,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1553,(R Z4819 u8 8),Z1553,Z1553⟩,⟨(R u52 Z2553 52),Z5829,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3312,Z7308,Z3312,Z3312⟩⟩,⟨⟨(R u52 Z1005 52),(R Z4408 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1879 37),Z5079,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,Z6282,Z2797,Z2797⟩,⟨Z3613,(R Z7702 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7770 u104 104),(R u65 Z23 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4452,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z5109,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2842,Z6580,Z2842,Z2842⟩⟩,⟨⟨Z287,(R Z3978 u8 8),Z287,Z287⟩,⟨Z1238,(R Z4588 u36 36),Z1238,Z1238⟩,⟨(R u108 Z2258 108),(R Z5336 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6922 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4132,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1422 91),Z4732,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,(R Z5583 u56 56),Z2403,Z2403⟩,⟨Z3247,(R (R (R Z7107 u7 7) u71 71) u94 94),Z3247,Z3247⟩⟩,⟨⟨Z901,Z4286,Z901,Z901⟩,⟨(R u91 Z1598 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2632,(R Z5986 u94 94),Z2632,Z2632⟩,⟨Z3432,(R Z7375 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,Z7836,(R u1 Z42 1)⟩,⟨Z1107,Z4492,Z1107,Z1107⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5148 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z6739 u7 7) u71 71),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4008 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1254,Z4632,Z1254,Z1254⟩,⟨(R u108 Z2275 108),Z5383,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3132 121),Z6976,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z679,(R Z4176 u56 56),Z679,Z679⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z4777 u8 8),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2437,(R (R Z5713 u36 36) u56 56),Z2437,Z2437⟩,⟨Z3276,(R (R (R Z7127 u7 7) u71 71) u94 94),Z3276,Z3276⟩⟩,⟨⟨Z925,Z4326,Z925,Z925⟩,⟨(R Z1654 u94 94),(R Z4883 u8 8),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 Z2712 37),(R (R Z6105 u7 7) u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3491,(R Z7529 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4526,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2140 u10 10) u44 44),Z5175,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2942 121),(R Z6821 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4046 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1355 u94 94),Z4664,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2320 101),Z5441,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,(R Z7010 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z763,Z4222,Z763,Z763⟩,⟨Z1513,(R Z4799 u8 8),Z1513,Z1513⟩,⟨(R u57 Z2490 57),(R (R Z5775 u36 36) u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3300,(R (R (R Z7149 u7 7) u71 71) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z970 91),Z4366,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1787 u36 36),(R Z4948 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6157 u7 7) u71 71),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3564,Z7657,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z185,Z3864,Z185,Z185⟩,⟨Z1202,(R Z4558 u36 36),Z1202,Z1202⟩,⟨(R Z2195 u44 44),Z5261,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2974 121),Z6876,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,⟨(R u91 Z1390 91),Z4700,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,Z5481,Z2368,Z2368⟩,⟨(R Z3206 u94 94),(R (R (R Z7060 u7 7) u71 71) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u16 Z793 16),Z4252,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1560 27),(R Z4827 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2560,(R Z5848 u56 56),Z2560,Z2560⟩,⟨Z3316,(R Z7333 u98 98),Z3316,Z3316⟩⟩,⟨⟨Z1016,Z4416,Z1016,Z1016⟩,⟨(R u37 Z1885 37),Z5083,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,Z6384,Z2801,Z2801⟩,⟨Z3619,(R (R Z7733 u98 98) u104 104),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R Z7740 u98 98),(R u1 Z6 1)⟩,⟨Z1029,Z4428,Z1029,Z1029⟩,⟨(R u101 Z1892 101),Z5090,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R Z6534 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z190,Z3875,Z190,Z190⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4568 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2205 108),(R Z5309 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2979 121),(R (R (R Z6890 u7 7) u71 71) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4108 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1395 27),(R Z4710 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,Z5496,Z2378,Z2378⟩,⟨Z3211,(R (R Z7067 u7 7) u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4262,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1571 27),(R Z4838 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u116 116),(R Z5853 u56 56),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3339,(R Z7348 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,Z7786,(R u65 Z28 65)⟩,⟨(R u21 Z1096 21),Z4462,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1958,(R Z5128 u36 36),Z1958,Z1958⟩,⟨Z2855,(R Z6720 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z297,(R Z3986 u8 8),Z297,Z297⟩,⟨Z1243,Z4602,Z1243,Z1243⟩,⟨(R u108 Z2263 108),Z5361,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3075 u44 44),Z6929,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,⟨(R u91 Z1427 91),(R Z4756 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2416,Z5606,Z2416,Z2416⟩,⟨Z3259,(R (R Z7113 u7 7) u71 71),Z3259,Z3259⟩⟩,⟨⟨Z909,Z4296,Z909,Z909⟩,⟨(R u16 Z1620 16),(R (R Z4862 u8 8) u36 36),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2645 u116 116),(R (R Z6029 u7 7) u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3443,Z7503,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3750,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1112,Z4502,Z1112,Z1112⟩,⟨(R u57 Z2070 57),(R Z5154 u36 36),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2930 121),(R (R Z6746 u7 7) u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4022 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4642,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),(R Z5404 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3143 121),(R Z6990 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4186,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1502,(R Z4785 u8 8),Z1502,Z1502⟩,⟨(R u16 Z2445 16),Z5737,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R Z3289 u56 56),(R (R (R Z7134 u7 7) u71 71) u98 98),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z931,Z4340,Z931,Z931⟩,⟨Z1659,(R (R Z4890 u8 8) u56 56),Z1659,Z1659⟩,⟨(R u101 Z2729 101),(R (R (R Z6130 u7 7) u71 71) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3517,Z7565,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3833,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1163 21),Z4536,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u74 Z2150 74),Z5181,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2947 57),(R Z6837 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z532 27),Z4060,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1378 91),Z4674,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2336,Z5452,Z2336,Z2336⟩,⟨Z3182,Z7024,Z3182,Z3182⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4232,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1518,(R Z4806 u8 8),Z1518,Z1518⟩,⟨(R u121 Z2529 121),(R Z5782 u36 36),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3305,(R (R Z7161 u7 7) u71 71),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z982 91),Z4394,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1801,Z5066,Z1801,Z1801⟩,⟨Z2790,(R (R Z6163 u7 7) u71 71),Z2790,Z2790⟩,⟨Z3574,Z7680,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7754 u98 98),(R u1 Z15 1)⟩,⟨(R Z1038 u116 116),Z4436,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1896 101),Z5095,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2830 u56 56),(R Z6546 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3882,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1229,(R (R Z4576 u36 36) u56 56),Z1229,Z1229⟩,⟨(R u108 Z2251 108),(R Z5317 u36 36),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2998,(R (R Z6895 u7 7) u71 71),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z611 108),Z4116,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1399 27),(R Z4718 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z5508,Z2382,Z2382⟩,⟨Z3233,(R (R Z7086 u7 7) u71 71),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z866 65),Z4272,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5857 u56 56),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3359,(R (R Z7354 u98 98) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7803 u104 104),(R u65 Z32 65)⟩,⟨(R u21 Z1100 21),Z4470,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1969 37),Z5135,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2887,Z6726,Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R Z3994 u8 8),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨Z1247,Z4612,Z1247,Z1247⟩,⟨(R u108 Z2267 108),(R Z5375 u36 36),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3100 u116 116),(R Z6951 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z668,Z4160,Z668,Z668⟩,⟨Z1446,(R Z4762 u8 8),Z1446,Z1446⟩,⟨Z2429,(R (R Z5668 u36 36) u56 56),Z2429,Z2429⟩,⟨Z3264,(R (R (R (R Z7118 u7 7) u71 71) u94 94) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z914,Z4304,Z914,Z914⟩,⟨Z1624,(R (R Z4866 u8 8) u36 36),Z1624,Z1624⟩,⟨(R u52 Z2656 52),(R Z6058 u94 94),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3449,(R (R Z7512 u94 94) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z4510,Z1133,Z1133⟩,⟨(R u121 Z2106 121),Z5162,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z6794,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4032 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1328 u10 10),Z4650,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2304 101),(R Z5412 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,(R Z6996 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z706,Z4196,Z706,Z706⟩,⟨Z1506,(R (R Z4789 u8 8) u36 36),Z1506,Z1506⟩,⟨(R u16 Z2455 16),(R Z5758 u36 36),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3293,(R (R Z7139 u7 7) u71 71),Z3293,Z3293⟩⟩,⟨⟨Z935,Z4352,Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4895 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),(R (R (R Z6138 u7 7) u71 71) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3539,(R Z7646 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z174,Z3841,Z174,Z174⟩,⟨(R (R Z1195 u71 71) u85 85),Z4544,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u74 Z2162 74),(R Z5187 u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2951 57),(R Z6847 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4082 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z4682,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2348,(R Z5460 u56 56),Z2348,Z2348⟩,⟨Z3187,Z7034,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z780 16),(R Z4239 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1522,(R Z4811 u8 8),Z1522,Z1522⟩,⟨(R u52 Z2544 52),(R Z5787 u36 36),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3309,(R (R Z7170 u7 7) u71 71),Z3309,Z3309⟩⟩,⟨⟨(R u52 Z999 52),Z4402,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1817,Z5073,Z1817,Z1817⟩,⟨Z2794,Z6238,Z2794,Z2794⟩,⟨Z3599,(R (R Z7695 u94 94) u98 98),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7761 u98 98),(R u65 Z20 65)⟩,⟨(R u21 Z1044 21),Z4446,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),Z5100,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2839,(R Z6564 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3891,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1235,(R Z4584 u36 36),Z1235,Z1235⟩,⟨(R u108 Z2255 108),(R Z5323 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6900 u7 7) u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4126,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1403 27),Z4726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R Z5548 u36 36),Z2392,Z2392⟩,⟨Z3240,(R (R Z7092 u7 7) u71 71),Z3240,Z3240⟩⟩,⟨⟨Z894,Z4280,Z894,Z894⟩,⟨(R u91 Z1592 91),(R Z4852 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2600 52),(R Z5871 u56 56),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3376,(R Z7362 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7811 u104 104),(R u1 Z38 1)⟩,⟨(R u21 Z1104 21),Z4486,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1996 101),(R Z5144 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6736 u7 7) u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4002 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1251,Z4626,Z1251,Z1251⟩,⟨(R u108 Z2271 108),(R Z5379 u36 36),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3111 57),(R Z6972 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4170,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1470,(R Z4766 u8 8),Z1470,Z1470⟩,⟨Z2433,Z5696,Z2433,Z2433⟩,⟨Z3270,(R (R (R Z7123 u7 7) u71 71) u94 94),Z3270,Z3270⟩⟩,⟨⟨Z922,Z4312,Z922,Z922⟩,⟨Z1641,(R Z4876 u8 8),Z1641,Z1641⟩,⟨Z2700,Z6080,Z2700,Z2700⟩,⟨Z3472,(R Z7520 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4520,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2122,Z5171,Z2122,Z2122⟩,⟨(R u121 Z2939 121),Z6800,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4040 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1347 74),(R Z4658 u56 56),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2313 101),Z5431,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3169,Z7004,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z728 16),Z4212,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1510,(R (R Z4795 u8 8) u56 56),Z1510,Z1510⟩,⟨(R u108 Z2473 108),(R Z5771 u36 36),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3297,(R (R Z7144 u7 7) u71 71),Z3297,Z3297⟩⟩,⟨⟨(R u27 Z954 27),Z4360,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4901 u8 8),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6146 u7 7) u71 71),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3548,(R Z7652 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z180,Z3860,Z180,Z180⟩,⟨(R Z1199 u71 71),Z4552,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2191 u44 44),Z5215,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2955 57),Z6871,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4092,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z4690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),(R Z5466 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3198,(R (R (R Z7057 u7 7) u71 71) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z787 16),Z4246,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1554 27),(R (R Z4822 u8 8) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2554 52),(R Z5843 u56 56),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3313,(R Z7309 u94 94),Z3313,Z3313⟩⟩,⟨⟨(R u52 Z1007 52),Z4410,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1880 37),Z5080,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2798,(R Z6358 u94 94),Z2798,Z2798⟩,⟨Z3614,(R Z7703 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z7771 u104 104),(R u65 Z24 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4454 u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1939 101),Z5115,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2843,Z6584,Z2843,Z2843⟩⟩,⟨⟨Z289,(R Z3979 u8 8),Z289,Z289⟩,⟨Z1239,Z4592,Z1239,Z1239⟩,⟨(R u108 Z2259 108),(R Z5348 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6923,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,⟨(R u91 Z1423 91),(R Z4752 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z5587,Z2404,Z2404⟩,⟨Z3251,(R (R (R Z7108 u7 7) u71 71) u98 98),Z3251,Z3251⟩⟩,⟨⟨Z905,Z4288,Z905,Z905⟩,⟨Z1603,(R Z4856 u8 8),Z1603,Z1603⟩,⟨Z2639,(R Z5998 u104 104),Z2639,Z2639⟩,⟨Z3433,Z7383,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3743,Z7841,(R u1 Z45 1)⟩,⟨Z1108,Z4494,Z1108,Z1108⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5150 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R (R Z6740 u7 7) u71 71) u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4010 u8 8) u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4634 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R Z5386 u56 56),Z2276,Z2276⟩,⟨(R u121 Z3136 121),Z6977,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z680,Z4178,Z680,Z680⟩,⟨(R Z1496 u94 94),(R Z4778 u8 8),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2438,(R Z5716 u36 36),Z2438,Z2438⟩,⟨Z3277,(R (R (R Z7128 u7 7) u71 71) u98 98),Z3277,Z3277⟩⟩,⟨⟨Z926,Z4328,Z926,Z926⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z4885 u8 8) u56 56),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u37 Z2714 37),(R (R Z6106 u7 7) u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3495,Z7538,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3820,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4528,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5177,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2943 121),Z6823,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z512,(R Z4048 u8 8),Z512,Z512⟩,⟨(R u27 Z1363 27),Z4666,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2322 101),Z5443,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,(R Z7011 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z766,Z4224,Z766,Z766⟩,⟨Z1514,(R Z4800 u8 8),Z1514,Z1514⟩,⟨(R u57 Z2493 57),(R Z5776 u36 36),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3301,(R (R (R Z7150 u7 7) u71 71) u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z971 91),Z4368,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1788 u36 36),(R Z4975 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2780,(R (R Z6158 u7 7) u71 71),Z2780,Z2780⟩,⟨Z3568,Z7658,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,⟨Z1203,(R Z4560 u36 36),Z1203,Z1203⟩,⟨(R u108 Z2197 108),(R Z5264 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),Z6877,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4100,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1391 91),Z4702,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,Z5487,Z2371,Z2371⟩,⟨(R Z3207 u94 94),(R (R Z7062 u7 7) u71 71),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 Z796 16),Z4254,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1564 27),(R (R Z4828 u8 8) u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2566,(R Z5849 u56 56),Z2566,Z2566⟩,⟨Z3322,(R Z7335 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z1018,Z4418,Z1018,Z1018⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5084 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2802,(R (R Z6494 u94 94) u98 98),Z2802,Z2802⟩,⟨Z3620,(R Z7735 u98 98),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R (R Z7742 u98 98) u104 104),(R u1 Z9 1)⟩,⟨Z1032,(R Z4430 u36 36),Z1032,Z1032⟩,⟨(R u101 Z1893 101),Z5091,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2824,(R Z6536 u98 98),Z2824,Z2824⟩⟩,⟨⟨Z191,Z3879,Z191,Z191⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4570 u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2214,Z5312,Z2214,Z2214⟩,⟨(R u121 Z2980 121),(R (R (R Z6891 u7 7) u71 71) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4110,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1396 27),(R Z4712 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,(R Z5505 u56 56),Z2379,Z2379⟩,⟨Z3219,(R (R Z7083 u7 7) u71 71),Z3219,Z3219⟩⟩,⟨⟨Z830,Z4264,Z830,Z830⟩,⟨(R u27 Z1572 27),(R (R Z4839 u8 8) u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2590 u98 98) u116 116),Z5854,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3341,(R Z7350 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7788,(R u65 Z29 65)⟩,⟨(R u21 Z1097 21),Z4464,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1959 37),Z5131,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2856,Z6722,Z2856,Z2856⟩⟩,⟨⟨Z298,(R Z3988 u8 8),Z298,Z298⟩,⟨Z1244,Z4604,Z1244,Z1244⟩,⟨(R u108 Z2264 108),Z5366,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3090 108),Z6930,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z660,Z4148,Z660,Z660⟩,⟨(R u91 Z1428 91),(R Z4757 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2417,(R Z5616 u36 36),Z2417,Z2417⟩,⟨Z3260,(R (R Z7115 u7 7) u71 71),Z3260,Z3260⟩⟩,⟨⟨Z910,(R Z4298 u56 56),Z910,Z910⟩,⟨Z1621,(R (R Z4863 u8 8) u36 36),Z1621,Z1621⟩,⟨Z2646,(R (R Z6030 u7 7) u71 71),Z2646,Z2646⟩,⟨Z3445,(R Z7504 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,Z4504,Z1113,Z1113⟩,⟨(R u121 Z2093 121),(R Z5155 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2931 121),(R (R Z6747 u7 7) u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4024 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4644,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),(R Z5408 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),(R Z6991 u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z691,Z4188,Z691,Z691⟩,⟨Z1503,(R Z4786 u8 8),Z1503,Z1503⟩,⟨Z2449,(R Z5747 u56 56),Z2449,Z2449⟩,⟨(R Z3290 u56 56),(R (R (R Z7135 u7 7) u71 71) u98 98),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z932,Z4342,Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4891 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z6134 u7 7) u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3519,(R (R Z7633 u94 94) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3835,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1173 u7 7),(R Z4538 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u108 Z2155 108),(R Z5183 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2948 57),(R Z6839 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4062,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z4676,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,(R Z5454 u36 36),Z2341,Z2341⟩,⟨Z3183,Z7025,Z3183,Z3183⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4234,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1519,(R Z4807 u8 8),Z1519,Z1519⟩,⟨(R u121 Z2532 121),(R (R Z5783 u36 36) u56 56),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3306,(R (R Z7162 u7 7) u71 71),Z3306,Z3306⟩⟩,⟨⟨Z985,Z4396,Z985,Z985⟩,⟨Z1812,Z5067,Z1812,Z1812⟩,⟨Z2791,(R (R Z6164 u7 7) u71 71),Z2791,Z2791⟩,⟨Z3578,(R (R Z7688 u94 94) u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R Z7756 u98 98),(R u1 Z16 1)⟩,⟨(R Z1039 u116 116),Z4440,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1897 101),Z5096,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2833,(R Z6552 u98 98),Z2833,Z2833⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3883,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1232,(R Z4578 u36 36),Z1232,Z1232⟩,⟨(R u108 Z2252 108),Z5320,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6896 u7 7) u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,Z4118,Z618,Z618⟩,⟨(R u27 Z1400 27),(R Z4720 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2385,Z5535,Z2385,Z2385⟩,⟨Z3234,(R (R (R Z7087 u7 7) u71 71) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z872 65),(R Z4274 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1586 91),(R Z4846 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R Z5863 u56 56),Z2594,Z2594⟩,⟨Z3372,(R Z7356 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,(R Z7807 u104 104),(R u65 Z33 65)⟩,⟨(R u21 Z1101 21),Z4472,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1970 37),Z5137,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2889,Z6728,Z2889,Z2889⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z3995 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1248,Z4616,Z1248,Z1248⟩,⟨(R u108 Z2268 108),(R Z5376 u36 36),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3105,Z6956,Z3105,Z3105⟩⟩,⟨⟨Z669,Z4164,Z669,Z669⟩,⟨Z1447,(R Z4763 u8 8),Z1447,Z1447⟩,⟨Z2430,(R Z5671 u36 36),Z2430,Z2430⟩,⟨Z3265,(R (R (R Z7119 u7 7) u71 71) u94 94),Z3265,Z3265⟩⟩,⟨⟨Z918,Z4306,Z918,Z918⟩,⟨(R u16 Z1625 16),(R (R Z4867 u8 8) u36 36),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2662 52),(R Z6060 u94 94),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3465,(R Z7513 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,Z4512,Z1134,Z1134⟩,⟨(R u121 Z2109 121),Z5165,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),(R Z6795 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4034 u8 8) u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1329,Z4652,Z1329,Z1329⟩,⟨(R u101 Z2307 101),(R Z5413 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,(R Z6998 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z715 74),Z4204,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1507,(R Z4792 u8 8),Z1507,Z1507⟩,⟨(R u108 Z2462 108),(R Z5760 u36 36),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3294,(R (R Z7140 u7 7) u71 71),Z3294,Z3294⟩⟩,⟨⟨Z936,(R Z4354 u56 56),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4898 u8 8) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,(R (R (R Z6139 u7 7) u71 71) u104 104),Z2753,Z2753⟩,⟨Z3545,(R Z7647 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,⟨(R Z1196 u85 85),Z4546,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,Z5190,Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z6851,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4084 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z4684,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2350 u38 38),Z5461,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3192,Z7035,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z781 16),(R Z4240 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1524,(R Z4812 u8 8),Z1524,Z1524⟩,⟨Z2547,(R Z5788 u36 36),Z2547,Z2547⟩,⟨Z3310,(R (R Z7171 u7 7) u71 71),Z3310,Z3310⟩⟩,⟨⟨Z1001,Z4404,Z1001,Z1001⟩,⟨(R u108 Z1853 108),Z5076,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2795,(R Z6250 u94 94),Z2795,Z2795⟩,⟨Z3602,(R (R Z7696 u94 94) u98 98),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R Z7762 u98 98),(R u65 Z21 65)⟩,⟨(R u21 Z1046 21),Z4448,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1902 101),Z5104,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2840,(R Z6570 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z3974 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1236,(R Z4586 u36 36),Z1236,Z1236⟩,⟨(R u108 Z2256 108),(R Z5330 u36 36),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6920,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4128,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1404 27),Z4728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2394,(R Z5550 u36 36),Z2394,Z2394⟩,⟨Z3245,(R (R Z7093 u7 7) u71 71),Z3245,Z3245⟩⟩,⟨⟨Z896,Z4282,Z896,Z896⟩,⟨(R u91 Z1596 91),(R Z4853 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2601 52),(R (R Z5958 u7 7) u71 71),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3378,(R Z7371 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7834,(R u1 Z39 1)⟩,⟨(R u21 Z1105 21),Z4488,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1998 101),Z5146,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R (R Z6737 u7 7) u71 71) u94 94),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z406,(R Z4004 u8 8),Z406,Z406⟩,⟨Z1252,Z4628,Z1252,Z1252⟩,⟨(R u108 Z2272 108),(R Z5380 u36 36),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3112 57),Z6973,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4172,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1489,(R Z4767 u8 8),Z1489,Z1489⟩,⟨Z2434,Z5700,Z2434,Z2434⟩,⟨Z3271,(R (R (R Z7125 u7 7) u71 71) u94 94),Z3271,Z3271⟩⟩,⟨⟨Z923,Z4320,Z923,Z923⟩,⟨Z1650,(R (R Z4879 u8 8) u56 56),Z1650,Z1650⟩,⟨(R u37 Z2703 37),Z6081,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3475,(R Z7525 u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4522,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2134,Z5172,Z2134,Z2134⟩,⟨(R u121 Z2940 121),Z6801,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4042 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1348,(R Z4660 u56 56),Z1348,Z1348⟩,⟨(R u101 Z2316 101),Z5432,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,Z7006,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z734 16),(R Z4214 u36 36),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1511,(R Z4796 u8 8),Z1511,Z1511⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5773 u36 36),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3298,(R (R (R Z7146 u7 7) u71 71) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u91 Z964 91),Z4362,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,(R Z4902 u8 8),Z1765,Z1765⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6147 u7 7) u71 71),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3550,Z7654,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z181,Z3861,Z181,Z181⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4554 u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2193 u44 44),Z5221,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2956 57),Z6872,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4094,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z4692,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u38 38),(R (R Z5469 u36 36) u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,(R (R (R Z7058 u7 7) u71 71) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z789 16),Z4248,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1558 27),(R Z4823 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2555 52),Z5845,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3314,(R Z7310 u98 98),Z3314,Z3314⟩⟩,⟨⟨(R u52 Z1008 52),Z4412,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1882 37),Z5081,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2799,(R Z6372 u104 104),Z2799,Z2799⟩,⟨Z3615,(R Z7721 u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7774 u104 104),(R u65 Z25 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4456 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1940 101),Z5116,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2850,Z6600,Z2850,Z2850⟩⟩,⟨⟨Z294,(R Z3980 u8 8),Z294,Z294⟩,⟨Z1240,Z4596,Z1240,Z1240⟩,⟨(R u108 Z2260 108),Z5352,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3052,(R Z6924 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,⟨(R u91 Z1424 91),(R Z4753 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,(R Z5594 u56 56),Z2406,Z2406⟩,⟨Z3252,(R (R Z7109 u7 7) u71 71),Z3252,Z3252⟩⟩,⟨⟨Z906,Z4290,Z906,Z906⟩,⟨Z1606,(R Z4857 u8 8),Z1606,Z1606⟩,⟨(R Z2641 u116 116),Z6005,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3437,Z7385,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,Z7848,(R u65 Z62 65)⟩,⟨Z1109,Z4496,Z1109,Z1109⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5151 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2915 57),(R (R Z6742 u7 7) u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4012 u8 8) u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4636 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),Z5388,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3137 121),(R (R Z6982 u94 94) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z681,Z4180,Z681,Z681⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z4781 u8 8),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u16 Z2439 16),(R Z5734 u56 56),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3280,(R (R (R (R Z7129 u7 7) u71 71) u98 98) u104 104),Z3280,Z3280⟩⟩,⟨⟨Z927,(R Z4330 u36 36),Z927,Z927⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z4886 u8 8),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6114 u7 7) u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3496,(R Z7541 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R Z1147 u94 94),Z4530,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2143 u10 10) u44 44),Z5178,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2944 121),Z6824,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4052,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1365 27),Z4668,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2325,(R Z5444 u36 36),Z2325,Z2325⟩,⟨Z3179,(R Z7014 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4226,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1515,(R Z4801 u8 8),Z1515,Z1515⟩,⟨(R u121 Z2516 121),(R Z5778 u36 36),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3302,(R (R (R Z7151 u7 7) u71 71) u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z977 91),Z4378,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1797,(R Z5020 u36 36),Z1797,Z1797⟩,⟨Z2781,(R (R Z6159 u7 7) u71 71),Z2781,Z2781⟩,⟨Z3569,(R Z7662 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1206,(R Z4562 u36 36),Z1206,Z1206⟩,⟨(R u108 Z2198 108),(R (R Z5273 u36 36) u56 56),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2976 121),(R (R Z6885 u7 7) u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4102,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1392 91),Z4704,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,(R Z5490 u56 56),Z2374,Z2374⟩,⟨(R Z3208 u94 94),(R (R Z7063 u7 7) u71 71),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4256,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1565 27),(R Z4831 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,Z5850,Z2574,Z2574⟩,⟨Z3326,Z7337,Z3326,Z3326⟩⟩,⟨⟨Z1021,Z4420,Z1021,Z1021⟩,⟨(R u101 Z1889 101),Z5085,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,(R (R Z6496 u94 94) u98 98),Z2803,Z2803⟩,⟨Z3632,(R Z7736 u98 98),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34487 ok34487)
