import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s34353 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 8265006124671624773784) (lf 9372080982320913285148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1859779) (lf 15972884590) (lf 1859779) (lf 1859779)) (node (lf 24428544100) (lf 8781532972581023940640) (lf 24428544100) (lf 24428544100))) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122137102) (lf 9372026969911710318676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925327) (lf 8117459179931387346952) (lf 1925327) (lf 1925327)) (lf 8121131061)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 846775145766289422) (lf 1564839) (lf 1564839)) (node (lf 16443482325) (lf 5682263785514463297550) (lf 16443482325) (lf 16443482325)) (lf 17114833089)) (node (node (lf 86322065875085) (lf 125357211287616) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971885) (lf 882802288551682096) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 87970862596116) (lf 1843297) (lf 1843297)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 9371756729744811786280) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 6936615357632695353352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773452463) (lf 8117459201921619902512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 806232303356608520) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449747535) (lf 5682263784414951669772) (lf 7449747535) (lf 7449747535)) (lf 974935)) (node (node (lf 12416393365) (lf 123155772080156) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 806229005626982420) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 84671925010446) (lf 14430150809) (lf 14430150809)) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 15033368672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8523341883) (lf 1112510066856788028) (lf 8523341883) (lf 8523341883)) (node (lf 1594330349893869634) (lf 7674737328758622568468) (lf 1594330349893869634) (lf 1594330349893869634)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 11342766217) (lf 900815594529030190) (lf 11342766217) (lf 11342766217)) (node (lf 1477220814650114056) (lf 6493947543058389352456) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194321) (lf 114361826410556) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190542357) (lf 1134990677303123992) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080969475564880040) (lf 1112519958971924488) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1513262256791076936) (lf 6493974566855176880140) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980599003)) (node (node (lf 87421711769747) (lf 105564391079976) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126003273486450842) (lf 1071955127537877012) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241869851) (lf 8117414147233648443406) (lf 6241869851) (lf 6241869851)) (lf 3260685)) (node (node (lf 88521357582479) (lf 6641584557038233780252) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356162593) (lf 13154803780) (lf 35738356162593) (lf 35738356162593)) (node (lf 134155788370116) (lf 8117360110635189665818) (lf 134155788370116) (lf 134155788370116)) (lf 3522875))) (node (node (node (lf 92919001325701) (lf 3506547) (lf 92919001325701) (lf 92919001325701)) (node (lf 12617883788) (lf 123156846018656) (lf 12617883788) (lf 12617883788)) (node (lf 13490495625) (lf 7231916385199915925512) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 8781587036667273412678) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 107214464286772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846777897163571348) (lf 1112503466565697548) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430150867) (lf 103363488743436) (lf 14430150867) (lf 14430150867)) (lf 139105067049149)) (node (node (lf 51129237069837) (lf 16912842876) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187765) (lf 1112492472791433248) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057693) (lf 130851414065166) (lf 68725987057693) (lf 68725987057693)) (lf 3326229)) (node (node (lf 35736342732825) (lf 8264925057125391384604) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559225) (lf 990906275217506384) (lf 12953559225) (lf 12953559225)) (node (lf 15504023721) (lf 114359544709146) (lf 15504023721) (lf 15504023721)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 124256760676515) (lf 810742502201393192) (lf 124256760676515) (lf 124256760676515)) (node (lf 1459221259681833026) (lf 6493884492663606050824) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1957999) (lf 114359947362336) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 13087473688) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458762415) (lf 1135039055815180400) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925339) (lf 8781587002582412951560) (lf 1925339) (lf 1925339)) (lf 7852564565)) (node (node (lf 31337759285257) (lf 10201530392) (lf 31337759285257) (lf 31337759285257)) (node (lf 2023591) (lf 1112496869630050318) (lf 2023591) (lf 2023591)) (node (lf 16443416725) (lf 7231790287708884205582) (lf 16443416725) (lf 16443416725)) (lf 16980517089)) (node (node (lf 121506572230797) (lf 126457259802696) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697964) (lf 1112503468981616688) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 193520556703776) (lf 8117360107336654782484) (lf 193520556703776) (lf 193520556703776)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 9297996775047603634216) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 78074452492296) (lf 127008023060679) (lf 127008023060679)) (node (lf 9372026984762365821102) (lf 114361021104176) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 82814444134824463330082835) (lf 15033983072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1369155862660497448) (lf 1112496869227397128) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 7449731087) (lf 7231790286609372577804) (lf 7449731087) (lf 7449731087)) (lf 206716307161204)) (node (node (lf 12416393353) (lf 92369580261406) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 806241100255068180) (lf 12953526425) (lf 12953526425)) (node (lf 15101239449) (lf 7305631307199385174030) (lf 15101239449) (lf 15101239449)) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 131956831289446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575611) (lf 16577429564) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 114359142055956) (lf 15504007331) (lf 15504007331)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 12416524425) (lf 837768498280611892) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 7674539163777948139528) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974449) (lf 7674737355146901635140) (lf 1974449) (lf 1974449))) (node (node (lf 10182981059645553156114) (lf 1026927927893983260) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 483379) (lf 806229005090111500) (lf 483379) (lf 483379)) (node (lf 8855446076609906966728) (lf 7674566187574735667212) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114816699)) (node (node (lf 8043618172539944263818) (lf 11275272232) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 882803943590625306) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853203) (lf 7674728318260832927758) (lf 14832853203) (lf 14832853203)) (lf 3211535)) (node (node (lf 7010483411371519295630) (lf 756690507358601244) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11806208975238779568176) (lf 1071964471440556100) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13208400242012121219110) (lf 8117414153830718210074) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309885))) (node (node (node (lf 7379454317793297612932) (lf 3408249) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719375) (lf 1135002771931463726) (lf 3288719375) (lf 3288719375)) (node (lf 1646729) (lf 96766150443016) (lf 1646729) (lf 1646729)) (node (lf 2023635) (lf 120960238452816) (lf 2023635) (lf 2023635))) (node (node (lf 5838675991) (lf 1026930679290298440) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675319574676) (lf 1112510063635562508) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14430134419) (lf 107761535320076) (lf 14430134419) (lf 14430134419)) (lf 139104664395965)) (node (node (lf 51129505521685) (lf 102266661453876) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399665325) (lf 1112496870838009888) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839492372788973043740) (lf 7231817312605183361044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3162395)) (node (node (lf 10625612834976808796184) (lf 8855301932278463594524) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115288670369) (lf 13959618640) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369576617) (lf 7674638256163890004000) (lf 15369576617) (lf 15369576617)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 19596607528) (lf 1144008874627416104) (lf 19596607528) (lf 19596607528)) (node (lf 8412670172896167502018) (lf 7674476113383164837896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856700463) (lf 130852622024736) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1216014783430770703) (lf 13087522846) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 855780697969049742) (lf 806221308240166920) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432133) (lf 5460875833932270125068) (lf 14027432133) (lf 14027432133)) (lf 16443547861)) (node (node (lf 10268893333) (lf 92369446043676) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 990890333842407438) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (lf 139654890127584)) (node (node (lf 121506840682645) (lf 123159530176596) (lf 121506840682645) (lf 121506840682645)) (node (lf 9298023808193998979228) (lf 12013928496) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305041) (lf 7305757411287486660628) (lf 15101305041) (lf 15101305041)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 9371810772940340330536) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 6493920521460625080328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211025) (lf 130853695766576) (lf 7584211025) (lf 7584211025))) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 1112503466297262088) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 8781316788803793485836) (lf 16040714439) (lf 16040714439)) (lf 8523849851)) (node (node (lf 32437673615379) (lf 102265185058846) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094124059) (lf 882786895388893204) (lf 4094124059) (lf 4094124059)) (node (lf 1008923978503880856) (lf 8781370833098833657870) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3211529)) (node (node (lf 18144022421519) (lf 139654083887216) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325103) (lf 936856480001851443) (lf 12819325103) (lf 12819325103)) (node (lf 6778806341) (lf 130851816718356) (lf 6778806341) (lf 6778806341)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 19998916654) (lf 1135006073687605300) (lf 19998916654) (lf 19998916654)) (node (lf 1646791) (lf 6493974564656153624584) (lf 1646791) (lf 1646791)) (node (lf 958547) (lf 8117504248913009967172) (lf 958547) (lf 958547))) (node (node (lf 99516339658901) (lf 95669055479854) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466531) (lf 882782497342382092) (lf 1466531) (lf 1466531)) (node (lf 1080987069898670280) (lf 7231916387398939181068) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8389615709)) (node (node (lf 18143888236565) (lf 12483657786) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738221977629) (lf 1112503467505221658) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846119067) (lf 7674737325460087685134) (lf 16846119067) (lf 16846119067)) (lf 3326223)) (node (node (lf 855771900802154638) (lf 837764099160358940) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11806208974138999439392) (lf 990900781685899334) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15504007367) (lf 7674728324857902694426) (lf 15504007367) (lf 15504007367)) (lf 3440961))) (node (node (node (lf 1171595) (lf 3506553) (lf 1171595) (lf 1171595)) (node (lf 61026184060943) (lf 8855392020763685584954) (lf 61026184060943) (lf 61026184060943)) (node (lf 181425459019842) (lf 8117414143935113560072) (lf 181425459019842) (lf 181425459019842)) (lf 1859795)) (node (node (lf 10268893319) (lf 1135032463510175844) (lf 10268893319) (lf 10268893319)) (node (lf 1515699) (lf 16577036300) (lf 1515699) (lf 1515699)) (node (lf 64327672045637) (lf 108861046964236) (lf 64327672045637) (lf 64327672045637)) (lf 1720444884832141374)) (node (node (lf 33537050976269) (lf 131953475846196) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 1112503467907874848) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 84672327663636) (lf 139103053717661) (lf 139103053717661)) (lf 3293467)) (node (node (lf 10625756967207516209176) (lf 8855446047466539712540) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7121298999747529801888) (lf 14764703795) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1080990369708572840) (lf 7231970441589584003104) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 7084360464600666636328) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172895966150788) (lf 5460875831733246869512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584177088541343790) (lf 8117450194722365145136) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 927828394254614662) (lf 13087653934) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8781505959783715618958) (lf 806225706286743560) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758931085) (lf 7674485122781442850828) (lf 13758931085) (lf 13758931085)) (lf 2023543)) (node (node (lf 88520954912905) (lf 102265050841116) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120705081) (lf 9530433550) (lf 8120705081) (lf 8120705081)) (node (lf 14430036119) (lf 7231817309306648477710) (lf 14430036119) (lf 14430036119)) (lf 139654084690112)) (node (node (lf 103914386137229) (lf 131955757547606) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 882808893070671932) (lf 4362592287) (lf 4362592287)) (node (lf 15101206689) (lf 7305793440084505690132) (lf 15101206689) (lf 15101206689)) (lf 3309867))) (node (node (node (lf 2617368583) (lf 3424615) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 1144006672785539112) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 7674512142180183867400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792661942320) (lf 8781532987974186729532) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (node (lf 864788446912544936) (lf 12013600776) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53331750412361) (lf 7674539165976971395084) (lf 53331750412361) (lf 53331750412361)) (lf 8523833403)) (node (node (lf 10404224882845128286226) (lf 11544100904) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001394393243) (lf 1112503467102568468) (lf 138001394393243) (lf 138001394393243)) (node (lf 123159531028632) (lf 96766553096206) (lf 123159531028632) (lf 123159531028632)) (lf 3326217)) (node (node (lf 10551816850933027094542) (lf 8855392002071987912728) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 17114325167) (lf 990899682174271556) (lf 17114325167) (lf 17114325167)) (node (lf 958565) (lf 8117288053041151606810) (lf 958565) (lf 958565)) (lf 3359035))) (node (node (node (lf 1188989885655097350) (lf 3482023) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 103365905588364) (lf 1135012670757371968) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027399365) (lf 7674566185375712411656) (lf 14027399365) (lf 14027399365)) (node (lf 111830139851395718072385586) (lf 8781641078763290329156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136348821) (lf 131954482970736) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 891789696731340812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 96766418878476) (lf 6107603027) (lf 6107603027)) (lf 8389369917)) (node (node (lf 15944730714125) (lf 15033794656) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900736126696767540) (lf 1071955127940530202) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725987057755) (lf 8117504219226196017166) (lf 68725987057755) (lf 68725987057755)) (lf 3195157)) (node (node (lf 53328528793629) (lf 1080958479038808092) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691323553) (lf 13288529990) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 7674737332057157451802) (lf 131407143297191) (lf 131407143297191)) (lf 3195205))) (node (node (node (lf 2195469) (lf 3375485) (lf 2195469) (lf 2195469)) (node (lf 7449600047) (lf 8855446071655795523656) (lf 7449600047) (lf 7449600047)) (node (lf 1925325) (lf 8117450172732132589576) (lf 1925325) (lf 1925325)) (lf 2007157)) (node (node (lf 10671546503) (lf 11543969816) (lf 10671546503) (lf 10671546503)) (node (lf 2023609) (lf 806229005224329230) (lf 2023609) (lf 2023609)) (node (lf 14832804051) (lf 8781587004781436207116) (lf 14832804051) (lf 14832804051)) (lf 17114718399)) (node (node (lf 88521223397525) (lf 125356808634426) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557073053) (lf 12013797408) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298167940976811344028) (lf 7231844334202947633172) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178785)) (node (node (lf 106113677893785) (lf 1080949680529866780) (lf 106113677893785) (lf 106113677893785)) (node (lf 811075) (lf 1071977669606621276) (lf 811075) (lf 811075)) (node (lf 16040943843) (lf 8781496943784004911136) (lf 16040943843) (lf 16040943843)) (lf 3342667))))) (node (node (node (node (node (lf 548871) (lf 3293521) (lf 548871) (lf 548871)) (node (lf 1008911880453079196) (lf 6641584558137745408030) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 16577839214) (lf 1613893) (lf 1613893)) (node (lf 24428642416) (lf 7674737335355692335136) (lf 24428642416) (lf 24428642416))) (node (node (lf 918820095354028164) (lf 3383707) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524477583) (lf 1135023662652391508) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695883) (lf 108860778528776) (lf 1695883) (lf 1695883)) (lf 8389566565)) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564823) (lf 882783596854009870) (lf 1564823) (lf 1564823)) (node (lf 14832803989) (lf 5903624714399380570126) (lf 14832803989) (lf 14832803989)) (lf 17114734817)) (node (node (lf 103914386186389) (lf 131954281152576) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971869) (lf 882803945067020336) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332555735073) (lf 8781370836397368541204) (lf 53332555735073) (lf 53332555735073)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3293533) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 7084387486198430908456) (lf 11342766215) (lf 11342766215)) (node (lf 98531217785703672605851654) (lf 7231763262812585050120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9372026984762366017742) (lf 108863462883376) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 1112477078017802248) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465167) (lf 5903624713299868942348) (lf 5436465167) (lf 5436465167)) (lf 2089207)) (node (node (lf 101715631349897) (lf 125354795368476) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 693635714461679636) (lf 12416622761) (lf 12416622761)) (node (lf 15101255833) (lf 8781343811501069385742) (lf 15101255833) (lf 15101255833)) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 138553498501216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228243487) (lf 12616958003) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 108861583835156) (lf 15504023779) (lf 15504023779)) (lf 3244337))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222793) (lf 954858790057574446) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614661) (lf 6936669400828223897608) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194289) (lf 120958896275516) (lf 16175194289) (lf 16175194289))) (node (node (lf 46732801155093) (lf 94568469520412) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564863656) (lf 806222408020246540) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1513271052884099144) (lf 6936696424625011425292) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980598971)) (node (node (lf 102815008792731) (lf 109962437656616) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 806232304564568090) (lf 1548349) (lf 1548349)) (node (lf 6107586587) (lf 103363622961166) (lf 6107586587) (lf 6107586587)) (lf 3293453)) (node (node (lf 105014166282383) (lf 6862945485923151052828) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222010417) (lf 16577495108) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 96767358402586) (lf 1892455) (lf 1892455)) (lf 3178813))) (node (node (node (lf 756688309476966532) (lf 3539315) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103365905588364) (lf 139649520484472) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712329) (lf 7305703361494888349704) (lf 1712329) (lf 1712329)) (node (lf 2007219) (lf 120959567364166) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 1135014320964337722) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675520925874) (lf 990868890009886732) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698586323) (lf 7305793435686459179020) (lf 14698586323) (lf 14698586323)) (lf 16980549853)) (node (node (lf 51131384569883) (lf 17047060606) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187757) (lf 882793492458659872) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718556701) (lf 5903651739295679725588) (lf 68725718556701) (lf 68725718556701)) (lf 3375385)) (node (node (lf 53328528777241) (lf 8855247889082935050268) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557105825) (lf 1112510068198965328) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175128745) (lf 120956614574106) (lf 16175128745) (lf 16175128745)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 6778429481) (lf 837764099965665320) (lf 6778429481) (lf 6778429481)) (node (lf 1459221260487139394) (lf 6936606350433440595976) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 69826572574823) (lf 8781587015776552484896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 9372081028500401651824) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794187) (lf 120955406614536) (lf 1794187) (lf 1794187)) (lf 16980549861)) (node (node (lf 31338296188937) (lf 138548666662936) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361316282518) (lf 891811142040076302) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134705007206597) (lf 7305577264003856629774) (lf 134705007206597) (lf 134705007206597)) (lf 16980517057)) (node (node (lf 121508719730843) (lf 131954818023496) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 990890336124108848) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101305041) (lf 96766955749396) (lf 15101305041) (lf 15101305041)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 15503515783) (lf 9371783751342576058408) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 8781289765007005958152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9372026984762097385646) (lf 8781587024572645507120) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10134659219) (lf 15301959780) (lf 10134659219) (lf 10134659219)) (node (lf 1369155863667154990) (lf 891811141637423112) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027448519) (lf 7674512144379207122956) (lf 14027448519) (lf 14027448519)) (lf 1693419988264583224)) (node (node (lf 6789122479188201341064) (lf 11544018974) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 846758097833058324) (lf 12416524441) (lf 12416524441)) (node (lf 14295834777) (lf 7674566188674247294990) (lf 14295834777) (lf 14295834777)) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575599) (lf 1071960077420576828) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 8781587009179482718228) (lf 15772442787) (lf 15772442787)) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173576) (lf 864790096044884020) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399367) (lf 8117261021547782684680) (lf 14027399367) (lf 14027399367)) (node (lf 16174948529) (lf 8117459212916736180292) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182981059645553180693) (lf 1080949679992627228) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 417811) (lf 1112477078286237708) (lf 417811) (lf 417811)) (node (lf 1008921229322191048) (lf 8117288045344570212364) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846250171)) (node (node (lf 8043618171440365453450) (lf 138549740404776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 1112496870435356698) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846135515) (lf 8117450176030667472910) (lf 16846135515) (lf 16846135515)) (lf 3244303)) (node (node (lf 720663361889681550) (lf 9297915703657241051164) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11806208975238779568160) (lf 1112519962998456388) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13208400238163494748198) (lf 103364428267546) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3350935))) (node (node (node (lf 900812294652502150) (lf 3424633) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449485359) (lf 8412553066105004310580) (lf 7449485359) (lf 7449485359)) (node (lf 647235) (lf 8781442887394336833544) (lf 647235) (lf 647235)) (node (lf 2056419) (lf 8781641085360360095824) (lf 2056419) (lf 2056419))) (node (node (lf 2080563219) (lf 1135023663659057236) (lf 2080563219) (lf 2080563219)) (node (lf 516153) (lf 9395658764) (lf 516153) (lf 516153)) (node (lf 8043744303020015894674) (lf 8781532961585907662860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1139548161054572732)) (node (node (lf 33537319477261) (lf 105565196386356) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665309) (lf 891811143248035872) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492374438441811996) (lf 7305604288900155785236) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3195163)) (node (node (lf 10625756950164884652056) (lf 8265096193911231774748) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953526449) (lf 16577593424) (lf 12953526449) (lf 12953526449)) (node (lf 16174882985) (lf 8117360113933724549152) (lf 16174882985) (lf 16174882985)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 19596607540) (lf 6641611585233067819048) (lf 19596607540) (lf 19596607540)) (node (lf 7822338331541218279556) (lf 8117197971152999383048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438291503) (lf 103365904662576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593105864873598982) (lf 13087604776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176731410598) (lf 630578722608611336) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832771277) (lf 6493893502061884063756) (lf 14832771277) (lf 14832771277)) (lf 16443547829)) (node (node (lf 88520954929289) (lf 11544002588) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639541) (lf 990869991333789710) (lf 8120639541) (lf 8120639541)) (node (lf 1540295949585891350) (lf 8781316789903305113614) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 139654890127552)) (node (node (lf 103914654638221) (lf 131955623329876) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 11812134960) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 8117414150532183326740) (lf 123709890896033) (lf 123709890896033)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 3825606697) (lf 9298113868637915480104) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 6936642379230459625480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210993) (lf 7305793462074738245692) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 990890333439754248) (lf 106114751783081) (lf 106114751783081)) (node (lf 13893165199) (lf 5903651734897633214476) (lf 13893165199) (lf 13893165199)) (lf 8389615707)) (node (node (lf 50029859659795) (lf 125354929586206) (lf 50029859659795) (lf 50029859659795)) (node (lf 4228341787) (lf 882803943187972116) (lf 4228341787) (lf 4228341787)) (node (lf 123159665344664) (lf 7231916388498450808846) (lf 123159665344664) (lf 123159665344664)) (lf 3227913)) (node (node (lf 34636831121423) (lf 8412471985918548705304) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325087) (lf 936856486645727300) (lf 12819325087) (lf 12819325087)) (node (lf 827491) (lf 6493974574551758274586) (lf 827491) (lf 827491)) (lf 3473719))) (node (node (node (lf 22541666164743) (lf 3309935) (lf 22541666164743) (lf 22541666164743)) (node (lf 2441274) (lf 864793394579767354) (lf 2441274) (lf 2441274)) (node (lf 13490512009) (lf 6936696422425988169736) (lf 13490512009) (lf 13490512009)) (node (lf 1007715) (lf 114362363281476) (lf 1007715) (lf 1007715))) (node (node (lf 117108525703317) (lf 116559776407636) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466515) (lf 882803942651101196) (lf 1466515) (lf 1466515)) (node (lf 1080987069898653896) (lf 7305703363693911605260) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8389615677)) (node (node (lf 18143888236557) (lf 12886310976) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311925) (lf 990890334647713818) (lf 68723839311925) (lf 68723839311925)) (node (lf 1126020867820241050) (lf 8117459183229922230286) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3358995)) (node (node (lf 855771350710796430) (lf 954857689472204828) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691421873) (lf 1112510067527876678) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911047) (lf 8117450182627737239578) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 3154436111) (lf 9298113878533520130106) (lf 3154436111) (lf 3154436111)) (node (lf 1695949) (lf 103363220307976) (lf 1695949) (lf 1695949)) (lf 1859763)) (node (node (lf 14429659287) (lf 138551552344184) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 1071933684510515212) (lf 1564857) (lf 1564857)) (node (lf 51132995510293) (lf 8781541968785162420236) (lf 51132995510293) (lf 51132995510293)) (lf 1720444884563640382)) (node (node (lf 51129237020685) (lf 138550545711156) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557138605) (lf 990890335050367008) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053652125) (lf 8781343814799604269076) (lf 139103053652125) (lf 139103053652125)) (lf 3326235)) (node (node (lf 88521357631641) (lf 1008892086491807772) (lf 88521357631641) (lf 88521357631641)) (node (lf 565315) (lf 14765416540) (lf 565315) (lf 565315)) (node (lf 126459139653800) (lf 7305757417884556427296) (lf 126459139653800) (lf 126459139653800)) (lf 3244363)))) (node (node (node (node (lf 1335435) (lf 3178845) (lf 1335435) (lf 1335435)) (node (lf 6912548903) (lf 8264952085320225423400) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 5682236760618164142088) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 107763951239216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 927837190347636870) (lf 13087703092) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1071961176664227982) (lf 806229004821676040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738445) (lf 8117206980551277395980) (lf 14832738445) (lf 14832738445)) (lf 991351)) (node (node (lf 10805780629) (lf 105563585773596) (lf 10805780629) (lf 10805780629)) (node (lf 3825541145) (lf 16577052686) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 7305604285601620901902) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 138554573062336)) (node (node (lf 121506572181645) (lf 125359358771296) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 891816092325429308) (lf 8523358271) (lf 8523358271)) (node (lf 1843361) (lf 7674728321559367811092) (lf 1843361) (lf 1843361)) (lf 3326251))) (node (node (node (lf 4764852231) (lf 3457383) (lf 4764852231) (lf 4764852231)) (node (lf 10920724719606218145800) (lf 9372080988917983051816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453641) (lf 8117233999950018412552) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974511) (lf 7674737350748855124028) (lf 1974511) (lf 1974511))) (node (node (lf 29138736029715) (lf 17047249022) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320616) (lf 9127780360) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 62128917192783) (lf 8117261023746805940236) (lf 62128917192783) (lf 62128917192783)) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 95668786282536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855787295844221082) (lf 990890334245060628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794139) (lf 8781442890692871716878) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 88521357615255) (lf 1080947481506611224) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 990899678147739716) (lf 17114325151) (lf 17114325151)) (node (lf 827461) (lf 87971265249306) (lf 827461) (lf 827461)) (lf 3391803))) (node (node (node (lf 1188989886728839174) (lf 3391859) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 12617908397) (lf 1035944474071318612) (lf 12617908397) (lf 12617908397)) (node (lf 114912455598217) (lf 8117288043145546956808) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 130855037943876) (lf 2023669) (lf 2023669))) (node (node (lf 6641530511650192507012) (lf 138550008840259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 891811141905858572) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 8781442889593360089100) (lf 6107619411) (lf 6107619411)) (lf 14020088513050675216444)) (node (node (lf 33537051025429) (lf 15302230116) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900736126696767516) (lf 1112519960179884058) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 68725718605909) (lf 114358739402766) (lf 68725718605909) (lf 68725718605909)) (lf 3227925)) (node (node (lf 35736342749209) (lf 94568469954588) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575601) (lf 16577511494) (lf 12953575601) (lf 12953575601)) (node (lf 9076870067985174806694) (lf 108861986488346) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973))) (node (node (node (lf 17985404941) (lf 3391869) (lf 17985404941) (lf 17985404941)) (node (lf 7449468943) (lf 8855473093253559795784) (lf 7449468943) (lf 7449468943)) (node (lf 1679499) (lf 107761266884616) (lf 1679499) (lf 1679499)) (lf 8389599349)) (node (node (lf 14429708439) (lf 98966247473176) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 1112473779885522958) (lf 1564851) (lf 1564851)) (node (lf 14295916741) (lf 120955675049996) (lf 14295916741) (lf 14295916741)) (lf 1148555360443678910)) (node (node (lf 88521223397517) (lf 131953878499386) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472877) (lf 16577200160) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976811278492) (lf 7305631310497920057364) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3211553)) (node (node (lf 123708011454617) (lf 9298239962830412316700) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 1071977665580089436) (lf 1614019) (lf 1614019)) (node (lf 16846282987) (lf 7305793446681575456800) (lf 16846282987) (lf 16846282987)) (lf 3178833))))) (node (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 1008911880453079192) (lf 6862999530218191224862) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 5239505895649074839560) (lf 55531042054213) (lf 55531042054213)) (node (lf 24428642404) (lf 8117459193125526880288) (lf 24428642404) (lf 24428642404))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221927) (lf 9372081013107238862932) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 8117504215927661133832) (lf 1794243) (lf 1794243)) (lf 8389566549)) (node (node (lf 18143619768329) (lf 123155503644696) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023615) (lf 882803942785318926) (lf 2023615) (lf 2023615)) (node (lf 16443416773) (lf 6493920524759159963662) (lf 16443416773) (lf 16443416773)) (lf 17114734785)) (node (node (lf 121506572230805) (lf 123158724870216) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905906333) (lf 1112497971423395888) (lf 139100905906333) (lf 139100905906333)) (node (lf 193520556802128) (lf 7231916391796985692180) (lf 193520556802128) (lf 193520556802128)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3342685) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 8264979106917989695528) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821732469624815622) (lf 7305550239107557474312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9372026984762366017710) (lf 8781541988576371720240) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1812111379) (lf 14362894422) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 846775145363636232) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731143) (lf 6493920523659648335884) (lf 7449731143) (lf 7449731143)) (lf 2023655)) (node (node (lf 10805780617) (lf 131951865233436) (lf 10805780617) (lf 10805780617)) (node (lf 12416622745) (lf 1112473780288176148) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 6936696425724523053070) (lf 14430052505) (lf 14430052505)) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 131956697071716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341871) (lf 12617932860) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 8781541973183208931348) (lf 15772459235) (lf 15772459235)) (lf 3309873))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 12416589993) (lf 1026916384095633454) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 7231817306008113594376) (lf 13490512069) (lf 13490512069)) (node (lf 132507191877809) (lf 8781641074365243818044) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836931263069331474) (lf 878300893853155356) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1466419) (lf 806225706555179020) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756686) (lf 7231844329804901122060) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114816747)) (node (node (lf 6862900449933387776138) (lf 123156577386536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 1112485875318915098) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255135771) (lf 8781496933888400261134) (lf 8255135771) (lf 8255135771)) (lf 3326221)) (node (node (lf 87421577519247) (lf 7084306414808068325404) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221944865) (lf 1071964470836232243) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808136231) (lf 7231970438291049119770) (lf 61029808136231) (lf 61029808136231)) (lf 3244349))) (node (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 1144052855360962684) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 7674638242969750470664) (lf 14027399305) (lf 14027399305)) (node (lf 2056439) (lf 8781641079862801956934) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957885309060) (lf 1144021520219095098) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 990890333708189708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 7674728317161321299980) (lf 14295916691) (lf 14295916691)) (lf 16980549821)) (node (node (lf 18143888187405) (lf 102266258800686) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187741) (lf 882803943993278496) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839366271999406669852) (lf 6493947549655459119124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3408153)) (node (node (lf 53330676293661) (lf 8264979100320919928860) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559217) (lf 13959299123) (lf 12953559217) (lf 12953559217)) (node (lf 15503794345) (lf 130852219371546) (lf 15503794345) (lf 15503794345)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 19596214312) (lf 864785697729937448) (lf 19596214312) (lf 19596214312)) (node (lf 117111747289221) (lf 7231754255613330292744) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856897071) (lf 120957017227296) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1216014782356905990) (lf 10604339230) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 98416626425882) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925259) (lf 8781641045777941495816) (lf 1925259) (lf 1925259)) (lf 16980549845)) (node (node (lf 10330428900450345598996) (lf 139648178307096) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543157) (lf 936847138313863182) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 7674512145478718750734) (lf 121510330671253) (lf 121510330671253)) (lf 16980385985)) (node (node (lf 88521223348365) (lf 13422755912) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298023808194401632412) (lf 1112510066051481648) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843421) (lf 8781442893991406600212) (lf 1843421) (lf 1843421)) (lf 3424553))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 864783495485456424) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 5682263782215928414216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9372022478413690945710) (lf 120958090969136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (node (lf 1369155863667154984) (lf 1112497968739041288) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16040730831) (lf 8117234002149041668108) (lf 16040730831) (lf 16040730831)) (lf 206716307161144)) (node (node (lf 1269787) (lf 95668115193886) (lf 1269787) (lf 1269787)) (node (lf 864792845361676440) (lf 846775146168942612) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101141145) (lf 8117288046444081840142) (lf 15101141145) (lf 15101141145)) (lf 3383707)) (node (node (lf 1302559) (lf 16107110512) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 891820490371940420) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 120956211920916) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 19998916654) (lf 1026919682630516788) (lf 19998916654) (lf 19998916654)) (node (lf 14027399367) (lf 84671522357256) (lf 14027399367) (lf 14027399367)) (node (lf 16174948529) (lf 108864805060676) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516071190675) (lf 94569275416616) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 806241099718197260) (lf 1482931) (lf 1482931)) (node (lf 1080978823360118984) (lf 87970325725196) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 9372081034554964132026)) (node (node (lf 8043618172539877081226) (lf 11678351406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 891811142845382682) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853147) (lf 107761669537806) (lf 14832853147) (lf 14832853147)) (lf 3260687)) (node (node (lf 855771900802187414) (lf 783720903631814684) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11806208975238779502624) (lf 936857586157355078) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 13208400242012120989734) (lf 8781496940485470027802) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375425))) (node (node (node (lf 900812294652502148) (lf 3449251) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26941189316623) (lf 9297996781644673400884) (lf 26941189316623) (lf 26941189316623)) (node (lf 745551) (lf 7231970428395444469768) (lf 745551) (lf 745551)) (node (lf 2056403) (lf 130855843250256) (lf 2056403) (lf 2056403))) (node (node (lf 5838725143) (lf 1135023667417153620) (lf 5838725143) (lf 5838725143)) (node (lf 516135) (lf 12013633548) (lf 516135) (lf 516135)) (node (lf 1744981) (lf 7674737324360576057356) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 51129505521677) (lf 109963242962996) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399599773) (lf 1112497970349654048) (lf 103916399599773) (lf 103916399599773)) (node (lf 121510733455517) (lf 7674539170375017906196) (lf 121510733455517) (lf 121510733455517)) (lf 3244315)) (node (node (lf 10625756967207516225564) (lf 9298113862040845713436) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953526433) (lf 1071971072536854608) (lf 12953526433) (lf 12953526433)) (node (lf 131956832239816) (lf 96767761055776) (lf 131956832239816) (lf 131956832239816)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 160535408967720) (lf 9297942731852075089960) (lf 160535408967720) (lf 160535408967720)) (node (lf 8412634141899923931268) (lf 76974940848136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503584177088541540430) (lf 7305793455477668479024) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 96217938911367) (lf 1409163) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071953480082833550) (lf 806222407751811080) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432077) (lf 7231763265011608305676) (lf 14027432077) (lf 14027432077)) (lf 16443416757)) (node (node (lf 10805780631) (lf 95667980976156) (lf 10805780631) (lf 10805780631)) (node (lf 4362543145) (lf 9529876494) (lf 4362543145) (lf 4362543145)) (node (lf 14430134471) (lf 6493947546356924235790) (lf 14430134471) (lf 14430134471)) (lf 139654889996480)) (node (node (lf 121506840682637) (lf 138552693194836) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 16577331248) (lf 4362592315) (lf 4362592315)) (node (lf 15101304993) (lf 103364025614356) (lf 15101304993) (lf 15101304993)) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3359079) (lf 4764803079) (lf 4764803079)) (node (lf 3288670217) (lf 1008898683561574440) (lf 3288670217) (lf 3288670217)) (node (lf 1646665) (lf 7231790284410349322248) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 8117450201319434911804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1597560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766697) (lf 1112510063367127048) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040714383) (lf 6493947545257412608012) (lf 16040714383) (lf 16040714383)) (lf 8389615675)) (node (node (lf 50031738740763) (lf 131951999451166) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 891811142442729492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 117661972889752) (lf 7674638246268285353998) (lf 117661972889752) (lf 117661972889752)) (lf 3260681)) (node (node (lf 17044242358287) (lf 8855193843688383250456) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 936856482619195460) (lf 17114325179) (lf 17114325179)) (node (lf 6778806341) (lf 6936696432321592819738) (lf 6778806341) (lf 6778806341)) (lf 3506487))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (node (lf 19998916654) (lf 954865387127341114) (lf 19998916654) (lf 19998916654)) (node (lf 13490512009) (lf 7231844327605877866504) (lf 13490512009) (lf 13490512009)) (node (lf 811091) (lf 8781587035567761784900) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 125357413204068) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 882782500765073420) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 7674638245168773726220) (lf 1728595) (lf 1728595)) (lf 8389566557)) (node (node (lf 33537319477275) (lf 13423181896) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311901) (lf 12013748250) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525)) (lf 3391763)) (node (node (lf 1318945) (lf 1026915283510263836) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 13288128563) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040911015) (lf 107762474844186) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8855464078357723643962) (lf 7449468967) (lf 7449468967)) (node (lf 1679555) (lf 8781496930589865377800) (lf 1679555) (lf 1679555)) (lf 1728691)) (node (node (lf 10671546515) (lf 85772107743256) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 1071955127001006092) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879364) (lf 8117504218126684389388) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114816751)) (node (node (lf 51131384569877) (lf 105565599039546) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 1112510064977739808) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344076) (lf 6493974571253223391252) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3440927)) (node (node (lf 106113677910173) (lf 9371954881531346681884) (lf 106113677910173) (lf 106113677910173)) (node (lf 581699) (lf 16577691740) (lf 581699) (lf 581699)) (node (lf 131956832010408) (lf 8117414157129253093408) (lf 131956832010408) (lf 131956832010408)) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 810740299956912168) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 5903597689503081414664) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735727) (lf 8781532981377116962864) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354310794) (lf 13087752250) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1450033) (lf 1112473779482869768) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 78074720927756) (lf 1695823) (lf 1695823)) (lf 1040503)) (node (node (lf 101715094446217) (lf 109961632350236) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 1071955127135223822) (lf 8120639529) (lf 8120639529)) (node (lf 15101255893) (lf 7674539167076483022862) (lf 15101255893) (lf 15101255893)) (lf 3162371)) (node (node (lf 121508719730837) (lf 126458870415456) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341807) (lf 990895284127760444) (lf 4228341807) (lf 4228341807)) (node (lf 15101206689) (lf 8117450179329202356244) (lf 15101206689) (lf 15101206689)) (lf 3440943))) (node (node (node (lf 9597689991) (lf 3506535) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 810743601981456430) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194321) (lf 8117459208518689669180) (lf 16175194321) (lf 16175194321))) (node (node (lf 46730922074131) (lf 878287699444989976) (lf 46730922074131) (lf 46730922074131)) (node (lf 1080961229026328744) (lf 16577003528) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192777) (lf 84671790792716) (lf 62128917192777) (lf 62128917192777)) (lf 17114833147)) (node (node (lf 10404369013426501156891) (lf 98967321215016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004373065261234) (lf 12013699092) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869907) (lf 7231970431693979353102) (lf 6241869907) (lf 6241869907)) (lf 3195149)) (node (node (lf 88521357615247) (lf 9297870667660967264284) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 1112510067393658948) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 8781370839695903424538) (lf 15369789637) (lf 15369789637)) (lf 3440955))) (node (node (node (lf 1188989886728962057) (lf 3424627) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11812577420) (lf 116559776251988) (lf 11812577420) (lf 11812577420)) (node (lf 1646789) (lf 87970057289736) (lf 1646789) (lf 1646789)) (node (lf 2056437) (lf 8117504250012521594950) (lf 2056437) (lf 2056437))) (node (node (lf 7822122132367603810436) (lf 138551552737404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 1112497969007476748) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 7305757406889440149516) (lf 5839151123) (lf 5839151123)) (lf 16980599005)) (node (node (lf 51129237069845) (lf 16107536496) (lf 51129237069845) (lf 51129237069845)) (node (lf 11658900734477227950108) (lf 846764694902824992) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725987057749) (lf 120955809267726) (lf 68725987057749) (lf 68725987057749)) (lf 3277077)) (node (node (lf 53328528793625) (lf 1135001674567352348) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575585) (lf 990906273405468723) (lf 12953575585) (lf 12953575585)) (node (lf 16175128805) (lf 8781541976481743814682) (lf 16175128805) (lf 16175128805)) (lf 3260741))) (node (node (node (lf 17985404941) (lf 3416479) (lf 17985404941) (lf 17985404941)) (node (lf 61026049777679) (lf 1080980466855444564) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695939) (lf 8781532959386884407304) (lf 1695939) (lf 1695939)) (lf 8121131109)) (node (node (lf 14429642887) (lf 102264782405656) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 806232303759261710) (lf 1466535) (lf 1466535)) (node (lf 121510330785989) (lf 8781641047976964751372) (lf 121510330785989) (lf 121510330785989)) (lf 17114833137)) (node (node (lf 103914654638235) (lf 138550948364346) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 1071944679626792992) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298154428528259072156) (lf 7674566191972782178324) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3277089)) (node (node (lf 864779649745649816) (lf 9372026939125384740892) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630403) (lf 15972810803) (lf 1630403) (lf 1630403)) (node (lf 8389533797) (lf 8117450185926272122912) (lf 8389533797) (lf 8389533797)) (lf 3211601))))) (node (node (node (node (node (lf 141841429315590) (lf 3391829) (lf 141841429315590) (lf 141841429315590)) (node (lf 1008911880453062808) (lf 783720904437121064) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1459212463588810818) (lf 5903588682303826657288) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 200119438671972) (lf 108862389141536) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 918828892453707914) (lf 3441023) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015240155279) (lf 1135033558257041510) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925315) (lf 114358336749576) (lf 1925315) (lf 1925315)) (lf 8389566517)) (node (node (lf 18143619751945) (lf 131951596797976) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 882783600276701198) (lf 1368215) (lf 1368215)) (node (lf 14295802005) (lf 6936642382528994508814) (lf 14295802005) (lf 14295802005)) (lf 17114603713)) (node (node (lf 103914386186381) (lf 125357748158536) (lf 103914386186381) (lf 103914386186381)) (node (lf 7084401006900703232156) (lf 936847140595564592) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 193520556802080) (lf 7674638249566820237332) (lf 193520556802080) (lf 193520556802080)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 837761897721184296) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 8117206978352254140424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855513644349823500462) (lf 8117504237917893689392) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 15033524320) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333678120) (lf 882803942382665736) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5302181903) (lf 6936642381429482881036) (lf 5302181903) (lf 5302181903)) (lf 2023639)) (node (node (lf 12416458905) (lf 138548935098396) (lf 12416458905) (lf 12416458905)) (node (lf 12953526441) (lf 792714901700608020) (lf 12953526441) (lf 12953526441)) (node (lf 15101239497) (lf 7231844330904412749838) (lf 15101239497) (lf 15101239497)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 138553766936676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 12617441340) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 8117504222524730900500) (lf 15369789603) (lf 15369789603)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 11879653513) (lf 1080959579624177710) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 7305604282303086018568) (lf 13490512069) (lf 13490512069)) (node (lf 1974481) (lf 130854501072956) (lf 1974481) (lf 1974481))) (node (node (lf 10182981046451145187346) (lf 954870333855924252) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 434227) (lf 1112470481216372748) (lf 434227) (lf 434227)) (node (lf 1513271053890756680) (lf 7305631306099873546252) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 17114816731)) (node (node (lf 8043492070650799079562) (lf 131952670539816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 846775146571595802) (lf 35738222026781) (lf 35738222026781)) (node (lf 12765696388745191374874) (lf 7305793436785970806798) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3162383)) (node (node (lf 105014032031887) (lf 8264898035527627112476) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953509409) (lf 1071964475467087940) (lf 35737953509409) (lf 35737953509409)) (node (lf 13208400242012121219142) (lf 7305757414586021543962) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277117))) (node (node (node (lf 900812293645844612) (lf 3375481) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228259887) (lf 8855446057362144362542) (lf 4228259887) (lf 4228259887)) (node (lf 14027399305) (lf 8117360100739585015816) (lf 14027399305) (lf 14027399305)) (node (lf 2023651) (lf 130855172161606) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 1080969471201927232) (lf 2080579607) (lf 2080579607)) (node (lf 1098979476296319124) (lf 990868891822161932) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698602707) (lf 8117450174931155845132) (lf 14698602707) (lf 14698602707)) (lf 16980353213)) (node (node (lf 33537319477269) (lf 131953073193006) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472891) (lf 882793495881351200) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492374438441861148) (lf 6936669407425293664276) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522841)) (node (node (lf 53330676293657) (lf 9297996768450533867548) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559201) (lf 13960110160) (lf 12953559201) (lf 12953559201)) (node (lf 16175112361) (lf 7305703374689027883040) (lf 16175112361) (lf 16175112361)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 160535408967720) (lf 954857690277511208) (lf 160535408967720) (lf 160535408967720)) (node (lf 125908377182341) (lf 7305541231908302716936) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574767) (lf 8781641058972081029152) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1216014783430647814) (lf 10603749406) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 630578718045208584) (lf 131404458745999) (lf 131404458745999)) (node (lf 8634058124478226382986) (lf 130851011411976) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980549813)) (node (node (lf 88520954929301) (lf 86871887822876) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639465) (lf 990869989521514510) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 8117234003248553295886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175079617)) (node (node (lf 103914654638229) (lf 139651399532616) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298010295745849426076) (lf 11811577904) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101304993) (lf 7231970434992514236436) (lf 15101304993) (lf 15101304993)) (lf 3457321))) (node (node (node (lf 882786900221427845) (lf 3514795) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2751782921) (lf 9298023796645367906344) (lf 2751782921) (lf 2751782921)) (node (lf 8486430125394151096454) (lf 5903624711100845686792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 8781641067768174051376) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 15436636262) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 936847137911209992) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 81373255860236) (lf 14027448463) (lf 14027448463)) (lf 2056315)) (node (node (lf 50031738724379) (lf 98966650126366) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 846758101792555028) (lf 1531963) (lf 1531963)) (node (lf 123159665344712) (lf 87970459942926) (lf 123159665344712) (lf 123159665344712)) (lf 3178761)) (node (node (lf 18144022454287) (lf 138554572243056) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114341567) (lf 1112497972765573188) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8781641052375011262484) (lf 1876069) (lf 1876069)) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2441262) (lf 1080962878159061044) (lf 2441262) (lf 2441262)) (node (lf 114912455614601) (lf 8781343808202534502408) (lf 114912455614601) (lf 114912455614601)) (node (lf 958563) (lf 8781541999571487998020) (lf 958563) (lf 958563))) (node (node (lf 117108525670547) (lf 1134999473396146216) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532083) (lf 846775145632071692) (lf 1532083) (lf 1532083)) (node (lf 1080987069898670284) (lf 8781370831999322030092) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2072701)) (node (node (lf 1286173) (lf 12081004596) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 936847139119169562) (lf 68723570860061) (lf 68723570860061)) (node (lf 14698569883) (lf 8781532962685419290638) (lf 14698569883) (lf 14698569883)) (lf 3293455)) (node (node (lf 855771900802187406) (lf 810742501396086812) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11806208975238511067168) (lf 1112503470458011718) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911075) (lf 7305793443383040573466) (lf 16040911075) (lf 16040911075)) (lf 3408193))) (node (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 61027123601455) (lf 8855464075059188760628) (lf 61027123601455) (lf 61027123601455)) (node (lf 745539) (lf 7305757404690416893960) (lf 745539) (lf 745539)) (node (lf 2056371) (lf 130856648556636) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 125357412778084) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 9396215820) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51132995625029) (lf 8117459182130410602508) (lf 51132995625029) (lf 51132995625029)) (lf 14093884496544902529086)) (node (node (lf 51131384602653) (lf 123157382692916) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 936847139521822752) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218709) (lf 8117261028144852451348) (lf 139103322218709) (lf 139103322218709)) (lf 3277083)) (node (node (lf 10625756967207516225560) (lf 9298122869240100470812) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953460897) (lf 1112519963803762768) (lf 12953460897) (lf 12953460897)) (node (lf 131956832239784) (lf 8781442900588476366880) (lf 131956832239784) (lf 131956832239784)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 6862999535715749363752) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 8781280757807751200776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503521126143398363182) (lf 7674728336952530599984) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 783713206178758790) (lf 1597612) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 1112467182413004808) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832738501) (lf 7305550241306580729868) (lf 14832738501) (lf 14832738501)) (lf 1135041811574325428)) (node (node (lf 10268893321) (lf 98966515908636) (lf 10268893321) (lf 10268893321)) (node (lf 4362543129) (lf 12013649934) (lf 4362543129) (lf 4362543129)) (node (lf 14430134423) (lf 6936669404126758780942) (lf 14430134423) (lf 14430134423)) (lf 1144052859925168320)) (node (node (lf 121508719763613) (lf 123159664394326) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592303) (lf 1071955129416925232) (lf 4362592303) (lf 4362592303)) (node (lf 1843409) (lf 8781496937186935144468) (lf 1843409) (lf 1843409)) (lf 3260715))) (node (node (node (lf 1543626759) (lf 3408231) (lf 1543626759) (lf 1543626759)) (node (lf 3825541129) (lf 1134999473396580392) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453701) (lf 7305577260705321746440) (lf 44535120453701) (lf 44535120453701)) (node (lf 7583965233) (lf 107764756545596) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 9127223304) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 6936669403027247153164) (lf 1712209) (lf 1712209)) (lf 8523833435)) (node (node (lf 50031738707987) (lf 138549069316126) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 936847138716516372) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159665246360) (lf 8117360104038119899150) (lf 123159665246360) (lf 123159665246360)) (lf 3293449)) (node (node (lf 10551816850933027127318) (lf 9297969744653746339864) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12819226783) (lf 990899676335603763) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 7231844337501482516506) (lf 7852564549) (lf 7852564549)) (lf 3522871))) (node (node (node (lf 1188972293469052934) (lf 3441009) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 103915728511117) (lf 1135009372222488634) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 7305631303900850290696) (lf 14027399365) (lf 14027399365)) (node (lf 679987) (lf 120959433146436) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 131952939196528) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074901) (lf 1112496869495832588) (lf 4094074901) (lf 4094074901)) (node (lf 5839167571) (lf 8117360102938608271372) (lf 5839167571) (lf 5839167571)) (lf 8389566525)) (node (node (lf 51129505521691) (lf 14228488276) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810909) (lf 16577151002) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817045) (lf 8781541969884674048014) (lf 53332555817045) (lf 53332555817045)) (lf 3178773)) (node (node (lf 18144022470681) (lf 1035922482765021212) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575613) (lf 13289021510) (lf 12953575613) (lf 12953575613)) (node (lf 15503777959) (lf 8781532969282489057306) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 17985404941) (lf 3219847) (lf 17985404941) (lf 17985404941)) (node (lf 4228243471) (lf 9298239979323086733370) (lf 4228243471) (lf 4228243471)) (node (lf 1794253) (lf 7674728314962298044424) (lf 1794253) (lf 1794253)) (lf 9224480056518695862450)) (node (node (lf 14429642899) (lf 92369177608216) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 1071933685114978316) (lf 1515671) (lf 1515671)) (node (lf 12544308438262509879316) (lf 114358605185036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114816703)) (node (node (lf 51131384569869) (lf 123157785346106) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 10737836064) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265136760400524181660) (lf 6936696429023057936404) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490079)) (node (node (lf 123705863954585) (lf 9298185919634883772444) (lf 123705863954585) (lf 123705863954585)) (node (lf 680003) (lf 1071977664975962163) (lf 680003) (lf 680003)) (node (lf 131956697792680) (lf 103364830920736) (lf 131956697792680) (lf 131956697792680)) (lf 3293515)))) (node (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 9297969753449839362088) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768226848834) (lf 6493893499862860808200) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203773485287) (lf 7674737344151785357360) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7600842271574514024582) (lf 13087801408) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416622121) (lf 720650710592782344) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 8781289767206029213708) (lf 5436465223) (lf 5436465223)) (lf 974951)) (node (node (lf 10268876937) (lf 116558702215196) (lf 10268876937) (lf 10268876937)) (node (lf 8120639513) (lf 693635709898276884) (lf 8120639513) (lf 8120639513)) (node (lf 14430150857) (lf 8117261024846317568014) (lf 14430150857) (lf 14430150857)) (lf 3195139)) (node (node (lf 121508719730829) (lf 131956428636256) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341791) (lf 990895280101228604) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 107762072190996) (lf 6913040483) (lf 6913040483)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (node (lf 11879653543) (lf 837765199745728558) (lf 11879653543) (lf 11879653543)) (node (lf 1477224663142154308) (lf 8781316786604770230280) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175194289) (lf 108864268189756) (lf 16175194289) (lf 16175194289))) (node (node (lf 29139004497941) (lf 1080947480969371672) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564880044) (lf 1071955126732570632) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396716473473078771784) (lf 8781343810401557757964) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980599019)) (node (node (lf 10404369013426366930962) (lf 102265856147496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9224227824150620029082) (lf 1071938082557026324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8255152219) (lf 7305757407988951777294) (lf 8255152219) (lf 8255152219)) (lf 3244301)) (node (node (lf 105014166282395) (lf 774711505353768988) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356260913) (lf 13153894451) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443547845) (lf 7231916395095520575514) (lf 16443547845) (lf 16443547845)) (lf 3506491))) (node (node (node (lf 92919001325703) (lf 3473779) (lf 92919001325703) (lf 92919001325703)) (node (lf 103365905588364) (lf 1144030865128407124) (lf 103365905588364) (lf 103365905588364)) (node (lf 13490495625) (lf 8781370829800298774536) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 114362497499206) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957885309074) (lf 1026927929504596020) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 936847138179645452) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107586579) (lf 8117414146134136815628) (lf 6107586579) (lf 6107586579)) (lf 16980598973)) (node (node (lf 33537051025421) (lf 1409144) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900736126696718364) (lf 846775146974248992) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332555767837) (lf 8781641049076476379150) (lf 53332555767837) (lf 53332555767837)) (lf 3293461)) (node (node (lf 53330676293663) (lf 1144008873822109724) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171361) (lf 990906279244038224) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023753) (lf 8117504225823265783834) (lf 15504023753) (lf 15504023753)) (lf 3293509))) (node (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (node (lf 61027123585039) (lf 9298239993616737894484) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794255) (lf 7674737322161552801800) (lf 1794255) (lf 1794255)) (lf 8121131093)) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466519) (lf 1112485874513608718) (lf 1466519) (lf 1466519)) (node (lf 14832804037) (lf 130851279847436) (lf 14832804037) (lf 14832804037)) (lf 17114833121)) (node (node (lf 121506840682651) (lf 123158187999296) (lf 121506840682651) (lf 121506840682651)) (node (lf 103915996946589) (lf 1071944680231256096) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298167940976408625308) (lf 8117288049742616723476) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326241)) (node (node (lf 1008894837821505688) (lf 1134992876326813724) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1728707) (lf 15973376110) (lf 1728707) (lf 1728707)) (node (lf 200119438671972) (lf 107762877497376) (lf 200119438671972) (lf 200119438671972)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p34353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea7d3c49b00e23e960ca80829f47210c3014fa188f211cc2e98f9d8c7e189a7cdc197040d3cfe0a98f7b014a3cfa3b7c8510edd3e6603d873b1dbb21d43b48e9f866204f20dcc13d027e03ac76e81b89a23009c0344b1b8dbe1b9433b47898086112476d44bb84520a4a25cc78900f1103624f84bb0942128c23685811d3e126424b84b9081a00540048f99088a0134024804b1aba327458b8b1b1ac23e4c7cd8f9d029e05cc688811b1f3f141c06e4f9d88ea01dc3a18745104e1f2c42488250bfe15a42d784ed082d3e6e2c08f9a9f33125c24c8bdb1aaa399c7318bd719e2011c0228f991f2601ec3a1882710923e6c301440d892e12642c0840d1cce398c6788f9900f61d0c4138f95109238fc30183e71f371b3c7cb4f958db23e527ccc14f02e605846d18ddb0236141c056802d01b93e5e31d871a9f2b05dc30dc603085f3a3403d440d892e12642c0847508e6111421685150a32186c276840d0a42141c2828f8b085d208e7b888229f270f741f6830a9f2311d423d8f8f85a60b4401047899d1a180a217c47508e610b4353842f19fe39bc5ff8db102e601dc3a18745104e1f2c3c488250ad21b3c36c8e4707ce1c5438d85d70c9238c42e885e30cee01a437b8c8f06160cb416a82350419186e23a8473088a10b4353842f0c3635842eb85810a722ffc23d8473024e3de404c461b88e63e2a25cc49f097612e425084a308ea11cc7c785831c0e384469784450092186c2174f8f892e11cc7378e631aba01247c5461b9dae186c4c54f8d824601927c5c5d3088e3b6a74fc49f0942128c6a68e5b1c9a11cc024847508a23a7a7c4c10103ce01a411682ac9f0f1b3c301461d8e36187438a4f85904e1e927c1c805104a130423685649f033dfc120830a9eff092408e80689efb00b424b850d08253dee0b280769ef307040e1830a9eef086c7384f758b06131a7b9c07d1d1a18027b8c82710913dbe24c808885c70b3c1b482e29edb009c22f84169ed71ac434e860f0ddd3da616680d1064a0b9219dc2cf06753d9e32084ce9ecb166c38d4f638236081a7b0c2f705e6074a3fcc7f908e13d7e3ec87fc9ebb01e42608f5b8e8a1f2c4024f598b1e15ea19dc3b306753d5e23184ca9eab01e439f805b0e6721943994f4b9e960f9c037825911293d4e14882290c453d2e7a58dec9e2f3c5c4404f518e923d3e43b8842866b0b2419a4f4b9e9607540398071039622327a6c88311013d2e03980711b8606bc69c4f49814a04ea7a3cf3b00f13d163a487d990ee1f627a1c4ff08253d0631e84c89e7f04ec749873a9e7b01dc2038f3b8e8a1f2c3f04f398fce21943a54f379d2a023279ac11f00c91eae43687aa9e67030c16c47b991061ee2356c69b0d593cc6076880a9e233c4416c4f2f824a0192796c12504013cae27c86769e53046c06d4f278772189a792c0d70aed202e34d867f1d021aac78b880a9e471a3c1734edd85de3b743ba4f2182ea32ea16cc2c705b13c7e43e88069e3b05746db4f1b859a0ddc190868f05c93c5e44188669e2b0c7434d8f1690b33c5411d478f90b21e3a78cc7d110d721b443542e9859a0ba278bc23b0d563c563c7885910dd3c4e166832105c93c463d48868839f140c07141cb83960c0c0e74eff82ba32ca6b3c73d10ee1dea3e9cd6702c2364a395c72b0fa520ee40887ad90b220ea3b2c87d0ec91ea643e87a88e5b1cb43d682ee8f1b21b43c64835910620d2751c10d05de3a8c3b14d6382da358a009c6bd0ced002e009800b1dfd3c3e34982e69e1b04940344f0b886e2aaa784c16102a635fa783c2cf0d461b2433b4f05859a0b8a173c2cd05cd3c0e08f80689e0311a40334eff88d201a214bc88310150a5614a8301052d3bf62c7811b0322081a77dc407018e1f743aec8510eb93be62a6814685c30b3417049c5938a28641a58a229def0b3c36183409deb0b3c19d4ef38d1a1baa778c397079f0f3c1778ea30f993bbe0ca802b01053bb60c68ee89dd7034c774c06f0052020a773c6f90e313b961f583db06153b8e42287db90ca1f6a770c49b0052066c0414e7b805639ea76fc28105de1e7476ec86d0f613b6e1fe842e9db301bc015849901093b5e038809a9dab01e41548ed38e7a21dc3d04ed180e2026404d806700ca03ec1db8ecf865639fa745c06f1d153b3643a87908e4701e439f87230fb61022765c7411d9321444104ec787e616ec20447278e4e1e62762c11901b53b0e1f9840904263b063ef8ebf904e1e223c9c8770f253af6138808e9d77023c747ce8f0f253ae625784cc9d133a2403c4eb7895a18f42664eb5846a3ace21c8eb1806a016a757c26b049d3ab612380669d57144c32c880d1d5321f442d47e390ea1f8a753c78310ee1cc2752c6330c013a8e44187ac9d43099431782bc9d3f174c2174e9d820e07aa74dc79110ea1cea74cc03b011d3a5e25684cc9d2b1cec3a3c8750e8d044e089830a9d2721d43b44e918ed63a3e43b87489d1b212441387429d1712540424e8984223a1e39f878590ca1e12742c4af0135134e23c848109951346268847309a53a0e2ae86850db520b6417882c9d03135c2894e7f8d4a08941854e7d896a027a73dc499082939e61cc81df079d188635186211cef08a42ed4e758a3603cc29c423f848a08fc1854e73861a0d141e44e718b3e1722354c69b0d51) (ReplayFast.packedGroup 6 0x39b414e849d0d2e12242a68de11f963f44643900f1b52066c31d86290df2073417b83f113d11a5e24d849f0af61a5c0cd8189190e36a43698de08daf127c24d83c517d62f9c2528e6d00de127438b8e530dae408238bc49f09361c5c424c14f02aa15ec2a68de08e2f127c24e8fab190e0f1403786970daf15346f08fcb01391a5e24d849f0af615d40cd818909da36a46f080a50d2d1b4e24e8fab1fa206b41328f4905563f1c3b4469788d6041c21c8efa885f0d64253849f1ab60d6481786d70da61b3c252849f093a01c47368cf71c120f140b58fa90e861cf441388770f4a1dec1558265200606b40f6863b093e33dc3d282ad045a0aac13288490c022fac5f384a51cda127434b8e53085e408234bc5af094a127c73685b1205a155414e849d08d63fdc79e84890a961c5c31386f90d2d40be253849f1ab6125c23c86d70da61b3c2aa84a5093e0a7424e846b1cda33dc7298e09078a05ac03c87430e7a209c43b863b10921e943bd86010e2e0aac15685af0b621bd437c8265045a400c31381ad03da1a5c79e902d886a17da34bc63b17d62fa45f284ed0b0a20ac436869710ba135432c456d8b2e15b21acc3591c7d40ae7e187fc9fd3210c43b87fc8e2f1c5c7f486289ffb125c8104fed8e621d6643b87588adb12547f6435986b215b47fe502988c61342813c0451ff140861fd90210ae93fde235857b0aea053c2768f3c8adb3fdc2c590251fed10be2a6829d109218042d790270ada10ba813c3fb0afe106401681a08d2f173c38d83f105e20c8434b8676a04b124c7f650238e823f340f850218a1613f480447ed90da1fb280fc8650eb54076052813ea03721ac41550198ed2405e43a87d6a02b20ac407c86d101d404e1108292867b0b3c19e50118c8e13227fbcff71cbd3ed624d806f1f69403e0838f4903d21da443a87789fef0d647fb8ffd8db2398a7fdc63b0e213fde7fb806f053a126c7da8ff709360d643678e071ff606b47fe900ea00b00f401180669ffb0f142518d55093605547fe8f490ed221d43cf8779055a07a41168101020e40146414ffb9c0e126c3678ffb201f376c0c4854d201b16342bd4ffb8946355424d86cf1ff63ff66d1819b0b1a3ff23bfc7cb0efd3fee0aa849d1f56320c05281071ff621943ad900b85ae03127fdc76d1ff5402624790078bf617e433b5005807a008c031500380e20272800c3c503d93ede7db83310f2e1dbc09e4fff8a1a15fa7fec5030afd3fee23680a5066204fa7fbcff71fc93fe67c9871a9fef0a7431d8fe69feb0fec013845f08293ee641387991f713fce2dd86009fcb397c403c4a11ccd1d963b2880686b30d6471f4fdd814a0312663c4930b26132a1acc359093a11b47f28cc7092a3bb47ee86031cc6368c423817510a220842b385690b0213cc26584571c993f7624a806f053a3ed60ca8fde998f3ed472f477382020372217c25f13b10d666638e0702de059c0aa83c5029e10bc3b9835904d23f727d1c6c306793546200867686b301bc68d8d0b06b2354a663c42f0ee63ed47038cc70c06211c428882104d2354424a849d08da09ac6ab863d08c613242c0858b0ace354a6a8c2691aa1331e1e28fdc885f10bc663816b19e110be3b9842f078a3e8c43b87a10556180c42488270e8601ec1348c969fe3380c0b3816f1fe53fbe0bd8fe39fde020a7f0cfb71b22180a7deca29068a287a7d9c32907e138f616a82149c773e4c1024d919d9a21023b9c0711f6a0a747f28fb31c7612547f18fb31f7a3f947da8e3b092a3bb46c88e3d035a06f46e38f490ee6180c3e5884a9c7b12547768d91093a11b47df8e3d0c06211c42888210ad2159c27985811c6611742654fb39f7a3f940388fb5053a12747d9814f1fc201c47f881bd1bb2058c0ad8ff39cba3b846d04ff1829e01c47df80991cba00540048163010637647f7c477028d16762ce8f669f673ef47f28fb51f6606b40de8fef1fe13d262368f489fe311b476e8dd89f673ed47f28fbd1f663fbe24a859d1fdb12747ab4fb3893a3efc2368fb31cba180c1de8841108a211c43a886510a21da43ad88210ace16041018205031a05ec0808da11bb2029409f834501893fae08c80649fd309941de82aa9fcf097c4ae4fe5897233c27f1c14f1fbd0d663018029015a1534423814b10a20cbc3e3835905aa073a7f0c4951fbf096c0434fdd85561e8443b8fa2998f12e46634fb3893a01c47d94fdb90a21f1a7ecc33106b510be301842f198d3f5e3e587449f6b3ed47eac4a31aa93a7e2368e9e9fa7057c03d4fc589fe15da7dacfb5035a3ef40de8e3f0c06376c42088750ed23f4c7e28cf09fa701c42368331027a058c0ad8e631dc2368a7dece3f093a381c30183c5108621dc3d082ab04ca3ef46418fd1807a3b5a7e7c63b0dea18a27e6c8510ef93b7676e86029f9709947dc82ab1f931e447e3c8750f3d3b7676e88409f8b057c2174fc390ee20727dac4a31aaa38fc7da8071094212747338603097221044218cf110ea21dc3c887a1013a09941558251068e0cc431d8ddb02f624927e0c83910da221a7dfc0711f4e002404c4fbd9c0e0f14301884310ee1e847ddc23505593ee61328fb7866209427dac071093a381c1e28fb39f4621dc3d082ab04ca02727d5c06f1f553ec60398faf815a3be27d6c0711f5700f404c4fa982d6)) (q (ReplayFast.packedGroup 6 0xc8c4a7409580a606e431b8fe5093a1b3c3b48595013618bc5f38beb012a07047fc409b80e2011c146809a812b01c404e8099051a409a029c1b90c6e3f94317849d04a21da48108be717d6382473483c502de014c21281ad0e2e071c0e280951dae3f440238c870d2e0c2a04ac1c5038e06b45f58be7051a025418587350d2e321a39ac0230492018c033811d086a11846d48edd1ca51a5e5f380350e6a36a40148181015a048448d832101b510961e28beb17ce01c414e849d013a026474f8fab051a0a3c00a8009008a321c1858fe3030236a408384250652096c47c442584b6254a029ce0902de0f1414e846d0d2e1d1439e90310f9621dc0d688250ef6159c2b481e90b0213b4080825f12a60eb41f885390a660c9c23485111272321c02984248efb0c8c06d473588da041c0f4877b0efa21dc4288843103a1cd430285670ad201642d7858109da10d43f447178e2e37824bac1071b51220630287a790821e4643a8791049d1e660e2830a8ed31b647344251837218dc7f28071053a09440d68769204a38243d38e09078a182414e8cf70d2e05ac3a188270f920d6c197825f12c2254c38088808ed309440d681b90c6e3f94038829d0f3238242fe87690f4f3b8424d8da912ea1e9c6f0497582ce0f1424e900f1e923ee464347698d9e06b43b447998d9e09440d681b90c6e01c414e8e030bfa1e64770849b1fe236844ba87a71bb125d61e2849d201e3d247dc8c7e8f33380c1e28bcf179a06b47f2829d093a11ac6768fa902d61d1439e87cb10ee1f843bd81e9200204042c08ffb1f2e1be41f882f7039a15347fe8f671c9109460dc863700e2127404c801504a2409470483c51d3e40c40c48ef884a312740388099008a00f400481b90c6e3f9404e828f051a0994317902517ce2fac7048c8706160f141288ee10936020c6d48189020e37841a0833112ea0ca447e4251853a1a5c12f874312a6209c190879904a2253a7ecc5490ced3a7e6f0815506623f623b4ce09078a2fac5f38071093a11ac67b869702d61d1439d873d0f9621d443b87e10ed21dec0f490010202160474f8de10a9a3ff47298f678e46102c21a8f6686833bd41a085fb109140c624e8697200640be3a18265205b209c3cc824ea04b06e4810c6371cbd3f967f284a51cd9405e23480649fff208c3024ff784920c2a128c34d04a13f9e1288fe18e4e1dc2440c91312c625442b8869d07421bcc4ab888112be220c33f88670d513ee63b88fb91fa13d0e16b80c88f6f0bbc3ea87b68ed721dc3b54ecf910e36d643586a88fd314e42fb8ecf0bd91f1e2fb85f50b46176a212c46b10961fa430285af0bee17bc21a84248c830fec24b8461004e3d0a2b6c3fb0922104a1acc359198632dc0ab8cde86b30d640a9816d1b910d666fa81611b6906e62b681b906b212947238641093a12543e34641894a19047234fdf8e623f2e43b873c9f7f118c7d7c59109912e865ce8ba106153e660808f6789da14e277dcefb02c605d46804efb9a1e056c68f4edd88da11ac2798569080e208641088510fb93b4e36c860299673b4c1564839a02e1e423e3c5971ecd15b60dc856d06b212943e381b91072190614e86411fcd27a601e802500c5212637c828f0c5120e67378f9519fd1f1e0dc858b0f8d0cfe16783b3067d1f1e81281b88f4f06247ef47a58f4a05ac0aa816f19751e963d2817702c632ca3d2cccb02be36e2212c5c3084910be167833e877f0f1415541b986b2127c7208359094e127c6ad842f06b2127c14e81b90f4a0efc0de8de11f6a058c73447a5885e06e41ac849f053a11b41df81ad037a37847da8e690db23b721dfc42f037201c41ac849f093a3efc04c809d002a00241328fef1cd20efc6f0475b824e08121e1c86d10710efe36c8fe0837310bc1ac849f037206b40de8de119ee057c2368f9883730d6424f81b9077e39a40bb8cf6877f053c0388cf702be05c46f08faf1b5108c63e587a6837306e41ac849f085e212424f89e900e2127467b8be717d612e403d86cf0e86209c2ca87a50556099404f8047008a18ec7fc41b986b210bc038849f093a3eb4424849f190e0efc1e183bd093e33dc25c859500f61b3c1a4873b0e7a1cfc43a887710ca1da4398875b037237840bf854d0af23be410084ed014202b408080c71b5106e624f8be917ca00d40ea84a708da06e409f8231014a015c3e38da893d3129424f8e6c90b7138433b47c782020644100442f86b2127c2178e408da7216c32c442f86b2129c24f849d08da10bc4f48e691ab6382436c816f078a180c421884710ee21443bd87a10f8e20841af856905aa13b436981ad1df63f1c7e58da89df7127c2538efb1ab51c5e198846d0e2d3f661ad87c710a21e5c1294fcb818607a27e3c029030202b40714efb878a127c24e82ab055a09947e882351fb231224f4c42f06b2127c424ce691f2a33da3bbc82f0eed10be2c6842e8e2f0d6c09e8e930f851b5e1fd84611ef910be1ac84a7093e10bc6ad8603108621dc3d0849f1c120f1424e82ab055a09947e88235190d1b4e1e28fab1f76321a34bc49f19ee3ea4704442f86b2129c24f8d5b085e1b3c1ac849f0936382442483c517d62f9c2528e6d00de127436b81ad0d2e394c810854d1bc23f2c7e88c87201e36a40cd8ffe8d2f127c70486d7035a126c42483c5094a) (ReplayFast.packedGroup 6 0x436403b50df9fbe01da86eceb521b73f7c03c50d98e7e1ccc02c50d780f21cec3a38fe490fb21f439d50d5896a3eaa869c4f3018d3a5674a8e98a147009c85150d188be0192867c03d08c23cba866c07d21973a6c75750c989e6101a212c4250e91431e38e90c2a18b117473d50c38e7601f2860c59b217f1c6c38c86bd0df50ed61da86c90df53f962548fe4a17b1eb43d750bb84ca0aa285cce9b049d42de04c8045061542d62838418a167117420a505989524162394c3f3006a10e439487e1080d048e27d85050ced044e0918112a1631f84857cfd700ed42b6013850720fd42ae21287e4a15313b406350a78052038a440c5bb1101429627280b4a14711240218064a1431ca43f0509f8b3614e284ec0a502ba04ea84dc0f501f2008284cc74701191d363b7874d0119425e317822d0581425636786048127024c849ce8f049d4246348850ea11f0054032508d8d22143c845c6710b8142262e9842aa10f1f5c842c5410f611d6e185859b1f261d6a841c4471cf542062d78414a0ff117c209507d8086008283dc0b5004141e620980650a4210b283bc26920ea1d2404750758f2641ce134824ea0e31ca43fc506f9fb21022836c69320d70c94782506988e6020a833c7b11081417e82f824ea0cb166c10150638c023b8c8204915852a2452830c7611095417e3cd87f8a0bb12640158082a0b70fbc101505980663af282bc6fb0e2541562cd8536906f1b4c41b5053848e0b02828c27b049d413e2e18511084d4136259804904ca027a825c541027941261f786430581411e0b9807ca08b1754313504382f23e02820c4f3081540fe2e185eca07b214c30b503b9d26150409d80050f6140e62a0901ca06f118403550358b861bb430a5033815a051a818c497005a143420c502785163b5a812c23f0581408625885d30c4d403e019808ca0030a2c8014ff985163fc625a90029fcb00cc7e7c27b011d3e8e019808e9f1712cc024809e9f0302b406e4f7f8d920ed419e4f7784e23a627abc00101193c2613886189da3114476d4e818ba63b6a73ac0490fa939ce11e8243061539c625980490131220e24b8fe290fb1d1c43dc2691d3121de134808e90eb00947c0486d807a3b42432c6a71ce91a5e24f86968683127c1a0472387e61c8a2cec4ad0b39212625a884890c7165c7ab48618bf63f3a42fc0251efd217634f8f76909b056478448338d3e39c22e5c69f0b95173634f85cc8b8f1a7c2e345c98d3e1722203c3f3080d102e1f9840a88130fcc20445138d42144a418c6a11d011aae34d86aa8de31a7437846f38d3a1bca377c69d0ddd109e1fa8426883f0fd420f442387ea108a210c3f5084120be1ca8e72900f0b3c7d147f79fca127c40347d589623e2a3e0c7d50f811d9e3ea87668f9721b43fb475590da1d52394c7cb0e511e6e3e5879a8f171f2c3c547618f961d823a8c7cb0ea11ed643b87b4800f21dc003478390ee1e0a3f8c82f0fe1204e4178812901320bc40446d390fa1b4a38fc87d0e3d209e43e887a8f7721f43dd40a9910602a23f9c8270fe51f2641387c88e43219439047e790ca1f9a3d8c8750f611c7643a871c903321d4426465990c6196240bc8610cb11fde42e86588feb217c32c45a1906616823f9c8310b41151e40c85468fe3205c2a344718fea11c23f7c7f308e11ed63f884708f671fdc23847b18fde11c2177c7b505dd1ebe3d982ee8eab1ec417747538f5e0bba054c75301511c7e3aa80a8800f1c7c00347298e52001a392c725000d1c8639080068e3b1c740034fef82f6020c23b81469d33129c74c4fe3804e10527b6c3fb1ed93dbe0378f6e9ed70e947b54ef980e63be20a4c073029105160398144829701cc0a5414d80e60532219c3fd086510ae1fe842a812f01c404b4e7d80e239f204fc071013d1bee35186fa828f01cc0a344eb87fe13aa043c06f010d02260378088810301bc040441387f6104a05ac2d301690b9616682e49cef1a9473b45db8d4a176a218c3fd086110b61fe842c8b5b10042d6441187f6104220cc3fb0831105e1fd8416882b0fec20a420985a2082204cc07101313a160388e84810b01bc042408380de020a28dc6a70a35026e25a809a9efb0fec7be4ee180de3b8273dc3fb1cf53f663ec87309f8b174433b4fbf8c921c627dcc58f1f493ede2a58fd89f6b0ff42228f7c9f4b125c7e24f6788e611fc2bb4eef85060c2a429c82710a53b762de85bf0ced3aa625a828b0c4d1cf643b873c851b11a414647238b761c8a39ec73d00f13a7e398874900b2023408081ad03fd210e01f884298ff0f64428c2890581210e020830a903b01bc24d8fa48fd33b8c300477b80de126c0ca802301051d1627687168e731f2c39c46978d2e0d0239ac49700de3bba38bc511020214c234bc7fd084b3f2c03b43418876130a146c12500db091c035c06b001201b2128c4931f7d06e623680958db2159a029c053012a390204ec2ef0cb23aa43d740958c6e06e2029c1b90c6e3f940298095093a026c14e8be717d602740d681bd1ef237841288fb51cd2058c38b82a308da3eda128c49d0c5e2f9c1a08de1053a33dc12f815f04a21c5a04ecbeb17ce127404d80710c5e0a7404e8099051e005400480451f260c2c1468fef1bc20d04198825b12a10a365f3829d04be25844a98fa304a30a944a88939068a))) (q (q (ReplayFast.packedGroup 6 0x3b5a8eac6b10ddd3cce342831706a63cca8e9c043085a148c03251d187360f2a8e7c39907953da61c18f68867f050c19f51b986321aac8c9cf190795423631b8340a02b128c26191b1011d40068ce8340815339048dc80a918e51e363c6887e96bf0eec37d42ef8d9e15d2054c0a923260bbc71f4b5d8a76400232bc85d0c9f20f4409883085df10d43278e13202a00d41f984351d8e1f5c3f087db0e8e1f8c39c87ff0846108402c805b09820d0434f810101d208b418d821b0c5e195c8468b5d16be3a64046827705dd42362c084350fc6108428884230b86100c7768533211a17ba8e6c3ef0581472e2bb857f0a761b3c8b7c7b11082180a5afcb5f1a49405621a90150c9f3b1c01a87d70fc21f6c3f187390ffe108c21090fd00b2016c1a081050216193a88cc3c3101e20462e486550a25193e10d83f30c621fbc26d8513102220343d687a910ba172432782d91d85438e10e824ea02b0fcc21a8ec70aaa00d421a87d70fc21f6c3f187390ffe108402c84c101d2195e3d884db0b0e405428940a98152464c32b8ce0a0f31ccc3b94b2f906e2172595c03522dd195e71f8435237e195a39ed0792065195e39e803522460fcc39887e50ffa016421084c1020a078c03b8f3d0e7e44643ed8689081102a68c980a91c7d0cce2ab8406815310d405440b98c7e438a054c0b919c202dc39e803507e61cc43f2805900b6108c21080e90636043434f876301520a5c32b8512817333841f980b9165e0cca05cc73d006a1cc405c805886672cac39e80a9806a1cc43f2805900b61084074831b021a1d8c03c873b06661c7426e80a88e5316bc060c5c3045a17ba05ec54d0aed02e605e80c101721ca205ec3f31e7a02f486351c9891215da8e3c0451dc947163558f190791470e014819b011147060c09032a37f46f47ad91a6a37b05b403b5085a3461302177c2ef0eee42140db51bb824e045418550018d9e15ea5afcb5f16c218bc3188df9096a026c14590011dae011477282c1047e17941dd862aa13342643974333806a1d0c39d873f0e4e1f8c399842108463ac402c80e904360c6c08687630e5a0ccc12951b988ba38da8dbc265200546d61f78206a3670fbc16151b18ea220128d7c7b10ff546b63fd8747201d46ae052854120e146a60d7808ca34f160c260478b8f16212a8d2c7fb097d468e39c8804a3431c7c3a9519f806a448a8cec7e70ffd40ae815856aa33718048ccce8d00f1465e7ad8078a32b15043da5193893e38fa8c8c2a90122463e3a3879ea31b09a43c8500987fa402241cc8391d8d462e00a8068a3130bdc17981d0a30f21143c282109e8b129c21c900f1e8a10228c2c6931e0940f681e87b29d833b042044eb588723ad280bc11f202d460e361842e9d4f3a9c10851818b5e39ea833d06722713b0676082109dbf0e7476f517f894a1ed28bec73900b53ad675a917b8b7641ba8bcc793049d45de0148499222d45d62dd840aa2e700ec253808ca2e314642164773880e1dcc02c516f8a7e14f421c842100b203a48b7477389da1dca8b7c4070812108421184f10b3e3aaa8b6c46900d5445e22e9116a2d711747be51418a0e45027d5cfab076e3f428b4c7b1103540262589008a2cf09c40485101829644040a3516588a621b625980431db621b42165137808644da75ec4a91d79458e24d81890105458618986aaa2bf09ec74c478d8f1a08ea8aec30705251b2e3658ef8a2b71f743f0875d0e7245568aa80c69fb300d421c8fd8a2b315ec2bb868d0d7e19da8abc4511d01455600080589fb343f47ec90c8a0f30ecc0a54ebb9d7641424cec03d089212cc83c4997930a265c20e899c812709ec04951539e9e3a928a8c7511049453e8288e8f1d3145360d784a90122185c429874ea297089c104514980663d228a3c03321fa1cc4397876b0e8e3d228a2c1af201d450e27f9141888a104a89fc02b093213fc89ec45d082544ee01085a9844e16a410451398b763a9289bc4551d013fde1208ff6a26b04a408b830a9ddf02647778ed6a2670c9417251318ec22092777c3b71ddd44be056814a8d97071c247814b0d960cf2896c413082a44ae2de81228f831634772871a8cb30cd43e08658a2530bcc0e651278c0a1b3c892c58d0ae9448e0b290df21f944862ed85eea23f12d404c511d808a011c1854799838e1e6288dc5430a8a13dc404c809102d446626b851309ee3c7c40651178a0e104a88ac7b7102a144c418853d0ac91d362a081af0e9a04ea08ec11d1085444e31485dd0c594446090811106153a6e1298e9b00f5443e74780909e0700947814f81830a3e02886c04d06153d260d78f490119442e05280c6a21300ec25381af02a61096212808ca20f1834300510581420532881c57d029644061d98806a1ff00cc02c50fd820e016284ac57d0b5e4252740c4b11d0143ee01180828177083405d87209e773cec82050f98eba1d0287bc0db0d2a037287ac4b501363de47d65027896a409a879c0db01ba1a5478250f18d260ba2877c42304ca43b62e1862690fb21f403c4e3d89da101471e80dea1d708fc2fa4f9f805a3e7a86dc23521b63ac279cc47f1f7103962118f391d31037e072800d01bd43a602484b31ce23b5c1418f7907d2439e0938206a1cb153c33b50e39ff20a2c04d81c303823de411f83e9058143861d88806a1b3) (ReplayFast.packedGroup 6 0x128431884c2a66b14742154e978c8a3a5a999c447015142d601690b4a66315340bf8fb8a65f009c2248412a287125c8a151ad894646b48d3532d8fae1f843ed87470e721ffc047805b0542130a05ec49b01794cae864810ca3fb10e48fe5329805613fc93253278946469a8bed17d0fc14c962cc84d0a64700f4813462b86de4382312c62b09021892990c0ad02891e9635a86da86b31e941ac531f8d2a035c899531d843a1834419531b863a1aaa98cc31f14914c5e18e86aca62b1f4443586aca5eb0c643564db587424bd243fcdb510fd3d4e7a691608907123424180711ea60a5297ed2fd10cd4c4e07d81d2a6231d0c03c530f81d2043278cc6811e314c3618a930b8d024712984c67b0d550b6634382d8a60f0c84982c68f1e094c0e06881a0a6033d348ea52ff8d6a0cd28b0c6b10de13c6678c91609e6f128c79b8076a5fb3d34378424d9d9a093297dc6db104e21a2887c4a9221e414295ac4a925693a1e7438212a37319ec8dc52f98dce15ea86fc03321be016a97bc3231e1d4bd635c86f0a5e7113474052f1806e00e43aa50ef894e43ba977c3810af94bb613282c09e271a5406c8f12914f22a445380209fdf06f40bd8fef01060054975c473013103e603380f91fed3cd60128f34a5d30cac18552e78a0614e2972c091231e0aaa971c2a9062a0aaa970c4e10a354b7e16b896e80c701942f58062a5bb1ba433b52db886a4a5a96cc04900414b5e3a38876a5ab060477452cda0b209c496652d390ee48ce3a39232a5a3128c43b52cf90ee4b368c782a8a597160c262413d8a820cc409e4e9d82d23a72951c03508764a8a265c59909954a8e9518340a5930c9417052b5a56a023a963c04300cd4b160068088a4bf3e8c10c8033011a016407383a324bd4b0e2438020a5830a2c8eb52bfa35e12fa95ec0370362023295dc11f00d5426684c8058a57306b408082009f9f00c47e752b7835a0ef40f652b58e9e214c30c52b38c2e4ac63cd8854a55f12ac22792ad80863b6a93cc4ab24f14aae0d692a98202160410252a785ae25ca952c4a30066130c951d1a300b53a1601e8e849d17008c7454f9b87c63e6a950c46f000a04fc19891d30ee14a7e0c98257010104fe1988163027d4a7624d818921f54a6e05881bb028d4a6619182e0a52f01247405295a3ee411a206c4c3081a131a949c4a11cb54a460138416a51f0b241cf87b6a51b086c945c59f0b953e7625a828b1f394a260d9900ea50f128431884c48e2f1cfc399873b0fc600d425280590e2e1082942c4a1098549c644386f0a1df00ec3a387e321de023a3d9c3310f66474e3938252871f3b1c3ef87271ee216ec76182530c0a0b5419786cf071d46de23280230956474c938413b8a82055c09d507f8046126483f413d9d263b3409e824d035a46da941c637098a4a067f48600a4ff10f42035203807a3f467e88fab2405491e22e84ff248d49f687188329f5f124c7d7527b8956162c93cc44b099549de01a8422a4eb165c26852738b2e14e2938c495089e132a937c567215f42bc412526d816613aa765cecb00f549ae76f8252a4d303b44185267892a43ea886c04b2219499624c8412817b062405e52638956146a930c8730d55497e18d8ea2883300ac20c525d8066128c842d08500b1496e08f8538a4b3219429744f7806a10e402c44d789ae13da92bc049096610b2844c4b1211149562228410a4a710f42605251894218d4261524f892e1062926c4a723f9492e25184c0a49305c403b5247892e1042524c67f0d5525564ac84bd12a9273e019909900b5073e16682d3039d0d2e1668a49069629441a789cea46b0124768434b94920d341a589dc94930b3c1668a5714920d5c4e84a59859e0b3491a4a538dc61c6a525ca4b14b229441a28a569497491c529834d1495491e1a4835314914916837923ea45f035c917524387ce080a920c1910a1a00b4071523f887a016291ec4a3011d48ee31d85f6a14f0b3416990a6a473065c91bc6e70af148d60cb83e70dce0e2a919c7fb098548c607b8020a45f1a54173522d8d62475436d8827110948ae7a688289de30a7c10c8ef0a453128c04852278946130a8f7d1ef098548963409160a44711a429b52219e8e101a90fc49f0985487635286a30c45486e019805aa433012c76d5217890a122c17f804f1f1d10a628d84290a713d062568f40a42b12843d852138c6e131279bc0331e6d48462638601086a16bc20b520f8c66180a906c02300c9482e0b990471d973b2c2b25209a3ea10dc903c7fd0fb243222bfc03b084515e62bc84770afd48161db8292a28f05448a3514d84e2453207cc0f901de0192901c06500ce088489a5201895e132a8ffc19f04ae021a8fec03b084121b6013844910d92676013899ca07340e4064834d0ad142762a0909ca3f7166c8fcc3e7040d208620388210ac947de7ad84c4a3eb10dc8d351f385b6036a8f8c035084147be7af8406a3db0fcc0b991eb80ee1ec439d5149820e054405280c70eae1d1c7499148a3d3002400a854d0312052c77c80890af60ecc1b78806a0d3008c8348fd0a3cf12d47e84f158cfa1aa2360c0551e291afe35f86c1091d47961d286eea3c70a3c8f0c1c32005477e21b84c0a3bb0fec24b848ea3b7126c0ca8576a3b31ae419a442f875210ba342c6850ac61b6a8ebc0490966)) (q (ReplayFast.packedGroup 6 0x184c4c74fd188d23f429f3c19f04b54f960cc8080a7c7008c01e80711fa222847c753e18a2214d29d8c5c327610276359809ca7bf099412753b7865e09529c2c4691e052ce666c88df270a2ce29cfc18302954e1624f8637270a4d863fe87d91d8d4d362d78600a09b03bc18550418b023e5a7c8c46926992ce6678803d00e20ff459c80231f1e45925f1c637170b16ec3f44b39a26e237c7c88ec695bb15043d94aad835a413246fc8df15ba2b845568ab108722f3a556c43d086e2ab2570c4b3273d2b7646f86a7086a00f456e8ae11712008c032811f167216ec9ee87df208245d45f184ed26c12b7635386a5086a00f4218843715ba2e148028637045a461e2dd89b3a30e180246fd3b71366237c9df53dd8b764eb67b893ad0c01434e0ab8107014a434a9edc4050ad1237e4d988df0fbe1c9c9ed53c9846a4f229edce29086a4a5c7578e6ca76f10d49db9005045a237c3ef8ebf279316ec10853b7936633da9d6c7271d7e0844150824e936710f421b89b3275a320a9d9c54127b54eb69d689b3a76e26cc9e489b3086e33c27c8cf9119b14ce613291d69f231f7c7b8913919fd26ce9db93b291bf100c038933905fe0bc417e86630ce64edc56f8b8716de237c5578439179a0ff40248f8f005217041258b37025608d42dd81071365237e3398663059a10d42018071007a008c0328f8f1f2243ec08f8b370b8245d42dd88df09e60b5c9ee8bdea76f10f421b8ab90ce6198c2018071007a4edc56d80231f1e17049e3c5bb11594ede01e807107fa3e3c0118aeca6734ce49db93c7277d4bbe3c58604a2df18cc8b74f839f8e060424d854d23864bbc7c153db82ae159270fcc650872387a9dfce5f0872321a05ed3bf0b1a1b743718f2b01794f1e9db843527b640147e8822d096a4f1a9eec19f1c814f1e71493c71cd94f6e9db8cf6a0cf0fcc83353d9848217542fa52378316163491b53d78a824b2c9ead2150ff54f4e965903ba0761fea9e8c80325954f3e058814ca79b1e9c7f953b7886e10f499c93b719054f2e0c4854d0af94ede99c93b7279310d47e884b5086e388c21b93b91ccd4f1e2dd918722714eee0c3825aa76f10dc6789339a76e4eec99c53b984d64ee29e1cf710c094ce671493c3190e18cc11a85bb26714f1619a87bb0ea54f0e21a92971cd94f06056818101b94efe24d8189277b16349d453bba76e10d42598fd119ed4ee61278d9122714ede9d993ad887a31a421e8435252e323c25086370966012476d85c327594ed67a79138a40b39c490291d6a76710d42598fd100923b6c2e1929727663362959c26b25663aba9d9c63719fe12849d6c26b275a44e29d8c26b0c2d3f4601e80231fa14ebe0c09320a75b185c40c88408dd34ea42bb86e91f6d4eae9d486e31f6d4ea62bd85790a023eda6dcc16b02e235f26b1c28720060eb415f484d909a358c0b281731b71358e4268d631add4e9e2a081610acd4e9600a814ca747011c77753a1809239c40e08eeea73f1a943538049086535de9cf817702e635da9cfcdf502e235fa9cec15f02e230b29cdc15f06623a6a9ccc2870386025a9cbc54118994066864901921394e561f48245058527a608c89e8a727465c26153918d4a10ca9c7c4a523e14e3608390fd000203129c5c5411bc14e2616982cf02954e1e04c81c51ddd4e1621b84c2a707201c0a55133886e487a872c693023644ca7f5c55121c93d7e01e8fea898f101c7af84c6a7031e6c402537fa3ee01da1b5c36b06594df68dd81fca16f3de485b537b8d4e03ec18543918712050c1c84ef1862a3bc2896c45d22593d260a88f488e9b055c3a6530d854a4c32887c27b221d47a624d91e8a3eb127c8fa5245887a4912784c6331e114de62338eaca3fb129c8fe413f8a8204fa33ec67d0d55485e17e92168fe70fe43f945a187f2168238fc2cb0e3d110e2488442a6ef0e6c8b0457f894e15fa91cc595247147fe24d91fea22f00b488b51d9874247628f1c4b523c5450601691408fd31fa420451c38936470a789c3751e254c1e1bb9306a4cb00ac932441989321062917c325245d3da63478f68a6eb16042bd5373a6de130a9b8c71d0e5e016a9b7cf5f08114db623485f6a6d70b24129535ba6b641429b4c4ab089e13329b3c4ab1f5d21d631986168377210430240ff8086114c781811f004a02b40bc90f701b6217c782935110ea14640dd80fe90eb010c42f88751cfe1a9c2185017804a405a8f9c12123e53c9e7938622a6cb06fc1ec8202a27700941fe8073015a44ea79dcf3b208d4d8e3678606a6c316342974f3d87e63cf29afc4f322e93dbe0158f6e9f6306147d8535d88923f8a9adc72726214d6624c8ff4a6af00d491f5207a40e469a9aac49f087649da9a9c4930b1648029a8c17d066e06fc0a2527b892649ea7f5c0251fd54d3e1388ed4a69b44d4034534ba5964d267ad91bc9e5f00f4797534783863fda9a2c02708c23ab29a1c25b1db11ef643587bca68310dc7635075a0ea1ff299fc14708fe026299ec7850f29470623192009d3f00cc74f5155819a0082881c04922ad35461ff8d508d97003400886ca9f07126c0cd80ad0a9a440c8e04773815a1dca3b0c583087a13cc08381691f061ce43b09154a21705448855281a5020d0299dc2352545110e255844309994ce613587a384220aa43c287a2a66f) (q (ReplayFast.packedGroup 6 0x140c46f940aa70700349c152ed849e4bb4108406d823201b2a35c451131551a61309394a8cf0af41f18260a8cb01e47ef90fea8c7099415c54618ffa3d3ca29545f8d461c62a2ec4a32725516e367861aa8b3081c0778202a8af16bc79d543b8b3650eaa27c6490962174ca279219287e08faa2ad29b047d514e3188602a8a318c4300544f8c925102a26c7190e36512e35e83b90df53fae7f5814ca89342e403c459d89261672a23c455258d51161468c28a88750f434585f6a8770fbc03c87431ee250eaa20c5d30be950fe14486f90c4950f62fb85f50b461702a1dc6490e361b3c2dd8604a873098415d5437835a0802861c5d30bdd0936198815f049a430aa1ac0330e621d2402d8fa325db08b4976543388fa11d42674f2b8a023caaa18c049085950be32392748d3b1a7434f8614a023191c2fb45918b2240425e9cae117a51fa631887e8a85b18c42509392a17708b485d542b89d6401a88dc1850af140f62a0911a80a7014c81e8e28a8433e4c85f54178b361c62a01c0ab2805502e2c793ff8a0615e21b3c367100d4f7608d858f032215e4100930701bd4f2608d8503282d4cfe1bd8200a277146c29a4e3b859a03820e1c54d0299014e71d843d207a31a481e8e3b086a00f499f84b315c210b428c8053024a3eb40e1806a80a7014c71d903d27924cfc2598435007a37b4718863122761d0c7b88ff2a2773b6c7bd80771b16054c89d8dc283ff163c0ff53c9a2064cfe71d8437207a388a915cf170ddd1bc6378922b0b0d4b9e8eb82651da948162508616a3c710dc21e8c82a07b014c03c93dd0e851fc608f92e6814f029c05287f09fdf16bc91d4e3b8e46014a70fc1970af132268dd820091d30c8418541c383862e447fb48178a2214ba25dc5af0bed0f7e8cb921e80a7205c4748e3b086a12eca15805307be376470f43df80a6205c71d843511d250ac25d8c8908720f7c6ecc0491bb132269dc8c889bb312cc76d91d7045248121efd3b91cc1014e40b8e3b086a23a4a158fd109760f7c02991031c3d0f7e624843922063762029c4bb1c76205c21a88e92856026c8f184b507be002404c81c100a612d440b88e907be002476b82650b1e06542dd8881275a1b3c3ef85790eb713b48ba43df902e23a425d8e3b086a50ac04d91e3096a0f7c04c9003008a09943ad93c9267a093a3adcab1155e1d6a1efc81711d23e9c25d8e3b086a50ac04d91e30382014e0298193190e10e48818bcd179e0c2c8dd83df0b36081a029c60907e6321c21c940b0a82440c0294fd1a67e3fba029ce4100a61eca71dc4bb1fa238a2635c11b18c7063406d48e999ee12ee40b83f311d238ec21a843d086e12ec631802318d1318e7f78f2f1f4e318c63380490966440c8eb8edb272e31ac9ff82650b8618c481e44bba84210dc21e8435285a002401184bb190550b6a108437087a10d47978c83009212ee2598e7123ae3b6c0e184baa84310f421b8637096a10d4a108f2f2859208e4118606a85b440c641542b80463cba71dc8171c7623a29f5c4ed24fd38ee5f18e3b27d550a60d68e70a67f002400681bd02f64cfa71dc4b51c76002476b942584ca20e271dcbe32852011404d91e3172a2e448dd9425035a38eaa14c09b23c612d404c81ad03825092a13c18d040d50967d38fef172a2e447168dc3237640646c5818d0b363e4c10354238a8213cc0ae85649c77166c71d542180123b5c13293cca83f1b64303541d84d6417a16dc2db0659506601184691e5d23a640b9419087a10dc474541b9fee044c03548e9886a33c402484b31db630540928fad0bae01ac12488e8a8332f8c66c532b902a1d9c9955417832203722b3c6d902c6159a32bc0350cae016a768c4b31da1195e8f8842326ae03a432b51afa35e130aa0ad31f05ca1a3c2bc540d8dce1c6a474caf115da3de246fd30501bd205e46f88e9102e5032a09c2d71d853f760aa810705ae3f72a06d40d1c515046204940f9dc61812a06d3e9190d502e72e91031cd5501e1f987e316561ec2a02c4a50f614fa62dd82351d8113c627884ef1d55456e08390c909e605a48ad53e38db245ba40bc8e911be2f8c9f48817094238c240bcbe327d2205a5c2c6311709205e9b093e309851fc63f88816a7d3501c5f191031bda4fa49b091a71c4638b476385bb006a1f5c92287e30202041c8f88d8b0a22140ca02540984ca189209ec1630279501e5f18c68a80b16342995403815a07329fecf8727f950061358235055120de26d88369013202426b53ff8942323a9fec49b033615f2897c181225d4fee9ef91d6a7f30f144a95235896648d25c4c2970a2523a646f88e927f23f445c453f991d2237c5f18b94a7ef160425f53f5a6c2130a9f9c6eb0e2523a64748e2911be3f429f8c03d202d40b681687dea7df4eb43ef48399072093a7e8cec727ba1f7a59cc4b51fa123a646f88e916714fb62a09214a4074f5425f515d860645727f3c5bb1d81261e7f38138816302c401048e9804600f4038846900ca045c4c388e9240612d49f5cb8527c718c471848e98806198c3398f8f0b8216ec4744987a00a008c01e80710c6e4f8c450849d1f1e261c7fb53e9893e388a4c7c5831c592636191837f05c126262349004930f08b4261898b1006179c2f18f85130e26344c482a91e2a167c132821d10ce025c41a83bb0b92) (ReplayFast.packedGroup 6 0x532e20794a9886e2e1230dc58d281917c621b8722881f543c30d85f1081d302e22e8c0a8be310ec318933725024a8c3fd85af045a1f8c9aa85c308ba17c29e8c43b2859103e2078e08a06b0294863440f881e33da605c4ff0b1a192429c852f01e604ac1798329217d103e6d4950f0c36302c08394cb006a12941fa860900fa1cec39f87e30e6643f402b8435045a1c7405083fb083626240388649295a17dc2fa87c70b860c1c17a8047044e109c09580210a22103c29a4c0b9b52059401a807d0e7e1ccc87e843509fe01f439f87330e761f8c252858d29f1186ea8794f51312545430d8c071826302c2c18631094a4f4425f880308ba40d29e8c631094a10d49e890358c623dc4429945328a21b3c2d783e50c9240d43894c0b8c62304c60384a518161b64a2994a59ee24f4230dc9892952317431894a500f6186c7e595198d9e1ff4943858107ca192438d54a9931206aca5486310c922492a8ac989182a13fc24b84a507ea18c4a8a814f2396545e2c094e2aa2b01f4a89c7431ee25144a88c5af248d4e96127825304ca0cbc9d2809eaa1f5434a788ce91bfe10ec8cf8d9eaa1b262463d550b8876467aa84c711206b40d42f65507814a0cc4a82c7210f2a094a406c72729191c7e26e871f101a144a060c0c124ed540e48b92c911e95406056939ea9ff3dc475f872729fb1814109834d04a553ee638948d189553e601a86490a5e14e42888101084e015ca7bc5c3045a17d2a78d4f1220f50bc88346cb893601c48b1854d03121b2a883c4a529ea10e476387d70fc649dc76387df1ee216ec8838838a9eb262464354f38b76304479d8c84a9e350bc72944cd88c6192c266535388c64d4a25dc649097553be36c856aa82716eca0954ed8d1e0ba2867c027219d262601e934513113a164209450931326247428bc2a9d3060482e4989931201c401e94e929d70fec0138f8ea9d33a145e054e788fe0532a6ac45f1e694fde40193f69ddf009c22f913500c926264c48eeea963059c8054eef851a00f4123846900d6019c00694b10c9200f409481171dde11fca6a91350506025c15e82c1039a0de41b1814aa9631924123846900d6535489a82832961538e03c8f5b250d520616b82129d0f05c416b8e8700f93fa67f49450a7cb095c9f241399fc204e2991c2471e013a167428989848e2622742ce852646520467f4e8588063a14a408cf70b76538c132824f29cb3644a2854e3a9c610dca4091d719e1538ea408b8519ed538623485f4a9bf199c10454dd8356051aa6dc75d0f0d53662c18ccca9af091c8b654d5807a0a1c04b83ad0581534e0ac8dc8a9a311949a94e8588ce3a12a41c1bd290514ce3538532a99f0cb4174865d0d1e415a6b7c595040d1f4e3e9815f02ee35baa66c15302da377aa64c0ef039941ee104907aa903520439152dd86de052a742ce85050612bc99182470c9601aca3d84d10f8e148ca1846e18dc24b72a40c435048e01ac201803d0252045ca408ae10966532477754c792aa2572a40c435048e01ac201932329020a0c143947b226a198c3398e770b8217c632485f0a8f71a9432d866728f55206a6383e5048e5202a65c1651b4f05b46d354c7886a091c0358403298e2b8473891d705060edc12391352993198c324943ca3ef47dc03c54b1848e52c2a63d4c70c92091c03a94b0a98f10d4123932305061924a60d4ad0f8d52a6a5494c1185d4e769ce8c4302b230caa62c03321f9508e1bf80e0a55313e42754f57835e3d5c09d5019a1921f74764875d09e640640529423035a4aa406351df893e477aa61cd61226e3552a60d4a902e2314aa5ec2f5297952fe8288c4ea4e713b42319272a97b0bcc14d50c3a1860abc81054bb815a05e40a554b9891215f2a5bc4a11ac11d963b2810ca44f128c9259227011952d690e94b4a86f05e406d509988aa10b20f1c1d903c64262913c581286d3a86019921b0946489c047822d1d410e3619786cf071904760128067023a01aaa04c5c328114de69bc94ad00821f1aa5ac30b050a0b04a59c3af0c514aee23492baa963098415e54ab80864e126dccdb91c810a1614294aa9c770b4c71d5033830640caa57ce99292b0994a4a52c787ca0b0a227c44f258d52b635285f4a81b0f94a0654ab85120c2a9a4d349264d52a60b2816b1865529e32584af04a1183674c860d0afd52960b681651875528e3259367889a4d9a808c4632021528611f82bca93f08fc2fb542f88c650baa4ec44d09561332474c2cd11d1526e03c8fcb0ffa1cec3a384a328ca403ca4cc1dd2495525e3f1873aa92b1924a454d6783d6359c03b54938c9217baa48cee50e31523e32485f6a71b05949c6548d8662094aa45c3e505755226077812aa90f0afc5af8203070a0982a33c5bb049e4cf41085053a8ce414a9f9c65b0cca1a8c9f95485837a0532a41c17d03f9520632482c08aa7154c247547f8a7605329cac649272951f63678388a823214c4019336a33316eca084b5ba332181a5accb5916b60c2a831c5bb20c53c8e1c68f23070d4bb63938ebf0b764bb2a3dc5c10be551e600b800f00c951de0218430a8eb163c0928f9aa10f421c86454738b26124c2bd509980664262a38c6a30c49347668e81591a1951be2c08206a7ab4f5499b546d84ca170c9024e1f8b1e387aa1ac0791f9650d246fc11b0322))))) (q (q (q (ReplayFast.packedGroup 6 0x2026404804909662b8431884a113121c8c7bd84350e863f2ca188edb10a61ff42e185d7098a481430a858104ca1bb47c580fb15723b947df4db9805e18c425080a31b721f046cc8ce31ef605943a18fcb1ee2214c3fe84c3098a10d42c086491ee6180c2d786cf2a1136e63e08d9f19d230460838049096618c42508f7b02ca1d0c3a08fcb10a63f343fe84c3098a10d42c08edb0b86481430a82650dda3e2c0d681e9077a3efa3e0c43d170900be051802f1b4233b472481650b763dcc79d862f1cba163477c940d1c8100be4c4802f00e20ff457084b300923e3c6dc8c39182231dc0b28f7b0e4653cc2dd8f730e8610d43178f7128623b6c30285d70f8136e667b8989005e36e47298da90b763cec7344db99b72394c6d4804909661c8c21a8edb0ba20ff403894310a2a14647bd87411f9a1cfc80f85d720f62b8402484b3086a3b6c2e883fd00e23e3ca1885150dc2059408385d7031650a40f582090b0200842bc80a1215136e61fe807100923e3c2598e411b7201dc39f8733203e3ea46cd810705ae52c49c680a1086a00842d48eda9f5336e403b87431ee201242598ae10e4610d4a188edb0bae16ec30086050c5e1f0636785190f813be62dd8e8698ab10d425d4b898a2a4aa25b4c79906160a1c04f48079dca42fa051c989033a317440380a2897f16bc0548e7a894b262462e40a39312067462e819d014602dc25f84a5033a38225b3d4531ee2200c1a044bf833a3332252c43b006a12941fa8f5500f21cec39f87e30e664e3c02c80e906361ec408684db17121d8a0cec0a3094a0fd44c4819d16ce3b8401493e516d253a462a84990c62141c85a92650b5e10d430084bf10823b34a7d44bf8b0618c425283f528c212fc6218c85a7da1fea62acc851c822b746244b6996ce028c0ce94f1094a2624a8e802927ca26245b4946118e52da67708f4296cf06740518b6716d210d4a7a84a518aa01e43a18f711b1f51442d7878698ab3df44c48c130c621e1c2d78c53a94a18025b4c19d16d250b440445478f6e151a5b4c989033a321a5b3d4f1033a12944c4951d131218c49c98b8518192d8e25d94509013262460a419d833a201e051917729e2103e21d951e833b028c0ce840f0f0e16bc3f4c63125011e1e016850708ba105a207c19d081e4f4467445c588fe15f20cec0a30b8a53c467b8035094a0fd403c87430e763dc439387b10a7606743c3816d0a8200d41fa8253218e0cbc050939f1bc11e1e29d82530e3a0cbc0508137273e377a0cec19d0a1a40c424b90948b8b028c72094f119ee02dc7d487430e4e4dac2e28435005a53fc2d787868b8b3ea439f87330e761f8c3a18727006a12941fa938f08463ac402c824f04a61a842e28237020a1c7413c833109ba46823c3c507082d1c7e01493e4881f028c8838439006a02dc252840f234e1ff43fd87ff0fc61ccc9c7871f26ad103e05b8439094a0fd431887e9266e16dc2d887fd10061fec7a787930fb245fc42987e328a64dac93f869d271e1acc26c88088147363c3c3840f1312028c40382571db252a462a4807985e314c16b8b630b5e16ec8628c5481471e1c6c7840f1b0210ec5c28035094a0fd44038ed916d22d945b380a31bfa46ac6db81870c920f940438081058611cc0048245270d2d9e76c849b23fe021c0c491a4900f10ec5c28257100e028e21d8b85006a0fd40518df705ae54545b1d4510f171e2c10940a396c62d9c6f88dfd05ae05d436c9453108221144238ecd0e3a1e147ed80a3049d201e24d8257087600d431884a507ea501c82e8083234a00342a6814b1df20cbc1d98253100e1c9c9fb857aa80f095c01a83f5031244fc8d2cdf12a0e36da38fc10507ea45fc00385410e3d3d0e4c48c8a9b3b1ff43fd94070ffd363e3c389891b1e10ec61e840f0f0e2624a548d8f087610d46ce82571db231ea6cec98918f639ec2d79451108a1e1410982d718e5363e4c4840f0f0e3d0ca5484a5234a363c61d8c351db2095ca308c329b1f52a431884a507ea00d41a087fb0ffe1f8c399938f00b204146c782571db236749eb871f0e41363e31884a51b1e4a04a8ac5af2189363e6ce94611b1d46964c494a90c621294a9091a520ba31e4a91816904ae19244ec51a58c62548425283f51312549412b81871db231e4a8a8583234954964c486312a4231cc3189521094a322ca30c63128c1548e3188c7918da51862c186d928c212faa03c7d90e66501aa90c0350682468c87e4f438f0e103c4c48f43087610dca914f43881e1e1c4c495211e862e1489f8c34a01b0fac38d4f43881e126c3c383f51e864cdc3fe8f4f22fe514c29d86cf20193d0e20787872a422e1431891ff0936106c4c4829d029e062499b87fd1e9e1d643c99525014a549c30085af1cf6106405484ed1e85549ea468c6caa4b44fc6225523a27e31eaa90c7872a3f18c499b87fd0ff63d3c3f193550b86514495185af045a524aa8ec43718f5545663c93ed18891e1e3c38e088147028c1068ef106bd1e1e6d4840f131253c482e8ed9029e095c6438e41020e0b5c86285af04261e1c3ae9514aa3713b493255158196543e276845d24c94aa605992a8a82b0c94a0a54cb88ba523a177cfb705dd4a562c19294881f103c20194cb29e153e6324940c8e5300d421b87fd0ff61ffc3ec87e30e6610249aa872900b5) (ReplayFast.packedGroup 6 0x1b649534b438e4e414247dc8fb16f12a3639d873f0fc61ccc22e842329ee016a480c14f02e605645b988bf168523ee5c888fb151a24026cece9d035a4f7c7c54a8d951a12dc881802f17fd2a366ce8a8d08762f5a6cec98915720fec0388d9d005a3e3c0188aed005a0b34169850701c2038c6dcc101029e43626cecbd7151a2bb48cf8b3c9b1f363c553843b1759363e21e8f0a920323ec4808b90951b262455c49019782262455c876915d923ee5c889890cde198c16682d31b1e0a2c7fc902723ae06b400488fb12022a348b18b3d17e64f940c08fc70b062e9437580db0a521b644d14a8d8ce6198c1678a8d166a2c845998d9d167647fc59683310b823be2546c66f0cc63b849f286eb1b722a345a38b9b17322e746cec49f23ea055c81d4a8d858a3ea41988a8d169a2d245a9849f1b3a47d27d4c6730cc60b3c4be86d90b823be45dc4db995362aac5528ab307ea127c56e490191f624045c88ed904ae126488b905d227e0692480d4e9167923ee5c88d8f204e002414591d7131219bc33182f105fe02dc0958db909323b6412b88fb22c62ae45d28bf30dd6041c36c890a91f70b347d4810711f60b5c25b8b9b015210ec4804fa9859e0b3454d8aa512d30b5c19889689b7326246c790271b723fe277cc5bb12f136e600482fb05fe2ae40e68bc122c61d845f94d8f931201c425b82d105a6363c5ff8ab9033a2f5c1fe8049004200ac0148bc1167a1d846058bf29b1f0bec17f81cd17fe39c425b819d17ad304616882d307fa41f2605c189117d2da61fe82d105a6009483e49bb8a0626ea556c03d29d526ee012811f1c7526e634387a4917f15349c445b780f207be7469450805f16dc0f7802f014633c44c48c830c6212849a588bf1cc63df421a942c917f1da4726461182ae4f4a2dbc02f03de16dc30884471efa22fc94387fd1e9e363a404c5af28a1184602484b3088e3b6c2eb943107fa01c40168f8f0c121e1c28c85dd29c62b842c08ef88b6f07bc3088989182a00bc0f786110b6e20224dac003242916de67486311006214c0248ed10b8648141328f8b15da1ff43ec80b707e610f493f84090b5e16c42db89b5197a071c259845128621464570823f291d26d625086311006214c34e87fb242a2bac81e4809a66e10f467446118c22465c02484b315c218244c49287266e160455c84351da21924a1885d7101214647724611a32e18423b4c43d0e4518462598451286214640248ed10bae2b8431884a10c12130c943843d0b022f043248ef883df028c0f78e5e89eb210440d86010aca16bc276841683df07bc67b442982de53ba0f7c02f03de3ed416e94cd00ee1d0c7b884b3088a50c428a80491db6141c01684170bc2168c2d783fd00e23e3c7da8ae10bae16fc2ee8677096650c428a851915c218242148e4109ea148c7728b1b0e261bdc16d830a89eb12cca18851915c214e4090830b07a62022214c7690c090b76259844500923b6c283802d082e168c1fe8071015a452c01041ef809212cc570802f0c1207bc21482dd299a01dc3a187411ee22f9c7648e531bc239a43918ed108a2175c2a094310a32192477288090b021594202860085bb2f9c02484b315c23b4422885d7286214645b481210c920b72214c1ef009212cc57086090c5e1144a188edb0a3210a40b6816b299a2f7c72085d71f523b945b48523048a0b6a214c1ef00ee1d0c7eb87270852394c6f08e6907e6150430887f8885312cc22894310a322b840248be71db6175c5b481210c5e0b7602484b31db6175ca18851915c22da4772824505ba0cb20f7c58d03dd0b7616e943c83df12cc22894310a320124768864915c218242eb8be71df100be0f780a3005e36e467886311312368c2508609252a302c73141ef83de36e40178989187a262460a8631094218244c492951816322a0f7c1ef1b7200bc65780490966111476d943115c22624038842929c6160c6d644298a32545c21441ef805e36e46088107009212cc570863109422624038844728623b6c2e189b9250e26d4401880502d20544429877f240a18541328f8b035a07bc1de84b3088e50c407d86ed00923b6c5708609131201c427a8ae51976071c11f9030937313d445f49b58c624a1c40188050efe214c0f58aad240922fe2c18cfa89eb146431884030aaa10a492384ff0b02148c2ee85e113724a1c4dd88bf136a1fec33f9215063a1aac26c88691e3e13d2214c5d10a2a10a26dcc989190e36a46dc8cf6a063192402484b3088e3b6c2e885d72862146428a90310a463ea26dccdb90146397a3e3c23f0f8d36e67bd87411f9a1d0c3938165020e00bc6dc80490966184483d81eb035a4f7c04f507b8966111ca1885150a32012476d85d115c218244c480710b0210a47348f951c820f9432488088c2318441274db9809212cc01784471db6170c7bd87411f9a1d0c4298165020e36e430a86170dda09947c581ad03d607a41de86490b021c62214c3fb092e491c27f85bf085136e601781071b7140c618585f70e260cb42df8b1b05d13ea65708ef99dca20226dcc62f009212cc2238edb0bae50c45708f7b0e823f340b286090a322f9c77288090b0207ac0d68098901342fc38c828707763e2a214c42902560bc47db86770d7e15d2017c02f014626246dc8c7b131230f431889891012303c0b285bb1ee5)) (q (ReplayFast.packedGroup 6 0xbc417e829d04960bfc11a892f16ca18dc9518bad08a2250c47b812b0332429c77090c50a52160c4a248f7859a0b4c47b8107166600a40cc80da926f08d449c492b80fe11ac495829d05f60bc41f882fd049624dc11a82cf059a24f449f8345128124de5cc892f887a2f8a495c29d05f60bc41f882fd049619cc33182cd15422a941e289370b822602460c351142d22ae31d902090ef160c941446b88d624ac03f81a1007a223401888771616128c83b487780fe068401e80310932230424f8637275a4a0c3a788030b0621dc455492b834211ac01e888d00fe24bc5b58afd10f64eb43a7446b96d211ac4958e3b16e524ae03f829d16d211ac17882fd049624ac5598e3b833e4172495c07f05fe0bc45b4892b025608d482e88f7033e041c59d493b88765482235cb6912560bc417e807f053a092c0d082fb08d62a8411a863725462dac024829112762bf2495c199125511ae235905c925318dc951446b85fe0bc4095807f05fa0a741258b691db20684018814f030e0de44948a9b15321504052863708d610d42238f7515561ff427ac3f5093e1ed2235c6370b0600ac73d84f50b5e1c74235928298231dbc84e492985f60bfc11a894111ee076c0e68928977310ec87e4b6980fe2d2614e9342915722ac2614a6b846a2afa4b5d18f077d24ee134893a926f2504105896a925f16bc9ac492b8a0e429a487ca9b15320cc416b8a6a91f71e2c30248c18b5e3fd203fcb9111f601fc5bc48aba0f62c42446c06f2129068603783fb00563e3a03fc07f162d04ee283926480ff01fc09d815300f622ac25181af0e761d1c046803105f60bfc09681c900ea2234013888d004a19cc33185c1118224ac4878933056e068449a83850bfa24da460c6730cc61704166892f1266082c494488d912222347c748ab827606bc03f81531e6e2ae20f8c43b293504ee03f813b00760fd40f88b5488e30f9437541f189460b3c1699031029e01ec39d8747011a06b4460413b96aa04ec03f9031029e07c439d8fcb0e8e1ff455c84a3059e0b4c79b8fa3035a09940e1814d17e612242c192cb17ae4a1c317902117fd04ee03f813b0e7601e20f8c14f00f904ee09d807f1f8e070c3208b4908061c8c0f88435048e523a0e1c2cf05a6070a09dc747094604ec0468bd717e601fc2518b55008606b416782d300e60534a758b690a762f048f68b3c827701fc09d8003006211c4a75807316a911c603f84a308e22d245dc807316d22ccc94a8631226e2f1a238c4a303e216ec17d82ff059e0b4c4558b6908e20744460447196a63cec59041f18ce6198c2e0413b80622fcc5a6807329d62eb43918435048e3c0ca479457166901fe339866302762bb4037847103e201fc0118c111c7600c401d94eb1f1e17049e38bac9c7701bc0118c1117ae128c3a3808d035a008c5f9858307ea38ec81d87fd1f863d3c3ec9341169212640428257168e1b64214860509da16bc2dd8419169138ee16782d3118305343bcc53b0f6101fe2388bf302762bb4238877903e201bc251866f0cc60bc416882ff05a638ec0c0818702561bac4608031007600cc5558a99154a0ff4010802b00fe293455348c18e8e0b3c169808d035a053429d8ab9174a2cf436c810711821ec271dc13b16a91de68188b53153641745a48761087a3e2a0f8c47115da04ec251872f0eae1fec40d81f10ef240c45a98a9b0b06494c82e8b488ef3053c3bc8b53156606040c3803316762e7487e8107086a10f45dc926509da0b5c065477996aa4c9c21a8583029e0bec17f82cf05a606040c3877924ca13b42b2853b1f691de62c184a30ef22ccc9298a988ef32f042c1876109e610a455241f18ff61f5c2388aed00de04ec0118c11207640c40a78181030e07c43bc8e3b166a47d45994e3b9036128c5e08583241213cc2148b9a8ef338ec5e841f188be1e0473d92650b5e13b4123806b020214a40f88b3b29022e720f8c81b0ff61de425182cf059a160c96581eb0ad625140f8896f12ee26840d98349261940ee037802318222d4c5a691f5169224c624c8ed920ba42b4447c257034911c6576813b18162d5209dc4a3035e40f409d8ae502ae150485a8a912076160c33a82ff0ef21fec40d81eb264e4a1c2b28101086a2bd42769137227504ee17d82ff025a07240d784a3111e029449885410e9a04ec001876f08e124c603781af094624c43a3914522e62acc5e8909580463042498c151016e01bc0d7812d0e5e1f5c4988ab3004630444878bd1034a095c76c8e3ba6822ee2498c033020e451c8a4923f086a13b49328bb8911f01bc0d784a30cde198c16882cf059a0b4c71d80231122223c498892f004200c4046874921b22cec9f286eb212a2e7286cc4a3232938ee71d8b3b216a2a6271dc1af094600a486c8ab30b06055c2a0903b0ef2206c0f58565020213b471d50d9a16a2fca862c43d22ee2ee285ac4a3035e403c3a480330a821d3400287b4a12b0d3449b503d85f60bfc09681c9207a2bb20e7c029039d40f68ff903d035e0b3c498507d8ff64a1a83dc4370c822c1281ec331174940ee3a38e931ead40c617d82ff059e0b4c0e881449f8f0bec17f81d09f6b07440a64fa9893e46fa7c5c58315f22c84993925d00521ff408087d927d638ea785d141167929363398663059a0b5c2dd85c11499073e0cd81ce9df3) (q (ReplayFast.packedGroup 6 0x1d1c7688e3f011e391c13288aa96e74f1c71b849919c2125c72190951a8650bc72084a316e6391c318934b1bee50c625c94298d9e4fde1f786491ec92dce9e38e370932338484a8d43006650bc72084a308f211cc03c873b0e8e023c1328b731f4238fa5b9cb7300f14f1e84a8d43285e390423c847317522e9421e93c71c264fdc31786311c8e2d2471f90ef0fae3b1a9fbd42f1c8210f425193f4a78f50bc7209333887a4976251863720ea130a84ad0951c8e11e4239942f1c82497467093331c26409c1458031009201e471f8b738e7610ec3f18b72a66750bc72080791f961ff484691031c7d497684a8e47285e390424c849b1c6e390c0299027009238fc24f925ca5a3409c022828b0c7e358ca50525da85e390421e8ba9174a3b1c05c87db1bee1ffc8d35095a85e390492e909519c14976a178e410c6212849c98079086a10ec3a18e3f10a6475ca36919ea12b126471b843d285e2e147204ea78ffa15649434b4988a2513a054cb491c2631cca178e4117522e9484a862f0c62391c9688e370152350c9998ea707de37dca4d8ce1222e44fc6ca8e43020e160c92e4ea798e62d24709942f1c8242543188e4726662e945d4862f25a238dc0548d4309463a9ca1a8ce0a66750bc7208ba9174a4f1a753cc73174a2ea4a178b491c2642543178e410c62391c9688e370152350c01984a3266639eca2785af1c7e10ec753822d05820994976d093011d3a9e753921a8153409c14591d7238e011415f82c1015208fc1308e7b0df2178431252d1a85e390421e8ec70fbe1f5c3f087db0e8e1ce43ff92ed285e39045d48ba507de37dc8e38d43094600cc046949921fd471e813809b238d4256a178e41169231cc9688e4727ee4cdc3fe8fcb1e9e31cc5a48e13212a38dca1780790c0233842d793331cf54fdea178e410942384c84a8e37086a10ec71f864911624fdc20a91430b5e390c300884110963dc49f68fd71006372c03c92cb19c237dca03c17b20b94fdea178e410056338403c84b90e861cec7e58f710f621ff430084c50b5e15649238e42a5a331cc5a48e13285e39045d48ba525a24f1e21a843b278d4b466398b491c26425471b942f0c7e4ccc4c55095a85e390421e8b851d8e391c3ed87ff0682130c71f84a32582350a5a4cc73285e390414e8b491c6e10f40298637212a350a5a4cc73169233849f5942f1c8201e439d8fcb0e8e1ff41a08e3f088e3b4472387d5252e00c49688d429da350bc72080791f961ff41a08e3f0e761d1c3a1885320b2350c02491d728da3b429f5d42f0c6e3902494c2351251421624f843b21094f967528f511eed4f4e79382909d2b09c474a53d1895a218a9e3d44f1c7d15b6016856c8997124426553c388b23d028e0c4930b2647029d0c44d1e814b5e96b873aa2cf12a48b3539f88ae4ca2868c02721a14c9623386472649423e006908ea71b04640c781fca70f003400a80669e473a5403c43d5a40e0a4a1d8c2f307aa0ec479150b1a162102a2b6c4570ad9132e22b84ca8adb141c2b653838a9a06142bb4efd9dfa064406f930728154b662d784189d1f09a4a2442559d1e09527abc76b0e8e3d5a969c0431db617840334ee983323ba2954c6331da54a3e6da92839e2e489293fc0090825498631b9227a59648263fe8f4f1da5473e31a84a109891c5e2768716a14b06bc8b94cb780f64f0c3a14b2f81ce4a3c93041db83b6473a0a0c69f0b3e2cba078c0ef01e2026207accdf194e057465b40cf81ea050406790a4a40f3b5c1db8098a3db10f476051db831a43ea8d2c4b327413ea621d8fa881ef13a407b80b4a34306242a6849b0b1e20742bd9365270542062c692f88f371e6c1295001a0024d52820d0810c5e18c458b904117fd3ed60808fb4a08301fc1f780790e861c9c7e587fd0e761d1c127826500fe01d48d08ab928ca00cc39f8733243608b40809227057609841c29041249546861239052a10301fca1d945d160a50b403c83df163a1d0c7e58b0b1ee21ff422387d50c0210340049080a33f01242598eda81bf064408d80dea31f00948c7519789323bb28c7c2cd05a60464a1b514b859a0b4c794513b89463e8a762c0251d89037e28180dea20f1144a204c63859a0b4c0148c62a1db01fc635c2cd05a600a463550c58a76476a853c43d24a246c482c5095894600cc969507b85ae25c232bc7ff0e661fec3f18656a07b08d476a503b80e20b4416983fd25b140be0bf88be9f8f146c82a4fb589da427a7c5c12508d2427a5cecb53173a25a459d4f7597362cd44b48b4c9e6f26240294387859e0b3412b83869c7712645d6c17b21f52dce24f83df084618bc8764b6b85ae0cc45904b698a22040482a438787c60e1a5b2c02b15d92bf67e482a892d30b3c166896893030bfc28d446b8a0e038a03fc07f130201e47e587fd16ca11ac8468ab888d72bf423591d717ad2d9603f829d096e11ac0298aa117812bf64c08aada05e01e2550c071155911ae58b807f04d201fc14e846b05fa0bec148825d1299250e135894280c3018402f8020930311ac57649458c4217d24a1c269163920862c1920709e611b44104941886e2f8a47bc023010911ae47b888d08d62f0403f829d096e014c31b8be3279a10dc1348b0a91ef11ac03f829d096e23dc55380530c6e2a54495c269279923de235807f1256) (ReplayFast.packedGroup 6 0x4c8498f8579064a38d46db91850b76266c4bc8933134e0d3c0ec8df69c6b461420c4db79c6a36dc6fe81551ba538d671a8dc502ae37c2a0ac325260936de0b781631b6d26461ee814f282a53c44c880a8a9e302a40ba816f1b01264670681671b590f761ee94768abf053c4c8855ea9a739040ba81631ad951de192906b28ed524e8358325075651de1f8947711d1447e148911f05254c1e1d681cca0d71924983906b0a5a1c441928f050cb60b3477283db0cba461411f94930baa1bea790c0d125911f4e08d80f59e4203d43e9817329a503d679080f4a9d7176c2f9506b8c9241aaa66c70f0af152e623c94b8a0d741ac349865b059a17dc1ed823ea9631a8c38854a5a8da17d2a50c6a3075e23a2a4cc3ab0d4a08a447454778cb6046c1724f21a8ee3c84650816319593c860ad8f20a8ef05c43e9546d844e51b219ec32507520cf4782546d8456088a4c8c5630ac22642a30c6490e21268e29685f6932b1b6465b4047808e0a0c04b442f8d8610ba19ec65d0679247e2af89210aba247a2afc927132a157c4d14e17a8c238743188e16a8c318dc3198e54901703b418e880aa2ab149476d851a844703548aa421f8446087aa2bc6b91e9a09ac8f2525f886a546a8b6c73f0e661cec3a3925ea06f049481b4e85824a45b25d3d3ed1d091df6035908f0efa2e9a995c1250086114c9064eeb89323baa842c4af10c513be24f8439006a477c84287fd0ff61ffc3ec87e30e66101c8f8805b09de03a418d932b0a25039601d84a701c9408e8de816d2045510625190752425436625181af0e9a023400290d90e914ba625a803d01360194033920701e24ba210fc21f0041509e30783a50d563c5c379525b8a0e496a858c5bb216140ae1108298a033057480c41ef8b0640ac8d3407b83de01ea8e4c47923913bae77592648b4f169c104540b9e9e18126c8c6051b22094a2d5c65d0cd617022a9c01f041219c433585ab0aa525961ca839712c950163048e76a64f0c04179824a9eaf128c7ab9326a7d745cc8d891dea15742ac2bf50798fb241e29eec1bd1f594d9e31e9366a0fb485483e4f838a063e0a9e3c2d712d94dc67f49286a61300d48424eab81d23aaa0ffc12503fd4a562dd85b69cfb00ec8d548ab80d6019c0209134842b11e445540c5842a0154062428f851e39f290fc5510a9e3b72788c32326090f3e34f831504360f3a1e6c2cd06460c2a175c3d105d60f3246bc47f09021b32468c6811e224892466c8d7119a0a8446852118ada04aa902c0430892009c85180670a421784a3b51a587ea00d421d9370a343126487d4eb1846a3ac26c9c16d02ca364a1f6c59b07d926e61a689b883b70c5c0ed517fa3fe46828b2d03b22c906760ea819ca2b3140c9ee50f395c2469207fd18f01fd439e1fa917e9e1312a4784438783260e1a39ec0ad0e7924060b289009713153c5c4486d954221b2827c1912815410e00491629f1b0c749844b6f80fe2dba765c48922b1391e11a8e889c8712648a04e3f8dea188a71bc1bd1ce1384e1f78f649b2b47c45b4cb6900b1350e016811b0a0e410a670c03318a709ec91e4ba98236509a072c6290c4609942e180e4974f423c87943ed87da439a5d2c63124092e8e1fa9404881b3b2c3a18fcb09da3dc43fe921081532e8c6ca942f1c82314c670840d1a864f1c72380a9226e38fc01d94411c6e118425190ad0a0e047c239847900f21cec3a387e31d3218ec1328535209e189a5d1d42f1c82515c7218ba51bee314c670816d081a350c9e38e47015244dc71f803b07ea510471b846109462e8c5d39295208e18bc31b873b1fae384c3a387e3048e523c95e85f50b5e170c65b84270da21b542d0c7b10b4214f47554ba5881a350c0548c5319c20a347478e12881b510471b80a9081a1904721440d974a2ea405493c71c8e510471b8027081a10d44ce8df71312384c9f5942f1c82314c67094610e861d047e58f711d921ff40b692cb0b0611b42b284ed2421267601e8f8d21e9103605489891c264faca208e37285e3904a308fcb0ffa103490f899ca8c3314c03c8ce0a8af02a4a2086411c6d26764ce8e3ea883314c67093c71c8e02a4a178e41226e17c471f53c798a6338405493c71c2626249ad8d42a78f02a4a178e4118a6338431a93c7286e38dc1fa807909721cec7e592150ffa190494385591c8550de21b83dea78f38fc6298ce1285e390431a84a10152115403c935b0e86350c4298dcba762467a629c0a9278e350ca178f371c6e12647208dcb1312384c31a803d09423fd42d78c52a78f372c054942f1c824144766884128a216bc2dd93591c6d3d5e3fe8f570ff5372e72380a9278e38dca1b8dcb1a85314e05490d1024a314c6fb543793124d0a6e5d42f1c82391c05491371c7e127c1fa93c71c6e00eca1b8df7232e38ec3bd8d951b9646ac72154379c8e02a489b8e3f285e390424f93c71c6e12647fa85af286e384c31b8c53815250bc720864118a6390aa1bc0a9278e38dc2308ba9174a18fc123934500d650d6020803f226a21467728850a78f50bc72080a91e6e350c89b8e3f268210dc3eb8be30fc6384c2bf863f048e170ca7050958986468c87f4ed18b8608b45b9c45d0be922ae2fd912c815331cca178e41015211e484a8d43094600cc9e38e37093233845b98e1300f218dca2e873b0876)))) (q (q (ReplayFast.packedGroup 6 0xb344b083471181258616782cd13820d144e149578df61c52476c03b094e09c496746db8ac21b6a475ca2d0dfa1a044998a3091d30b3c16687050e1628ec5148a1f251e28da469c2cf059a28641a68a22912b0b3c1668fbd059e0b341a48353142d22160188f8e8b23124c2c847a384d21e8a43fd1790f411646232859090df3cdc5508bb290b30fd42538e7c90174a8456e47bb832641723d2c23513651e3e25192ce8ac741742b18ed88af3544430045638326096a2afcacd15b6157c2458ac28abf3cdc5508ad2891709a4849887a89072b7c5e68f231619102e5c38bb300a64f341348b0c86eb1f540048447211211e42fd8413082a138476e43618746039c39642df8066128c03c949b22da3d5211dc7930f6a001c111c13704a5035e21e848c81ab00cc92240d18c9640a202fc0d106e60dd406a83250f4a04ac06b805f06c20ddc2af8957122625844a8895f0cfe21fc4c8421f98ce30240b98c3083f73d1c20540d589160c9408f8f0e819b1b346a8408987f6170202fc52901a20dcc1b08707112a27344e8805f0ac6022406686a5141e297c52e8a5514b63e341d0860b2602219a066c089112a273402f856313a21c1c06883d70a520dcc1b088e9042e033402880d482af3e3418e885881ab283c52f8a5d14aa3e3418e86b10742219c4378f4d0f1e1bbc319823a819b03441eb88e906e61c3c38383e50112120c0fd848b0d260c94095852d109a5292044c895139a017c2b180d107ca14a4245869306e60c9497b80d5019a0224125884d11a6087a044c48b023e4bda02fc0d107ae0f94294848b06ee0c9404488eb11da055c51992f701aa033410f88e90496199c02f822282af03441bb852901120d84539870713cd0226068837306c20ddc52b8707011203441bb837314c902264e889cd112a1c1c38780d107ae07ec245837306ea0d0c1d086b90af2219c40586ef110a1eec8ec815702c20b7c4d588e912c64bdc11080d5019a18944d18089199d26ae349866713aa2b2a4b1c70f12c50b7e4e6889502ba055c383870f01a20f5c1f281fb064a0b343528e7f11d208ac16f812b1b0614b49ec480b81a20ddc307860b1356202c5349499150d26ae0688377064a26ac16694991cfe28524e8c9cd112a1c1c387852901a20d841bb89d713a2219c7a689db0ac62a2c6da8a7693b72a046da8a7093af2a242b18a7c93a3034429483770e1e1aa433f867b14fd273606883750e1e0ddc1b083730e0e27444e689f913fa27ec2bc886713d52736068837706c20dd41b9870713a2276c4ee89df0cf61ad41d089ed10ce3d343778f6b0c162734a4c89d693db1aa44ed49eb8cf61aa24f3ca85150615e4433931693cb19fc3544895864a2254787848a92c714b42fa489581a2033406a83e506e60c942968963023e092c44a8897043d258e06887070e1e0dcc1b083770686258ca4c85f493ab3dbc2e0484d87f610042e04151909a275465d8cad02a2332a245d22f091527864f08f1d1af127860ab81691ad127564ea8eff194527560b481571941274e0ae8cb492b7008c040448b81a20dcc1ba837709162584489856312ad233621c8722891703441b9836106ee0d0c4ad896112be122c341887e8f4b0f9c068448d89464252245c96112a2257c33d87a489073d2c24188cc85bf034416f80cd01aa0dcc1b08377059a1a94a4c88e9044e122c24686cd1aa251b44668f4a891b1234961448b8916121401049c7938e29124b1c963129a0e744a849c7880a290a4b1c94d12ba25844af89630c1e19ec91642238412088a272c0f7016a139429749bd86124e8a48fcda71af9157e2af891e934f10f49c949a388f611d410f40d1a0d60c94068830107e2046c96442a19166226415088928de31ac41d386f093370e9c8b04991869e1e922c4c6a907bb406c2c3433da0361622068c325260a03420d2c60f23c9034683580d104c606920eccf5310cd06964c8931f03b20f7406881a52942274c344947707260cf24c8c3dd01a206940ec906d13a915e67a68db4867b27744ef89db1d9e45820d2c1f92605034679080d1263e069438594cc834b0344a4981d913224c7ca3b839329420cf42c6857913ca27d478886b903492646068931f064a1604982857890170c7452440d1864a4c1406841a593ea27844f589f313e2271c33f860f24564c6a068d2c9023e0c94835824b059a51dc1828f9307ba07641d694a120d60cf483681a501a11fde7208c6d087638ca068c325263e034471a87110c76404431780a90fee202c36c89ff13ce28044fb89798b8a3c52405cc8b1cae39a421e891c8fef040421a852508a21fdc40586d91916395c7348053212a3572405c9ff137a272c4f7880b13d9069638789a281a303440d243dd9e420f72499c6a90b8b3c5c6da43dd867a51dc1d6932125910766a3b83ad2926528419e8325029e076438783dd264205140a482e50a46005423f84890cbe1a4c2968629085a176c2f643dda63e41aca50949303b207ec387870d07ba17140a792c901aa02022e2d06b04b50f760a78359297224cc23985c483b3053ca3b83ad29265284835833d263e0f744c8932103b20d642bc91c91ece1c2c499c62904be02a44bc899b126632d40b58db2933732fc0b58dbc92f305540af8cc1199e24ce319826b148d076619e9477075a26441ee9415029e) (ReplayFast.packedGroup 6 0x2d3c0e481af15ba0cc45ef8a05039e0b5c59b447ba28e497c8a44443832211ec76c825708862f7c72081cf18162cdc4b48b4e88f700ac24c808504ae19bc2aa86630dd612640c882cf059a110c72086d912e625f416b8331166e4b545a742d180fe0b44576802b093206841c387351dda020c018814f02f611ec2af90830b5e111c93284ed173a191c2518b168c8f19bc33186eb00fe191c5968b47285222dc8d546478db2181442288470f0a3b242b4854129022c822afcb0b17a22e6c5a684a3101511ee03f802b0932020c0bd8eed070e40ec7ba43cb814a0d2e838823b0e421d243ca808d026a094a168cb6505a22bb41fd80711f1e00c403f8fa7232e2fcc03f83871fa22d542a0849f07ea46ac3d98b2c85a3106c03f82fd05fe2bb40d0804f048e40da162c5af290106463248190854f10e438b922085270a4c03c429980f23a3475241918c8e06445f342939fbe3aca0c8c1910c7618bc17e82f10bc6179c2f5824b00fe0b4433a82ff05a60d2c14983fb1fea11cc23d92ad00c23f1a149c22d05260a6415382c5159a4a545c142c5858a157c1e586f115850f2e16283ca8abf2c149a78ad2853301fc3bd855f28320a622afcb8320c62e2a14cc663016e19d403f877b0a1e157c0c9817b05fa0bec14c82cf059a250c12d8a41147e28f44e38b6b1731157e33180b70cea01fc3bd850f004601bc16882d3010611d4030909e869708b4149807f06961adc2af8c6b1679157e162855f159a2b0c56986f1890644e235bc0531ebe2cca2afc2c50abe0f2e03c87430e763dc47c2885328a6102c1e5455f80fe2ca45c1834f0b76053c03d434b85fa0bec16882cd05a60fec55093591fea220c14c847308f64ab4030825d0abe253447c894f12be250c18888d11f2a2e2a149cb97230e2f1c5509359163a3a3c57a419183220d2c14944838942210440c869d109608c43a382711e123af415592e3073626d497886b724e1102e250869d0e8e09c47848ebd05564b8c358839b25e249c21e5d13916090d2e742807e852718ec0c88b9105260d2c11a8abf152a0f2c21a918d10821cec20580791521102ea2891390b5e39ec55343cb952a41d499b434b8c7606445c8829300a629ac1a582350c762a44a168079086a1d0c7b8885328a216bc1e5919f0b864ce45d243cb886a19cc17e94ea869701fc11a8563154d0a9e0298bc083232e441498191046a2aba0c8c19110de2c320c8c62f03222f7c153864117650a9e201840a832318ec5f68b91032218bc138808b20c62ecc1538bcd09063ddc9ac87490b5e454a153c88d28922b7a0c8cb91052618ec0c88bed166e08d4557802513762f7c1a58b0d054e2ecc2309447161a09c45e684831cf616bc9f2434b807a4e12153c5bb166e18ec5f684a907e60b3c752884110961ec47eb853b0a822d3c8c7912f16de46f456f419197220a4c31d862f00fe0a9c52c902f0696053c0c8819516822cb45908ac50de23f4c03d8fcb0b5e1ff49428435046a2a644418ff316650d2e03f863b0c5e0a4c5c882a714b20b3406f807f165a1bc430186cf06960f2c12f46f180fe40bc590884b1fae3f4c56283cb8ef608d454c42a7854e2cf21a3c8411d9a3aba153c07f054e0d1c0c780a8868f43b4153807f069e0d1c535434f859a0b4c762434780fe0d3c1a386cf28a6212c7eb807915d90d3e11a8aa4868f0b3c16683e707150a9e03f82a7068e318c08c8a6a868f2fe47ca8af4854f0d0c03f82cd054e0d1c572834f029e01ec131820b129d0d3e337866306861bac131834a868f318c08c823515650a9e337866306861bac03f86d91da621047ca82a700fe06340bc8ac927da098c46d42a7869631ac1314293972218ec317866f0cc60b345f3807f03aa0a9c1498343068e098c0ca818d0dd622541a788d30db21c1438781f516760b5c5108a1b0de2280a1a7c89511d228ba1a3c2cf059a282c5048345069a23a4506429380fe0a4c1a383e703260b3c166826b15ea0974a3e84b8868f09ac5d5429380fe0bf417d834703260a4c12e8a06868f3b5403f82fd05f60bc417f8bab159e12840ca817b17422d1c2a09067173200ac0d08031259e2c04550903b154a4a8c5cd42a7854e0b3c1668347138a23a41e5834d069e27021e5c2cf059a285c1ab89c2854f0b3c16683cb054e288c50b89c30e0a1c2c3878a2b144e28a451286b10d0248942b092fa854f0f2c03f863b0c5e1eac43c87cf073a21fc15348798e1623aa3e7c3cb0c7601fc3d582cf059a1f3c912886710f228341c5825a90f318ec31783e70e0a2eac43c825b142121e6a2b8eaf1f920a9a3e7ca2d0f9e28dc38288791ea628e23e7ca2d0e1628b44e48a370e1e26e42b08a348f570b3450c83e70f9d0f2e03f81d5059e0b343d583cb142d1f3e5d582fd05f60b34135829314250f2e1ca8a1d06324c541e547ab877a01fc0ea830d12ae0e541e587d10f9a1f3c3d5886b0f723d344139225117e1bf446048bf8c760bf417d82f105fe0b3c166838b175612844b08ba1137222fc46789cb168e04bc8b74961946e1ad416c825b066a05744df4957877a01fc0ea863b05fa0bec17882ff059e0b344e1896114520e2c4ab89631741255e1de82cf00fe07544b085950cde0bec4ab4963859e01fc2b0859b1449258618686fd1456289c78c91d0918336d451c4347859e)) (q (ReplayFast.packedGroup 6 0x24bc68c49a3896e014c6ea499182ca05646dd814f053a0f8c0e780790e861cec39f87270e8e1ccc4c8858f134626ac7cd8101024e01648798031006a409ca168ddc93571c8c68c49a380f21cec3a384a30066519495c808c932310d421e843b1696373c2c7824f21d2099468c8fe51bae18fc8108fa1211217e48e484e11d9525f67db84fd200e47724b9c635272525a6195853692c7508c06e496185ae514483080c892bf0994430494d87f6349c1fe8d2908ea11f44a64957862623424a6c43710c634aa4a1c87f05510b9634782e4921f02942a084f321921f5c3ee8e930eba3b2481c4901893e10ec8d347bf830e095c7b74777843a184c419439f81e6455219ac39f066a06dc3bb87be91f71f6c3ff87e10e721f5c3a38ea091db128c74f48eb848e4aea474c27b229d044e31f824718fe044a46dc1850a9a3ec439e81d091a7010c22a8068919f08d433a48c18876436a45fd2ab00ad225613d90932479223e01984a3087a4cb2446c7fd0ffe02b40c0802920f1221619382210495220e90381cc90f341bc90d45d9809a176476d48478ab2483a3e7cafd1d5d1eae31a88ec8edf1ff438bc7931d5d1ade7a085d3266919d631992cc8ce718dc2414347868e3a92337c4670c8f125475b456d89224f42298c0330ff61d1c62944c9896a4b42235d51300f1116e76c888f20b911660f091b888870c640f2919314910ede1db904c8677050c19d40fd81fa48c21c3c37123050bfe36c945285a7091ca2342d189da4b62089c113008200fca0d411380ca019c12081128537128c2508c9e839f05e40628bc082f305e40e1c19108c649d20d0c0d3025505e65f3817903422e4403f838702c206440e18aa5087a20e47f38265045a47320e1c5bb172201fc06286730cc6170463581610322072421a843d1b1e2a6455f81c3149a3a04861817b001211e404141c98b763b1c8cc8ec30fbe0d348e941c3859e0b34487417980fe05840628b91032219cc33182cf059a18c40bc81a11fa20e1c63585c10f8216ec5528a6f16d629d20d0cb9100fe50ec57641798c12058417e82fb053605e43e08a9482f318c40c882d082c305841468b9082c301fca178be6818b2e44062812f825e0a34221412f8322116c93a40c5957203140c881a1018a05840978b7882c30bc417f9210825f2e4402780c5025e11640e182ff05f607440bc81608387053c0b6890102a640c45a98f7d164105e617f8b91018a04bc17d804f03a211642488191059e0b4c2c084c9093a11fc0a68179237a1cec58b8b550e8e45120bcc0c503862fca0b0c16102f2041c0e1856d1675070e22c81910cea0bfc2c5825109fe498c29841799ace2c5c5f981af03862d520b0d1bd0e823b24939816d059e0b4c2b2853b0a8205345aa412f892206440e440c59722013c0628be700fe05845aa80790e861c9c09793fb17ad04de2e18ba4825f013c3a187270e76127c1fa82530f622ae409b812f006a431a0b0c2cf05a6073c0de847f028a400c0a78265217201f2062cb91088603145f3902f009e41040b08bf300ee1d0c7b8902f059e0b341698179029614ec23583e307161b3c35b926e88d7064433786630dd650a44fd84bd24dd05e681780750cde198c166817902fa1baca1480a9167a0b5c1308a5082c301cc1fd82cf05a6053c0a58145035a058454a8ab3094601e40b9873b15321d1c01688850119058623b843b02c22fcc0b98f0a82c32f4490b8173005a2cd2062cb910886013c16682d317ce4104062816124821c5c323843b169a056459a4161829e0b34169876f02c205642358b3a8edf053c16682d316a605cc590846b805a11aa38bc2fd05f60bc417f82cd05a6490438b80792286491c3a180090b5e3dc43ea945116b11c5e0ac8b3c8c8f2a6c0ac8a98818b2e4402787170c8e03145f99143248e00242d787d50f5503165c8804f20821c5c32380c5156610ec5e840c59722013c82080770e761c5c39f901f0e863afc16682d32482031454a8a9b15562a641fa803b014a1c72062c43b17362d3459a9247014a0b5c2d780c48e2f013c82087170f9e10ec3b78bd68f9f2964559476f8e2e013c03b873b009e410421a876f14b22c423b7c74709463e8c132804f17e613fc923876f0b5e1eae03d8bfe8e2f1c5c36783e303220bec2cd8f97217d1dbe7408fa124fd1c5e02780770e823b243a18f7120822d5402793a70d6f12f43014647809e410435b864715351ade02780750cde155433186eb00ee1cec3a387431ee2410417e82fb05e20bfc21d8647169a2be45a384a30db23e8ca29826516b23e84130911703522772323c5410cde155433186eb032250a493784bd135d115e22e909e888701fc5f342d184f6259a0e7c2cf05a652120e4c4571d71013e1688aed285e013a0d0c59908ae1342027c499005619bc33182cf059a013c1c387351dda020c7208bdf0dd62cdc0bd86d905ae2d3c1988a6c809f110c5e6849900562dbc02789891db2028c557808304ae2fb40a78e411ff206b40d08b4f0662094c3ca8797203e1dbc7ee904b166e073c5ef41a19c822abc5b7866f0cc60bc417f82cd181653a45ef86eb166e04ac36c810705ae26da027c443179a0fd40d082fd05fe013c58684a71db2095c72081c9181653a45ef8b3726b21b642afc2d70b5e23ea0e4cb0d16de0bec17f82cf059a) (q (ReplayFast.packedGroup 6 0x4a2c45d8271083a1c0c45288a7099622440ef91b9129a0d0c1a982031396081246ac5eb1142179c15788d511ba22b246ac89f0bc622bc157863b0bce107445c88b5115a229433c831911aa132c35593271122219c439902b106a1cac44c87771cf222ec38188a891bb0fec1fe85bb1c29236669984371a69132e1ff83fd099523562f1801107fe006423e839f00c51b061a491c485b3237446a88d8855f0b6414e840107f622e432488b50cf61aa4439872b0b0a170444b8693056a0abc44d889f11320c341a986708b0b17f445944cd88020ff417682190436161444c88af117639dc30491d485b322e44498649116622d47c688671e9a0b64266871311763dac3608898899b224c32488b3116a3e34439872b10d21ea420083ff07fa1c1c44f82c111da188444e85f50bde3c1c29685270d2622244518f3311350b6645c8649116622d433d8711099a222416c88a113ea177c2fec5fd115927d6324871b0e221b0423e83db07f6121c2f7862711df16ac37d46c18562225a2c2c40107fa086410d88990c4222ba16cc8b511260a7421a86c105b2086444c44cd9172192438d83ef07d60f9400f801d002200644538893116622d47c688691e3e219c14b867b08ea11f426689f30a56228425e8f8d10e220b42c2452b8a56149445188a50aba49a426b8891016e52222c2ce410db2161233cc40107f619e4341867b0b8223ba4f9c01100323c02476c315072a0d2447649f1872a0d241e440cd875e0332268c19709a127be22f925a93db00a49e045d9896217624f5c1791705279e2368b2a93bf0bcca6740bb8f0a02ea053c2cb014d277631893d6928b11dc9d5482182d22082017c1d5005d02f660580bc85b310041fe8944817f0d0c44d889705b20de405f888a873310f46404317843a2262066c487090a0c141d480cc821f0c5c1cc810f043222bc2f1889293b70db47bf41f7877607dca6449d787f60ffc34a850e93ab121c23e83ab296523562fe88d493a7020c12f4843908609ec1358d3293a31a8c35e8d50939b1d243c9948c8bb71d1c3f1860c844b08942ed460b915e182c45d49cb9e42226a4e4c475002202141bc8082938f226c1a2889c911f227c45c83531135195e44784070812128c32b908c938b0494234920c938713cc8f7490f82b6243a4e0c043213126fe13d9228937732e4655815d19e926de24b84ff24a91b3637a86cc910b3234613902718cd197e442865f02d605bc0b38cac89d70024006851509d611fc21648439c3a09a46a74823a4ca39ec27685af104615a2121c633269d08f64db8243047a210c77749b7804e117c45547f987e61fe21dbc32b076d26ae4d589d319ad1b6e33d86b10db507d61d681f507e11a163588684936b18cc2419452910b35dc32f8ca302ea332a32fc8851b26197c66f48859aee330a058c073007e02c21ccc0e707321cb2159c2b3110923b615283c88efb15c477943b38942480a0a1c14307660e1a3b3c3811e210cee1b6833a8dd300943be46e183f23eca338c397079119ae22f8d108ca30c7c074930f0ec61d9c14b88730a2619443554311a23a027a16cc31105b1043e34f821d06c1017e087805e8453188c11486288cbf05a40b78ca68b3b12647744593863e2cba269c6a70a6d0ede11083b689570f9c7b244578236141c22b4127894647da07ac0b702ca05646dd812701ea26ac255939d1892134c6208e8f0af2306c0298c448af301e43a18f710a9318dc2bc44d38dce50ec62284ff1c3d13462ca92f8895712ac0b28159051a36ea255c9ab01ea05940ac8dbb02e2053c25580530b1e02a437383e7024a11a482a8f2d0e2a0eec98944ab935605940ac8dbb02e2053c2ca86411b8a0f9c25544cb81f6146a255c125040d122603c8f5b242503e6013846101f10a9e74281c1268d07fe865807881eb049c0b281591b7605cc05b8075029e07fc07a8c4b024a11942cc806b040e134411683bd07c618bc6e08cb300f107fe093816502b236ec0a782a703fe124c2c99279188e118c9008cc7183612b403c8e95189d07fe2c9812508ca07fca688207075a4c4c29b42a7892605940ac8dbb0b26049c0b8814f039e0a9c24480a9168a049423284f900d651e426984d10bc6179c2d64489a8761904a3a8dc4854f3104a1d84cb1889049e0b281591b7605c40a789ab0956049c15391c11a2d0a9e249859323822bec57c84f9054e3454a1d84cb1a310a9e335865f0ce201e43a18f7115f22bec249859308c6268c7a08d191a46483c1538ea50d9e346c2d7848928e5049e25589ab11da05940ac8dbb02e202dc0a78d1d1c82163c5a88b4f0a920f8ca1d8f9b040651646e881271f723de423f89bc8a932d445a780530a9112ae4768159095637822a4c5491ba113e69d486e909f21b82255c9ab02ca05646dd814f0956132c86b8159135605946dd859d0e46375a265cf39099512ae21a84ab136e26d479c8cc6936b435c4da49b7886a124c2c98f40936b375c21c8ddc895710d42558cc693671a9c352842a91db23b44d5c15902e6378a476c17111da02a22a4cfb90a92152c4d148ed82ca05646dd88ed09fe48e24d1cedd248d264624b85490a963b74208850b091123b60ac88ed087a3752244c47f09123edc2e885ad002e3b6a476c16502b236ec2c7899102b205946dd814f134601e47e588ed1a2a) (ReplayFast.packedGroup 6 0xd0c1fd83ff0dce22d42878313016e2342044c40107fe080c110867705e20222110c2f9060a0fc20a8c4750022034c04180bf00be121c20083ff08fa0a74385870107de0f940e788a3111622cc34682030cee1a9490e81508407121400e86c30dba052c1ac40d3912e017c05f82211146034c101422180be1c2c11480bf04420ac44518889116622d444c8f13063e509c340889a8443017c1be822104c508a602f87011175088602f837d08ea088496a82291e261c04217829f9176226c44e85c503e908a605f88a2844302fc02f88a304071a340d041f5a44a22d20d0c3fb07fe15c428740bf817e017c3858701116622ec45a831d0cfe509c4998899113a0eac1b341518c16300a05fc4ed00be224c05f8701044a0544459860b116a19fc3548867106a3d340d088ad0bd2017c00c870d07fe11f4297839f0a71068611288af00be1c0445d883305da1bca0a8c70b00bd02fe02f870b112613b402f848707fe11f41fe80bf0c4617943869258817f1c0402f408985f60fc202fc08913e602fc04488931172007c0088019003a22d418e867b0d5621c44168151113e017c44581a1114e07942b0858683430d5433d86ab10d2209c38188bb07361a1422c88a30a52222202fc089112602fc45c8151113e22d402f88a90e0622ec33d831d0d56219c7a6937680bf0224449805f017e22e40fa889902a2227c44b88b50cf60c743558869104e0abc2c0861d0e2a08844ed8581113e22d444e86b5072a3a0c8dc820322ba228c0ea83a105ea0682110c34306923dfc44e4151916a22e433d808911260c7435588671e9a02fc15787051176266c4488db5113a225c23a801102a107d614f889f0e0a22ec45a83a5063a076633d81d90d5505461b1833b13a503362ac87b080bf22e40448893017e007c0088019003a22d418e86ad10ce21a44398f4d104e1cac06688a702a21c1445d899b1122017c6da889c80bf22e405f87051176017c05486db07a9017e04482af07f60d0c02f8291054a16ac19f405f875a004400e83211e0a0b841f881f50d2a017c06e4151803e00740088019114e022444988b5063a22e4157889f0e2a39e444889f1113a08844478151112d088632e80a882a311d400886c906d20cfc4e940cd817e0abc3878703113e22ec1cd83c9068619e205fc08908020ffc05f80cd112622e4459889f062a1c4c45a86ad10e61cac476889d1e0e1a4c11040cd817e03341b98896819b054405f8321059a0224157840107fa0fc418080cd13aa1a4c8904151912e0abc13180bf064211d477682e0817f02fc45c84cb01120814242801d112622d444d931b10d2225c413822912ae02dc15089c907ce0de41b1888b029622740a8855513710a8644b82af04b508a605f8089112e081415083ab113622e41578487003211f41a182a5069a22747bf833b0132447c1148294817f0abc45c88b5113602fc44482d906860a94447834d0dc20ea444e42d9916a22e426580891126226c05f88891f1a21cc395889713e60c74157840107fa02a44ab82d90bea0d5c389889f0c4219c444c4357890a11d400e89c906f20d8c445814b210226aa16cc089112622e445a8f8d10d23c7c4338297003e004400c801d0a5a1c6c45383e107ce14aa05fc089112622e47c688671e9a13340ab88730e5621a43d48897063a226c16c80a912ae02fc08383d1113d0b66157834304b50ace0298d3a854b22e444d835711150a46449889b041622b2110c5851171081644988b3054a227a101c01908fa0812044c089055e080c13188968407022415784750022096c04240899172080c20083fb0112198c2e08584811302241cb82b3055e0eac1018011003208842f483b700c9088645c82030b0902261cb822104060abc20083fb07fa1c4c310808905e2198c12585c108d217b2044c2d905ee1a1c0448389072e080c38983b904420abc00c847d05220e2c04c4687855e1976360889685b30e5c11082af0cba092a044c20301121ddc1bf82af08ea0044343408988020b6434980888eef0c8c1cb8221055e006494c901704950e2e15786c104ba0e2c0c3819303991976101865d072e088415780110e260ee4148901308d24ba2360c47500220db4343c08304b919e612d88968cbb1a8c38943b78442121c00c847d223e404c90e83b68c271ae42fed22b24490e5e101847d090e0e5c3148225117222ec44c88b3115e3dac44383c310d64c7445688b5244a226c2f5c69310990e5e10185eb075e0e5c45c45eb840622e444c88b3116a17ac459848708fa189c2f085fc8bd719ec20083fb0df6197411288af0d52219c41a931d0b8222b2112c40107fa08921cbc89f113222cc1518397090e11f445a85eb0c4e17842c245eb863219ec1da86c11139132e343867b11c10f561b2888a8743007c0088019003a227c45381e71111080e10183a10e0a22ea1d0c203117218ec1d083a90bce178c15786b107aa40ac45788ad11321ddc3098fc123c90f5615783d48743080c2f3870511760e8447988f112f2238a1d0c5e704061c1445d86b1116a22b444e83a125fa3c521eac01908fa3b5c903863b202508161ea8294840718ec157801908fa080c76b92072025080e44f863b0bce17ac2f182af003e004400c801d11aa22e445788a1116a22b433c83190d56219c41a8295113208741cb87771066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc34f87e30e6647c402c80e906aa405487382cb04fe136c04e43558c62127c1fa8d2d06aa349a1c4c43b268216ec43c87d7045a1d1ca57435786ae0cea1bec1c9044637e46dd8257030e0e3a1bbc4c129b2332a13ec49f08760fd43fe87fb0e8e1f8c2ed8e9922e647c4951827d04fe0dda1bdc035093e10ec1fa87fd0ff61ffc3a387e30e663a648b9935523e2016c10e83a306ef03b411b87550eea1ed42a081b686cf1ff43fd87d90e8e1f8c2048e010c1a349a1b1ce07006a0d8c44a8e1086c70cec697835785ca38421aacf4f0f6a3b4c2a08d250f7e36ea1a8c0350e8e1f8c91e940926a90d3603f830c8693127c21d83f5068240049b991ef25461ff43fd87ff10ba1ed43f18733107a13648f884f7102603a4289433f893e10ec1fa83410ffa13bc199c7d906661ed219ec0ed036e1dd44078512867737b431b933b1c0d0c8e84690010ffa1fec7a787930fc6180c30087b524fa47c435986830b3e20da18fc43b07bd0c767aa9393040608b431785c316e50c5e935824e84f31e4c7a7824f04a6439c76982790d764f1204ac17701290c36008802b042a1264037828b096a0c3424743159e9e1e0c3c994fc862700cc25192a5091a130c80a822f046e1ff43fd8f4f0f261d1c04680e707461d4c12986030c021ad434185b30da60fdc00384df0f690c3624c802b08ba44b473d86c722250c167f484c285f718d416c42eb8a720a8c29b42e7a412130a172c4b705c7028c70342d984d608d43e742cb85961c72167c69506460b9a166ce8701510abe3208d4c854b01cc2a8900885471a4442d42a18a823cfa14fc19b2386153407742239d8e1f7c3eb87270f62088c38e42919c36097e0298d3881df02b4014912f028e1cf40e8918901de43dc17180da84570c8c8c24229880a1c8a113c5c1018a125c76e8fb709fa15da112c011044e08ac010422188763ac2102c847242904de02491d70966099409b843284074d54a4b807883eb1b6405441a590fe0aaa0d0c19f210105462c19440828719cc300410f8f7a4bfa06cc28b10c1034e24f91df233a108a061ce6d1cde35847088f571bc902fe0bc8be3166d02268f193be80bf0f9c054401d8d4e14ba00cd1751dc63fca008c01100be10041ff87090dfe034c00c85c3116a0c6405f82cd0d1e007445988bb0c160e6c04483c90686030c33b86af0dde221c435867d0451030e17c930481131f4443580d325ea22d200ec0bf00be00443848089003902fe008805f0dfe22ec45a80190b86034c008805f0dfe1c241cd80bf112e054435c88b31136182c2fe40bf916a02fc44d928301a60e6c45a80190b86004402f86ff0e1222cc305889d0dde48943298867106a225c2e4862b062d02fe069839b116a226c18c801f868a4c2a00cc8b50032017c00887091165006645786a50032007c069801100be1bfc20083ff1176226c449839b261a271c16786c30cee1a2c148401f8032007c352801100be1bfc384848708020ffc23e82250c52073c58d889701a6017c31589c70151007e069801100be1bfc3848089040a225c11281511176226c30483950c2500761028767112d0066008805f0dfe034c352868f08020ffc16686770d86068435783fd0032219c7a688bb034a1bbca02889880334bd406940118112227c008805f003a15c4451840107fe1b8c36e801911360c3400f8345113a0b3c0a1867711221a9c4528f311169007e02f80110dce02a200ec01100be222c373801911360d44054401980be004436e86e30dce10041ff82cd0cee0be417280190a0614ca00cc48508ea3da4792401180be004423a80bf010a020c1c2808907fe0ff444f8019116a1bf434d801d11360a7c16392250d86050c31588670efa224444c8297114649a408788a511121494432401d817e006402f84750022020c04286fd1176022444f8385116a1a3c7b480d90dd6222445186af01864c6200cc01f003a004400c88a70112017c0fa889b059a1a3c4e8871883eb022444f820300be004423a808501060e140fa8150817f088405f42298bd622b2110c01f003a004400c88a701120a7402f820311360b3434789d11f7d080e044889f116a0c6402f922510e61cac73c882f112222740a1888b03ca0d4417541f5868a02a20a8c05f113a22cc31582a3113102fe02f80bf02a2225a0d0c39b072a23920a8c38504bd036606c81a081870e6c97e40bf8112017c1fd8011003a02fc1d0820702a21a34372868b0d1e43dc32f88bd118e232446280c30b7635e20a8c089017e0e84103815100be222c5bd840107fe2c6c101867682a30644a198b6e81a7022444f40bf817e022424283fb003e004400c801d113e222c45381e501a606444f59389116650cc5b7914b0c6e26ec07a8b3681a7007c00e80110032229c0698089113e222c0f2834300be10041ff8b1b13a222ec45a839b08862dec451811b13ae0542069c6e500bd02fe02f8485003a440405f87d3111502fe1ac888a811302fc02f801f0022006400e88a30112075411080d3263e3c6c44480b7116a1c2c386831f1166229c32888a50a3e228425e833d0d59034e00f801d0022006402f80bf1146034c346808902a215bc4538555113607541ee81f48443017c1bd889682a30fec00883ff003a3ca4287408980be02fc451868d01a6222c23a80110106054404483771136) (ReplayFast.packedGroup 6 0x127c04e807f0186125c320924709fe2a8c2d785bf0b7a3edc03c84890e861604102cf7126c615d2061c35508fa030c10283d1013a317424284870c6e01e43a18f712699121e03c873b0e8e117431b83f500fe3db42828e0d1a5e360431d803b22e605cc4ae89250bda06b4131871d03460db42e780a116f63faa242c02708ba445c2838787023e535495d847308f2423c01f80410bce1784070921d1e4e0f3223ecded07a202741aa820518ba01e43a18f711f0a2dec31b934d08be12d403f8f6d0c7648ec2f6822d0b9e0aa44af81228163117c01e8027096a01c4856811f0a0e1e1c42f8f0308f209042f385e1243a3c9c29a830b0b4e03f2008c011016111d6008909a81fb004407e40618022018222cc0110d7d10be008848e804300440104205885e37bc04e83d106aa08143208deb088718c403c84b90e763f2c7538ba2885f0d540ff8e10840b314462f849f07ea01e424487430e763dc4a2882050b5e491c62d43fd893e0fd4757941d0e4e3b34401884124261564a2943d186aa17c46ff43a58c6e4e4a126c26504990dde01d889486ab030c66640f9848e1184775806a818703e404e80c306aa0ddc3208c5686ef00ac8b18dbb1dc2190424f83f5183a30bc01d83ca86ab030c1bb91ff1dc203e404e835518ae37ec6948df31af6008c94e83f3094636ec0e483cb086a00c47564355a3fe3b841fa849f18ba4a746dd835500760fc41e58d7886ab349c21b835486ef030c1bb864106ad0e2631a83a4847b0e844b640c386ae0e2425180c31db20ff412b823d1c0a37cc4058dbb29d20ffc6bd423d86ae0ff4061838907a2110c498823d08b10ea616b842e847b1b6424c807f048e11847fa863f270e16bc2df85bd295a1814420874722e63a640d682651fd60b041d4823c88b30d5c06183fd07a23b6412b807f16c2091c31f83fb0479110e76c82571bea24c4a7483ff1afd10be22f907f0407080c4b643ff85ae41740a78499048e11847fa806b24ca16bc08084ed2902536c06543d187120d5c1fe80c31db2095c24c84a307fe02a436c880b1b7653a41e88d830abe3fd21ffc8e91c1d0ff6061905d0712128c1ff8de71c0a0ff40c38dbb04d2150482f800320ed0ffe061905d09320e241fe8ee9030e36ec2458deb10b235d21fed34301870d5c011807f06ee030c1fe8b6d07fe095c23482470c7e22ac1e982c287ff0d5c1bb83fd1c0a37ec6f986d90b76181442288eb0f0a52046bd43fd86ae0ddc1c483fd04ae1c7c4ad81871b7638341ff8d79080300ec1fa84a307950ffe21b83f50946421c6c043fd87e237fa1fdc28907b60b02077c47701dd0fc621b83d5839202a21c5cadd0151030e1ab8377071203e470383d507e2095c4ad81871b761504061838b0e923a641239494818736ec1fa84b7086e0f7406143f187aa0fc46f883d11c010fc621b83ab039237e21eecc85266d0f566fe83b71c1d0dde70383771bd9050616b83f50ffa1fec3c187b5062a1f8c106853f0a7a16e40a0857e87a318c48af83c99ea23b4a1dbc43707550eb69de89450dba3cac2bb43aba2be46c499b43a584e240521d0c2e91e42140429c439f8076127c83b4397a43e0e5610a912d06721b7c366437786ee03e469489411a4d0e2e8738e0086ef18dc1bb84371bfd0e2607c8d2e86ef127c919887a81f3027425280f886c7095c04240f986c60d5c32080f886cf0cc41bb40f986ce0d5c8f3826521aa06b425a8fab007a0d8c82e83890b3a061c6dd80f90a820e2c6bd909d1fc2093a1c5c3f5093e417a07cc07f16ea03e21c4d34306c50dde052898686cf0d8c1ab8e070c82417476c8e1127760fd401584991b7638345d385af08be10521b1c4b700a637fa1b0c76f24a10d5e04e8c5c86774bbca4042e5903e407c06542038a0a0ba204ec33b1c0e00d421d809d06c618fc1728ccd04063b447aa42e58c7e127c21d835705ca0d847ae858128190d861728357093e10ec66293410fb61ffc26085810dce0f947cb435788760d5c24f8cc526821f6c3ff837685cb0b941abc7691bfd0b9621d8cc50392330a04ec33b013a0b94703913f0c7e186c1ab435586aa3492172c33b013a381c01a849f07ea0b941b0836704ae1efc7b78dbb03320e2401a849f07ea0e2c8d58d8086fb00d41fa837c87170f2c6bf43899a5a46ac681436786c218fc697836701510df63fd82cb06f71fec1bd87e30d3e4d521b3c02b093201fc5bd845d225a445c73d86f51b0216bc1a8878129010d861ab82571a5e0e246ff4357815210ec0e48dfe86ab072469342e58676027431f8e0705160b941a683138d4a51c2042d027001212d431f84c9010a11e490e42e58c7e37fc145843b00fe4d042dd8ec10fae08b43f182c126aa170c31286a3238d02767038035093e10ec1fa809d0aaa0b941898b850c624cdc5b392a320021ff43fd87ff045e08dc34f87470fc61ccc8f8805901d20d5480a917321ce0b2c38e827f09b604cc359854686ab44fc69343138aaa10ec5be8b7f1a620c4c89f8d3116fe2df401a849f087638049a085bb248a21e43eb8367045e08dc3a384c11d3245cc2c3836110510b9619d8e07006a127c21d83f505ca3b848ff8d831bf20df4700802b22c6541c6dd409d8676381c01a849f08760fd41ab8e11170a18c499b8b670fd24a8c80087fd0ff61ffc34185b3045e)) (q (ReplayFast.packedGroup 6 0x1ccc9aa869f2612016c0858105045e07721cbc583093e0fd431b926124261ff41cb8a8f1526099a1cbc6370876117431d898a828305041cb84d918190e5e304858312021ff43fd87930fc64d5434f84d915a24c24127825321c6042c0828ede869b160c25b834d072e0a740518c1715e62bdc21d803512021ff43fd87ff26121e4c3f18733021604149aa805b04360c5a1cbc583093e0e5c6048cdb0876240431887fb261224ec3f1810108ba32948f883d18a0e4f821cbc583093e49841e88a8f152609e21a6c4b7069a028c26c8cea869b12dc0298484828312dc14e8053084103e667d80d5813a035407c8141069a0ffc04e84991fea11840a88583004601fc474852b01521efc7188b95072d0ffe498815107fe370a1a6c14101f20d3406a43d3893226248d093bb11ed0d3624c809d0b06008c24f807f08c23fd41a685af07a6131c9b8852b01521efc57f83971a75131e2d7887687a7118493284ed09323fd42d78583093e0fd443b89311a2a15048b493b28283027407c858301aa127c263855107a615bc2b880a90db205bc91386311c36091c0a08d9f0a7f14fc23b92d482832efc36c814118aa0cea2b8c45b1c3515be04e84c7007643646ea455182a20272263c4c709b213c46a6453f830202b4880892689e3262470d44c78b06127c03f926124261ff4246c9410f2618dc24f83f507fa094c16482670d322f242a88b0687ff160c7ab925f214a45449d943d387fe0f4a22dc257030e256a1ffc03b0b0610dc24691f527d6034c3fe87fb03621f643a387e3080e3a64926864f26390f4e24f92cb0ff61d1c95e87e30076160c1fa8437091a034c263924d0b6a0b2c34f84f10a7e4afa1a6c46124ca12647fa8023007a401403285e107a503e606a834d0ade122c71680f920ba116c0c380f907fe36b22b7c48b0ade18bc72b843710720fc47f382651c5a095c116948a8adf395c20ec49f086e4fd21ffc3ff01510d3606a807f083a118493284991fea15bc1a68d3701f23b64687825707fe35021a6c989069a2e3431883551c5d15be24c8ff508c2499431b8d5d069b008c01e834c883b127c03f841d1a96262470c8637177a154472c8eaf04d61c9c4a18803045a494421a90048aa3479c1aa8265086a093c9c084c2883b12dc79b8d5c869b401403285e10bce14844d4898b083a266213cc49f07ea18dc90982670ff90776165831681ab027406a81dd04f2075c63d834d0a3e02742c1849f01521b640b7852b086a492c0f785338ffa13b496c940a8a571b64015849924ca105427685af1ffe10a228fc18720b90d3601d90d91899050624f81412495075e48087fb0e8e3a643f19355043a1a7c21d849f23e21ffc39987fd1f8646b40d881b30076160c1fa921b21fe0b2c11b81d7222909e604e81dd01aa09e463d851f0699149617f80a88a3f02742c184dba50e1ff47a7951528a10d3626d834c8a270a2c18944df8db20cea1a6cc8f18522af41a68c6889b7127c31b809d24c2160c90987fd0ff61f8c3c98f4f07ea180412985af059239ec13384350d3e1a8420f42678f263d3c3008603049e1ed412991950b6616e436882670a7a19621a8c76f239d09e62c183f5096e10ec01a89010ffa1fec3ff88051f861e4c3f187330efe4d5487e85c30d3e0f4402d8059045a08dc117810509be09e41a880a307ba45dc680845d0f7e499426d8d0686a345dc1a88d130c7e2dca1a8c3510a1f2cfc18b4279887624043ff8733006a0164082805b045e08dc1e887fb0fc64d5434f90fd0ffa1e4c1fa850f07ba18c48bb8b2704f1143e8bb8b27062d137e3c9858307ea12dc26f850f01460f743188b0304f1143e2878b31062d143e287851316060c5a289c63f05163fe47ce871f058206b423c83bd25aa36dc0f6450f978a0c5a26fc79307ea2e0426f83dd0c6209e226fcb81062d136e276842886a3417431f828b1ff2053c95b82c083bb035404e81dd191600ec03f843b099a0d0499b862f1cde395c24c802b17ea445c8968dad0dea43f41a8872e899b10ec01d849f07ea1fec3ff87470fc60b2c3998e99257a4a249aa91f124361a7c10e82370f6e20fc40a85130caa136c5d185c8890f3ddc138896a83bb03540ee8d5d00fe12dc2438e5717ea0c32110c5af0629077604e8c8b03ba1ccc3ff908d1c59077601a843b21fa08846c491771c31035604e84d9013a133426f84cb23be16ec6458f4503ba035226fc09d00fe137c6ae863f086e127c1459027006201149a087d70fc6108c2e186250d461be427ed1c72049137e14e84370b762e149a08bfb17ee32343ef87e1006a1c9c39c924500b6042c082822f062d133626684d9899647d2266c4cb1c5a423464544cb8ffa1f649a044c9896e014c4a08d36894b0db415d448f801a462a246c43726de47d2243c0a31cdd12162108cd088fb041c984442187a230321e9c5290a42265a1e8c901234608821abc7170e910d5601192e886733fbc79d409d813a381a13fc33911ad027604e835706aa262424f83f500f21d0c39d87270e8e094c3d8832f0a7634bc01d91730e3a06b409a80a104fd0cf649394ed122d0af614482bd05820f4c130433588c2091c31f85f681d703ac19a427f829a36ea061c6310076127c1fa933707ba40543fe87fb04fe439c3a387e30a7a45cc19e8420813b37b431b835507a2) (q (ReplayFast.packedGroup 6 0x452c2638397086e31f470b8e1d1a9e00ec742822d10864b3a263c0531dda31f45e5847313d23eac1248241216d0e5e8bb834906f64974718437b9a9e250469d4349847201d420d80110c6245dc1a4871f06f614947b8880322664cdc21a806d18f50dee1a480750836004438f823922ee0dec21a843700da31e21bdc395131202a40e48c78869308e48bb8075083600440c6849f096e0fd41a4837b086a10dc1bb83971fa23d7c6228c610a82046c9f191fb0fed0e5e25b83fd11b10dee8bb863100ea106c008818d096e0fd499b83dd10063e141cb837b1fa2014c6228dbf13d242ec834439783aa030a1bdd17706c22e146994349847245dc03a841b00220d2421a843718f238647af8e851a9608b43d54349896e0eac1a480531cad08e603a841b0022127c1fa843b006a45dc11c829d0e3e0e5c242837b01163f4426385bb268249148f687df0fae0c6c11787270fc647c435080e903b9131e71c8add1bad0dee0c6871f0876075424f8bfd1cb6131c9a0837b0fb2477c266c5811d3d131e0e48d44890b39640e48e44872f01d420d80110c6250a45b3439587560d265c28d4a847345dc11c89291c6108e621d80750836004425b83f504723f44029834907ba24a46df43499252386211cc43b266e1ffc39987fd0fb200d403a841b002206340ea8029016e0fd411c83dd018624a468a87731a6508e621d849f266e1fec3f191f10ffe1ccc3fe87d90c620d0469b8d4b080e10249ab92a30d12135c07482390ec90d0621d93370ff61d1c82c94a91c310cd621b843b18450c8e1328ff0862b10eca8e430588d222aa12fd25d1c5908f621a84370876352c5de835518f106c6304849f07ea06c45dd8bb718f2386431b8322836312dc0298c271a6e18dc1a440d5a83e0b4421440118022021406a823d04be0274008808501aa08f403f8ce9092e13fc320845d222e491c2de8c15087624a41828581003a32bc66c863b075a50340d880a8860b10ec24f93090982041c2668c9085671984280925884bf027403f8ce9092e190422e9117248e16bc2de85bf182a125c27f8413001a12d4038803504be160400e8caf1f6e3ff45dc86e70e620c54054425f887612d4038849f2612130408387fb158e1f8c7db91f1085e1444a15423d847a16044a0841d0c5e3364a0683f0847b132c8ef40d5810a004404e80d5047a01fc674825f0b020a7e24b863109fe190422e9247003a16bc2de85bf1f6e15d436785ff1ee2200c1a08c1484bf491c2d79370847b127c675849709fe190422e9117182e32c421d8035020e2ee4984872f0b021f8c40b91f081ab10dc5c28cfe810b004404280d481f3122c63040d38f26094a042c09d01a6021424d823d03121534840808501160274069823d053e15340c4913f093603e487d8c7a81f3127c21d84cd0982367c0548581298a041c0b382d70aee1cc427680f8847b44fc770803b093e0fd46cf83cb1ba9021604e8ee100fe034c89f80851786353459c8c7a810b24a470d8d4d010a097c12b823c84bf410c813423d806a367c6ea80a917723fb47ee41d788d2091ca2140d38c12126c24f83f5086e075c06993410b021f6c1f887ef2332067c5ae41d7886e12dc4a09341083a1f6c31787ff23be160412f940d07a906c616b823c83431e14a40419b8e4e3b344018841266e514421a918081ab00440d080d511d206c206ac09d03620acc182819b227e0fd425b8d9f01aa008c0eb83351a66091c23491ff00ce34f41b5c0312a0d0cd625b80a31c35075e01181d722c634620ebc0a3253a36fa06ac0d50146308a0cdc503033618c424d849f07ea472c2c081d709890c160d88631093e0cd4015932909fe493c21a85af06090cd604e81b105660a7424d8c7b11ee4f9c87d41d78ffa3d3c0eb42b38c6212dc494834112761ff419a80a3056644fc6844335866a44fc6c243358c620d043fe82b39e9e140c0ebd3fd0a76439a0d8d13f1cb50686008809d086e06841d584370076155424f83f517fa16ec9a087df0fae1f6c75f87270e8e1f8c1a68211214a4af42bf924d0e3a084c12991990fde09dc139869f09ba0c3c35a8546834310dc5c284b70b7625049a087df1d7e0acc77081a1191e262468991ff290235120d0d3410fc21ce43eb87e30fbe1c9c4a08437006a4d5487e935700b61a7c0858105045e143a0a0c49b0341034e21b803b27d6477c06981b10ffa1fec3ec87470fc6101c2048e99249a16d410e88311076172207cc7590195035689f8c60802302740a080f901aa0e5c1ff8485098e075c045807f08ba18fc1a68265182a2bc40138247066a2dcc10a921f27b216a40088ee5057609841ca847310c2444c76e86f90166074489a830b028e0dac0a644c789b233a2242c03b21b232f21ffc48b19b10f462458cd0872f03540a088e919fd0d368498e98800f18c420e8ce715c62b9c01d83f51d7a09c4339814328a61d2495a85af0b6616e435890e70f0e001c0538cac84cf047c05681831f3d050606a8c9d02820354133898919b1099e07c80d5013a160c24f92130ffa498431b83f515de2bac1334141813a03e42c180d5093e0504602843b120213643fd8c9526121f8c22e8101020e47c41e88c908283027407c80d5069a05041cb83ff1829108688b84772a010ffe304858307ea10ec01a89010ffa1fec3ff87930fc6) (ReplayFast.packedGroup 6 0x126c0ca849f07ea02a40ad83310f66246429d8ef71eb108ee0ad82d7122e4b2417083211add080e05f913f096e080c06f829084071004072c0bf0836027403180e523fe1cd41ea8d9e836f07540fe40e581be039209fc649217d037e20d80e7017e44fc05f877b027e037c01a829d096e09e402983730712195a09fc20301bf127c05f81950ef6126c1fa863709861ff43ec8f4f0636180c29d86cf0afa13b42038c7a817f01d420d8011036e02fc06f905d0326018c1a540df817e00ac09f829d253e06dc05f80df00c609dc11d83a31b9108ee01a849f07ea029411d83cb2a0a469439287310ffa0b241988237045e1c9c02c9337173e040e081831684ef0fd46258c71014a0cc41299505033600c401d8884836f037c0db413f81be04fc6e08929189504fe05f80df027d080e01a849f07ea423431b831b0ffa1fec3ff9001250215142a18f4f0fc60b2c399869f0b3e180c8f880590d063aaa09fc1b704061eec09f4203836e1eec052849f18ce31c431b815b05ae130c3fe87592a1e03220dbc0631b5904fe01a80a507ea1c9440680a8817f02fc72b80df80ea106c008813f01be00ac94f80a9027e037c0db827700c60b5c101427780c635c20dbc02b036d080e015929f040504fe03a841b002202fc6ea80df017e04fc01181b7a53e127c1fa838a827f11f424f8423006a09dc0ae80a5027e064c489413f827e1cc43fe805b098608b40db4277884600d42a083f504ae09dc05444c7901602a223ec423053a073c1fa8aa907ba31f405c88591845108e0318d9e87530f9ca0b434b875202a219fc58308f9097e2c1809c81bf097c05f806300ea106c008833f0696037c1c0c0750836158c00840df9b7e05747428469123a064c06f80a886970e04031834b06860e8e16b82028703127c1fa8c611b7e0d3e01a91aa867f01d420d8011017e497419f83810ac60d3a1c0c56304f10dce4948c1a869f506468c434b8f7602a2101c45d0406499219fc541093e0fd418dc637235d0b9e4948c22827f1dac09f42799252311209fc13f0151097e03a841b002202fc031825f0ac6361212fc063093e0fd431b84c30ffa3d3c17386030f6a15042ac8b1f164609e205fc0750836004405f8de3017e0c6c5c2806304be36b4201829d039e06c401a80a507ea42849a041b1867e008c4c4929f03610cfe55a8c8d0172309a18dc063017e10046d642978076127c1fa834a84bf097c26441b78c5e46ca086cadd186502fe0ea849f07ea02fc86484f30fae1f6c8f787470fc61ffc31786310c6e421c8ef81cf0b02370c07683ef28be348405c8de4817f06dc0ea8063096e02fc0868b2512822e149a08d651ae61f5c05c87470fc603b4680410d893e00d40ea83f50a820f7427a87310fca48fc02d91f126aa0c6c10d80e9021a1d8c41a8297102106de0ea849f07ea0cfc86484f30fae1f6c8f787470fc61ffc31786310c6e477c0e78581210e370c07683ef28be34844c480b9189d03b68b98e990afe49341d1821d01da06dc88c8774867f018c19f834f051a30b21a7c5410693127c1fa93410f621f5a19fc063067e12dc02989411a090cfe031849f007641dc6c5427782b6029419887210eda407211cc3ef203103960318d8a81bf4a649e3406380c63e0c0fe802900c63e9c8e180df209e0e0407241fd8836039e03a801081cb45647b088de80db095c0cc8f6e80c701d420d801101ca0a340738075083600440c680e512b6476c036802900c6046424f84350dd2423c06d838106e64e3410381ad0b0245cc3a387fb098a18bc7b2406388f211cc08c849f047209dc3fd87470fc643bc8b98e990afe018c0d682650b86005401f804103fa18b4a5080da81cf039c21b8075083600440c680e50232127c11c84cb04ef13042c091f88473046423486e881cf039c03a841b00220634072895b0232465c01484b7047210d47af86e9211e23645818b070686036c1b9946f04f108e60738075083600440729197031a0d3c24f8e1b0c6e130c3fe82e70919039e03a841b002203948cb818d069e01b42648bbd1a9643d412489e881cb01b403a841b00220634014849f096e0fd4073863f1dda1c7c8cb808108e611dc23c827701ca08e421b843b0fee0d3456e8265188a18a47bf912e84733bb423c8473031a127c87787fb098216041f78f6281cb01d420d8011031a01b4073871f232e00a40408eed08e611e413b84770c7e127c11c90ef01ca1cbc3fd8f7f098244bc2c0833f07e231e219fc03b093e0fd419f923f020246d219fcdd304763a7a13bc29d039e18fc90e80b9066a06c413b82b1984607246104277853a073c31f921d0172353424f80350c7e07541fa84ef0b020ccc39887e5247e108c08085c3040e0ac431341b19a8207246a540e7a2ee0c541a481b122ee49746348e1b093e00ec03a841b0022075405b83f5067e18bc39491df06662e4c5c787310e921f9491f805b22e63a642bf831b0436039c13b8ea2869345dc1a48397896e0a421a4d177125212dc63d823d80a630a20d8c06d22ee00a403a841b002206348a581b104be08e621b843b18f106c611e81b080db08e403a841b00220d241cb9197098e10d421b806d18f9131e1cb80750836004438f83490472131c14684d7839231d2263d197051a31f21cbc349047201d420d8011031a00a424f84b722ee)))) (q (q (ReplayFast.packedGroup 6 0x8ee5e08bc3036d088631b934a843f386c101c8c118f507f64608c228163023c04280b10af2117424b84ff08260024320916b00c6106c073809d03fa12d45568ed683fb307ca858d0481cf2e4422e84ff248e16f42df85af0b1e00747db8fa5029e01dc3a18f7101cd02c6047808503fa38b420d849f0406087c04e8b910b0605b403c937f0e8618bc3938d39016200f422e93d9004e2e445ca8d8b042a21247c88ff704424f7c7f84221835a07141508dc2843f433c69c4203893e106c10f809d04063ea4634421f88ba01e439d873f0fc61ccc634849f087600d46ca420398ce10ec01a831c83fb127c20d863703fa1224101809d2696357401e807f0b02009c22e8bf5042a18ec42493d9226a3e44911822d04924dec1918ed48407127c24480790e863dc4867873b1aba18dc24f83f5019907f603c87430e76127c24488c107ea3dc46458637019b0334301408f810a018c0478ce8836f43d41248e84811f023c07cc06319b1023e20d801100c624a464e90cf1829021604780850c8203e443e8e1a8363098c054817182e20b5c4ec83a1149d03e6042808f00c619041e840c38dce12aa047c085011e030c70d924708ba16bc2df85bd1722018c20d80790e863dc4073809d03e231a2073c4ff092e163c00e8fb71f7215d40cb86cf04c6255430340c38076127c96b8078811f018c042803b093e0fd420d80111dfa023c6688ca526620f2c65a408f80c624a460a4085810a030c43e8e2c810b039c06180851c3601e439d8747093e00ec04782650fc6106c07c809d221205b46e180790e761d1c8b981ad093e00ec1fa8e9b218e1ec4086c32f014251fa07cc4610b36049426980e481cf21f406140e5883618ec82a909f0a22138421385c30c4a17b437a89811db9030e031839f19b1021604280c318d202140618e8f00c63052061c14f093e10ec06190df21561a5c1d2822d0b8618bc5b98e1a810b021407c849f083610ec072807929363d747e584cd01390396031892919a10216031841b010a039404e80111d1e319c0b6825d1225039622b80630076127c0728e8f043e109448981ad04c6166c92140e580c6122c6044085883610ec04281d529360042042c41b013a10ec24f80c3010a01e2061c06312523362042cf5d1f961332031c0750836018c061807508360654008406380220394061849b21f6039c03184b7083647fc8bf8085087610dc3fb8c45047630d2073c0c30836039a072c0c300ea106c072877b00210396072843b086e31ec21a93290185040e16b89e281cb106c03a8011018602140c4854d0936163c2bd86e704b64b1488040c3818610dc0728e5700ea106c0088381051a01d420d80c300220e04015929f280e0a74072843b00c609dc61d40e580ea106c0618011087610d4031849f01ca040c21b843b00c6043494f82570326008c61a81b1188a057448941b184ae064c0438477087610dc94f8023155200341f1829d039e3f449a8929b066a08fca31834c821b0a3421b843b00c6127c25b83f5083630d43fb82d702ea1b6419e817b15ba3112081ce7b24ca1eec3489407051a0ba41fa810301523be4084c6eb07de192435e94168207043461640e5870201d420d80c3002210d418a89c5024a00fc84f80dfa5c24152061c0df018602140318075083600447e88d0f161e2c4c58880e5053a501c6a59341170a1f7c3eb87e103621c9c3f18739006a4d549ab805b0436042408140e5810a01d420d80111fa2037c06180e5184e38ec2648d4a81cb030c0428075083600447e880df125234da06fc0e501be030c03a841b00220a34042817b1fa206dc9a087e10fb61ce43ff91df0b0246d408084f7185106de0428fd11a99039606f80c301ca021403a841b00223f4469c808500ea106c008817b175a11dc9c48fd100c6127c4a086371a12130c3fe8f4f03fa34f40db82ff06f507f61a1848c836f34f40ba863b124903960428075083600447e880df018612dc148894105cd037e03a841b01ca0042061c0750836004404280c301be075409681b7010a05ec82e808b072a3962061c0df010a075409680c3036f52a40fe40c3810a05ec82e81d50186396a06fc08502f6037c0db860903aa021409681fd069a099410180bf0ff5080e042817b20ba0a740e7849f09861304317858126ca31ec5d6847308ee11e490e929b1ce641220fec203268106de24f834d04ca0fbc824822d139e06b483240df83aa0214096806301be497407281fd036e0d0471741b7836e030c70e90c9040702fc3eb41fd9c5a18240ea812d093e0fd41be84c11c360ccc3a487e501d90396a03808481bf021492e80df1c7631a206fc0df01c906de6c283b71b1903961d58e3081bf38b40318d8b1c360214634841d21922eb431787d708e611e487740bf8e8e1f8c0764085836e039406f80bf040602140fe91ff0e6a08842078dcd0392375a110d1ff103a1cd400490271a2e072468c4203896e106c68a80531b7e039e39a80e6836f06dc07280bf00ea106c00891ff0e6a080c11083ab1bad0886a5481c91b99080e0db841b00ea004405f849b032a2074007873523fe037c04280e5039e127c1f88b4b1b8a163c1d68e9f0b9e17e411085ac810b06dc07280bf00ea106c042877b23fe1cd462181c9188906de07280df1b8503960db80e5040602fc20d809d23fe) (ReplayFast.packedGroup 6 0x5c4003841b013a01e439d874722e61d0c393803b093e0fd422180e5068603ac129410984a61c743d8832f014214ec0a6939681d71c743d886bb026a03aa072c0790e761d1c74c8265007603941468c8e81cb1cec3f1863f051a117414e80c5093e2af41f78e13282e039408486f9022a1a2ca4f41718836027414680790e761d1c8b981ad0e861c9c01d849f07ea094c38e87b1065e04d4050853b029a312a07cc07b01f2056621d81f102b103e6003807b003e395c01d849f07ea106c03c87430e761c9c3a39173035a03e404e816d2212094c86387b1065e028429d814d1ba904c64ca80a881f301e439d874722e606b43a187270076127c1fa828d04a61c743d8832f014204c429d814d188901ee03d80f9063e18bc03c80350876127c54640f980f6007c0ee800701f207540fe8203096a127c0b6858326fe18bc8de87411f9a1d0c3938ebf0e7626241fa87b10a764e5c9d281ad03d607b408083bd157a07140e3845d053a031411f949f16e616bc2ea821302e21e62101c4b70146262464741fd9e86001a0eec007003e01ec07c8d5d185201ec0038247093e05b42c1937f0c5e46f43a187270e760fd458a8b19049e094c3d886bb073a5384a6585410a7a170c2d78cb70fe61b5436c865881f3106c07c809c83630fbc86040f9851a0a7406294451916110c64780c18c7e06c203dc01f000e01ec0608fa91cad0306a868d4c80f7007c003841b013a0a3403d80350876127c1fa80790e861cec39f87270fc61ccc7aa927723e2016411b822f0d3e03a414e942d03b901ee14e81cf18f2308c55484430181007e0038063003e1174324858d298e5034130406b8c3e477200fc0790e761f8c00f841b013a001c24f806b007607c463d84690b1a091c324936d29c250f42e18691102e109a035c0790e7e1ccc39d87e30e861c9c00f841b013a001c14e849f07ea03e403580351eaa49dc02c82cb046e08bc34f810500f6182418b407b896e01ec0518e5a81f310ec035cc7b13120aba00fc01f00d6001c22e80f880d7001c00f806b03aa07f463d81598076127c1fa807927261cec2ed87470fc60b2c2bf869f05be03b40ac903483fb001c1238063093e01e49c9873b0c5e1d1c74c826520a501ae21a80f900d5044e31f829d039e091c01394ad022503e614e81cf00c6163c92384ff0b7e16f400e8fb71f72053c0cb80770e761d1c74c826507de1924073406b887610d403c87430e763afc3a39173051a06b48ac8c350c92384c0618c6d28860b5c116820c803f007c0358007053a073c03183df0c5e03e40d8c28b062602e207cc62f0b1e0fbc0619417217e0ee4073c261057d030605c8c7c80d7001c146801f07be01ac01a862f0b1e0a741f78e1328be294c36e8d4d0b1e491c27f845d0b7a089c6dc909e80f750b46a7406b8c5e308c27f916b2662117403c8c1918361cfc07a80a5203e030c84f8c210202402a00fc43b000e01ac03d8007097a18bc77e829d039e163c1f78e130186517c529941712fe0ba44d080b9076a512c4b2896f0632007c4bb407b897a10d4317829d039e0a342c78c23152e125c9238f7d0b7a30641d680c307424b7c610406b8876001c0358efd053a073c2c783ef0c92384c061945f14a6505c4c186dd05d226b405c83b512e20c6437d897b0726007a035c29d039e0a342c78c23152e125c92384ff00f216bc2df85bd0e863edc102400780d603e4003806b00f650dc21b849f0c5e31a4053c0790e7e1f6c20485af0e761f8c060829280f7001ca1b862f08d210dc24f8f5d244201e42c084ed0e761cfc29787e30fb61444204841f0b5e40fa035c941000f018c20d806b000e029c03d801101ce302422e80350876018c66d93370ff61ffc3f1873316d24e3a073c06319b6433c4748c9280f7001c0358e3100f6001c2218e2c80f706c405380070836039c04e916b248e16bc3f4807b02ca30c2073c0a7000e018c07341b18c82029e70d8007800e07fc0358e5b000e07fc053417185aa0cb2053c00700d601e43a18f711182029c3208ac1157e125c24f86370912160427f92470b5e16fc2de82ef0c0d029e0d8841b02e20274230802700f21cfc80f873b0e863e147b8849f07ea18dc244934b0b022fec4f78daf02ca122c6af803d1f12180c74d86010f621ad42d785b30b724a4405390a882e3118401381711e5e122c6af41b1918232340b8c49f00f21cec3a18f7107ea18dc0668488816305b49bf40078162001c20d801100d605c4320892900c62a442c7829e82e3018c4948641182d001e00380b180c633a2003c00700d6106c0088063125202c41fe90cf182502c68678c16800f01ac03180b119fa001c64d40b180c6122c1fe8c9e811f009c2308497096a01c420984150a1616f44be4085896a01c40138461007a4f747d68aa1133a3d7c0e0809b00ca019c3338669016a0824030406b8162023c042821f1c36018c24f81fd00d6080c2448581178618dc23487f10c7601e43a18f8500fe05c40d88d9e82e311a431d93d90dce3fec7cb86f9077a0f8489a82ab0616488c13280fb1fe101ae25a817108d200f40928ed700d609941168637128505c6031849f118218dc1d284350b1e18ec061826302e2046c281909e82e331b40b88c3483fb0abc0fe421f8162386c042808f0162087c24f841b1a9a395c11d82210139)) (q (ReplayFast.packedGroup 6 0x14c6ad8e291c12029c05d8c871dc236a42c6823501b619d473640db8066041c11a8eb500ae397c398872f22ae1dac3a391e91e92378205dce531c5202ec9dc8e6c817744dc72f8e531c52014c1b240a780a6356c67b80790e7e1ccc9ad8e6d0176321c019858d014e397c2e98451220e17b411685af00ae3e640fd40599ca6014c6ad8e291cd2068406d8059190e00cc1938e6d0c6609c482c92b50e921bb47a792a907523902193ce291ca6014c6ad8e690342036c02c8c8717d62f9c19384b10ba64fa421a85d91d020c7490c801500123e4c88385ed1eca4c9c12585ab0d160d068dd86eb213e064c8f9909080b301646ad8e6d1c5209c4319834080b344dc02c40db81b639b471493b91ca5036e7148e5300a638241bd80da864f321c1f98be517d2397c253887b0e921d2c3ec87330fce279c3da40db9ca6321c71481a117d63ad49f48e5f086a174c2589157220e176490c85ed063a0054004932704960c9c2d583cd06560df406d80e103321df499a8f9686fb39a47298da9212213cc083890286f744dc1be43778eb63e2a0d0ce5300a6356c67b81a126b639b20d0ccf71ca638a40d082cc814f129c05342cd990e16ec72341a180a602ee6ad8e2919ee023e89b887d1cbd0216042913f1c5233dc0478e6d00f206843a1408f811e38a467b82cd190e01e439f80bb1cbe39d41bb42cd892e2fac5f386d71fea36a42d785bd0b7e3edc26882cc811f38a467b8079011e1d0c73681a19ee25444752408f9c120dec03c873f0e662fac5f38e751cbe023c6438235006a015c8b58974810b02142b181a0871303248988568834339a41c480a90db238a422e8e091cd205bc73d85af03420e2a1c4ce290712321c1ca83931cda0e6631982d8872b321c70484991ab6147c7748de108f636a21c9c389190e382473a8e5f08ba00d411a8e7b0b5e4eb439b8057020e0e2e09d8da883430f1416b835f03421f121c4c4991fea16bc1c483471cd90e262308beb17ce44dc1aa837d9cbe0d962458d5a810b0d94042837d1cd90e0625c86cf1ec90df6714863306e502167148cf7010a0dea1bbcbeb17ce174c2588376810b39d40428e5f190e01e439f80bb8e6600d41fa823500ae115c05d8da886cb0d947348e2919ee38240b690cc86cb39b467b8e2906ca0dee7478d5a86ef0dd422385d901d10d9673a8e5f1cd238248de873f0e661d0c1b28c87046a00d402b81071b5207f60fe878686cb12d4393802708c24eb412785af04ca3fd420b886108f2189c2e7836486e709744ae436597d62f9c091435384e20d021a6c293216d069613581a4869710f49b9434988a2495a1a2c717109d0a9e1538e7086470c8c7574341852a259a19ec43d19150cd62028e868667323c7378db11bca10f4487432d80662252191d2b10c310c86254827b20bd0c7e228821f044d0c7628a842a863305f40a4431593060d4c4b842fd894225ca009c6a3002502fe2a580be85471a9c15142ef887a21e2149c2fd05250b9e321943e85c3127c7ea42df8c66102a165c67f0b110b2631883b2855f1a6c2c9429f8942277214bc44713210a4e18389bc812712a4049428f9faa397a13ece5d0732392a0f7c1ef013909e604e8e0284ef3dfc525425b8d461b1c33b84e709c614d207ec0fd0a35092602184531e1908ee021821f08a6089a11bc98f1bd908be0d183651fd5089e8869171061508860e3828e843f1a9c9c840138d1a004a106c15b1231080e276820284170b5c6d14209922e248c1058910840b160c62e4203888a49920fec5af1d1107c64a78951068a254a0eed157009608fc8834171845a015a0aec883013105663208cee826b160c6ae41338b5210ca00dc01b0aa5044e995805980b22712084c0dd1c7a08b424740f985120f6415f40a78872029a076c385267d03a69e9862681cb45f420440df88d216343f840bf8dba4492031c0531939016e22e811280b300fc234812501be3e2a00fc5410acd00462cd91b4800f039420d801f0022075407c800706ee10ec76387d70e8e1f8c8b980ed069204cc14b400781f2039401a843b0836007c00881d5000e018c24f80e919d233ec578813519fe0df431f84c10b0211741f78e13282e115c36786f5195e0164398872f1f861f8c05f91f102ba1504288856909da14ba02cc45d053a073c02c810900b504d60318aef15d610ec13e933682130404116909f2256532a074c01f00c603a4674800700c6007c67f863f01ca10ec20d801107de1654529916b08ba030c65780a905d24f1a07cc0070836007c008806301d2042414e81cf01f104260318c9c81f32bc405c8cfe81d3039401a843b0836007c00881d5000e0a7424f83f50c624cdc80092a310061fec3ff822d10a61f8c39991f100b203a432483ef0582260c1658265079e0e6c30c40e5800e106c00f801100c60a3460a401f8be2007a03dc00d2201007e03d815901f2001c03d801f01ca04d424f80790e761d1c8b981ad000e00ec1fa817100f21d0c39381090e7503ae07590c682e3127c03c873b0e8e4af401d849f2696091c0b6862f07ea01e439d82cb0fc63f5c9b68b730b5e170c65b84270da21b5435085a081d703ac74d41359916091c03c873b0e8e44248b981ad0e861c9c14e80c500760fd46f18bf50c924db490f82530e3a03ae197910481cb01ec07c8007003e) (q (ReplayFast.packedGroup 6 0x497421e8ab70476323a081c77b185210f40e040c3832a1dec24d82df08a2163c31b80070aaa0754304821d0ba6455c01891e9018629e453d90150b0e09b441583c30b99030e8ab801500124f242e98451087a030c6268c3d015217d42f6815b0456040a16fc4510b1e18dc5e08bc31a9a31ec1d680330ba217d42f6822d0b4a19d43c78e5b04ca40820e0c3f30c6e35842ca84a123de0c6c27690c481af1dec0298e4d18f6475c13282351285017e0e08297010a01bc02c811305be017c7378d5d1cae429c645405f800e0bb42288637062a0cf4251803300be10f406b8fb523dd017e02f8e5a867b35346b0859b07e610f425093d514f2155c8f743158c6e2adc6148c7b191e166c251827107e60a54533905f0ab226d2178c451022a146482a405f84e23af495a87490dda3d3ca0b92a900bd0bb66418d551c9a429c73342df82260b1c10e925d05da455c004801508a212c44d985d324320c742ec843d0b362f0416f42eda2ae002400a8451096226cc2e99219063a176455c859b05bf3e4c2f68f97282e1a2c37c86f506824432163c0071aaa3934044925c83830a5c02c806f00a62f0c5e080071c9a12cc0248e71240e070491a91030b36175ca104297810a158c03741e3888e1764883824b05e2029a0edcb1b1ec9074e1328ed683a333fc05e8e5a82a3200c1bd87fa80c7018c674413b800e33c472680bd80f21cfc3ed837680df016414b80bd1bda01bc09d8c69000e388c89f8e1b052210f42518ee11b1611442c69147130a370c0f18189123904ee0378b9500fe008c0038e23226e38c4318913f01be07446c580a901be0b5c0ed929912e101be6f6807f1c5a08dc0378d39094604ec6348033216a370c0a88e1b087a1d84929888d1b1505460038e23088e39ec2d79371073504ee0038e23046e44dc71892870ffa3d3c09d8e1b0c623fca09dc49910123fd2037c07f01160a440378135800e388a05ec059027604d405e829702a244fc31b895d03a608741a98e5b125e323a10ecd4d125e30a20e9c45109363a0400493e70105054689f91370c6e01fc0a881d3043a16ec11d9139058e1e2a10ec0231786037c0e881db1b3e02a494c907a83a744dc0118c031cb6037c6d881d101520b5c0e981db25ee25c20edc58d08aa234ca70943d288604a408b85d714a61c441d7830a83a716ec4d241d18b1a050423f81d282a335349dc8d60827704d405e829700b202740038d550c6e04ec6418ee11b46041c06b913f1c9904ee00386371aaa44fc2c68469056639342dd943d045a1e8a09ac13500b202f40a88637043a04ec1b2946a827718dc228898b067a160c4cf813b135a114420d86090ba612c42ec9089220e26a44d993352432148c4c9890713ca219c43988351e9a1cac2e685c705da194c37789b10df21bfc38381d1079a26bc4c18935062a076a10ec059026a02f40a89137043a37fc5bb8d2f04b708ec708421d80b202f40a89137026a04ea0a1c271174904ee31b813b0286160c5f88e570de235720a1d28726e21ff440187fb0b763d3c7c288531a9a2efc16f94528277396c6b08e6f0b76128c43b413580b20a5c05e8151088e39ec2d78637026a2ddc6978143072a384209ac25b1db2417431b84471cf616bc20d813b072a0e7c09a8235128d04d631b85af264e26342f089ad205625c44d48967244a087443388350b9a09c409a9370872b01fc053425b8c6e111c73d85af226e096c5bb8d2f0286384212dd137088e39ec31b85af04b6160c5f88d5d028639ba12dc5af26e251046b04151813a001c73181511aa902f614b805900a6096c89f80071c9a01242598bc308a248d492b85d10a3202f40ae425b80a6016412d8e571bfe18dc2c180071c9a0e2c72d9293250e200c42993b124690e2e00391031c990a8e011916484b7016414b838b00fe0e54037c06f093212cc22392651cf6012476d85d124ae0a8c29085bf08b2147438886c504b610ba1cfcc8b191e160c9b84395800e320c31b845d1cf616bc3d2438b8056118401e886d24ca019404e8529000e398c31b8583133d0a5e02c807f010a37b466c83951a720e7c14b8e1b07460e2c63443a3800e388c1b9d137252a38c214bc0071c462e5422382970b1a3e94a63837304c50e7e25180071c4637b403f8e2d046e05b41cf8e1b26924dfc21e863118d244dc718439f89464d2c318839b814e38c21cac0071c460e4e045804905221f54047438b887a526a1bec23525cd0dee4da8f8510a60b7a1bcc74310a63e1439d8bbf1a9a0b7c72d43738dce0de438d43659bfe10f462e433d867a395a193caeb059b33fc11dc6732271074e22889b313824ab428a85d70ba22c6c38d83d707c208ea0d0c58d248e13fc8a185bd0b7e02fc00e84eb0ced036e60a88cf19fd029e22e87d52112174c25880090d4e14542f682151c7e3b72042c08500b1023e2238dd8810b18dc1b940599c52021472983f300a6356c02c80a70b2a023c24d81950ef6321c06d8e6d0c6612a482c87491e9e1ed429d8f870af5036e714877b190e06542ca8beb17ce3ad49f48e5f086a174c25891570bb217d490c91e9264e3e4c0e98c88811f014c6ad8e2917ca2fa467b80790e861cec7c288530e8e02ec736808f059902ee319827109520a641218ebd1e123ddc8b392e30c2e086c9468037074e42f2053c0591ca6) (ReplayFast.packedGroup 6 0x44e8ab8009010103b60e7813b1cb62f0c5a440b98e8e3382046cce918f6023405c90d71a9902e600380790e861c9c9fd8e4c811b073c0468e5b000e01e439d87471c9a02e4076913a81732c245a4408d811a073c05c8dff1cb6001c72691bd0e823b240b68583252e10d48df81b9015102e6003829703aa02e4089408d98f606840e7808d1cb6001c72691bd0e861c9c12780ed84ca03b2046c0071c9a05640e780790e861c9c1278265011a03b631f83131691023603c87430e4e094c127873f0e661cec3a38f711a9e3804251803304e6192404681ad08a2166c9fb86cf288612e4302822d0b72486c02b82af097a04040768a6082b306840ac41d18c6250c20d0c0790c623f2ca8c84b882b3001c7268125a206396a089ce4f1c0238e402484b31c6e3b5c1268dd68213160c0839023077a411c7e587fd0e7e1ccc39d87470066128c89d80572596099484b406f8db216eca07917480d318cc2434037800e33c200cc019219e01bc01b87bb02120d040038e2300d233c2084c019006e1eec67b801900de0d047c584fb024a166c911851b006e0f9c07d8f2d029e01dc3a187271cda3abc7144069800e009c092845f1cce01a46aa4037806e433c00c40ff800e33ba05ec0cf004100de01b806f8032009c02c806f049100de00c8641022600dc05480bd00b218bc05480071c423e5466940bd9c4e02f40898cd4817b01643178f9480df178c2f3878908e64d7201bc019004e016422f80370492178c2f3878908e63f8a01bc059003201bc320862f006e0d0405e8159000e337456c8cf3192e120c95440bd9c8233e46768c9919ea0f247bb406f88be39ec2f39036806f006402c862f017a0d0405481250c82009c0378036817b00643208e4100b218bc1a080791f2a35645f08bdd017639aa01bc0070211006601b801901160a4201bc0191c36044c05e8037003201643918c93094618bc9fa40bd80323364092843500f21cfc3ed875b213d00de00c8cd5003234d400c80590c760b3a00cc01900b206440d080bd01fe0a9c3bd8ad115aa339420d862f03aa32542518269226e33ac75792b30646443c44a89430f2a3b3410d83a7006e08b411987850f3e1cb43d7835305561f343d68ca9251a52048e840ff834201640c882a7017a068489b80ff03fe353a07fc059034202f40e8913701fd074605e81a117622ed46a49137031e395205ec1a1003202f43bd8053226e0d940dbc0590c5e24aa0d0c0190ef608040d0820100b2064412181d1000e0a5c03c87430e4e3abc0db8e4e83a308040e882438486001c13642439a9221f4724420180a602f400c877b00b218bc10080071256325a100c0bd00321dec02c862f125632620fdd3ad262106860d08ce483a33cdc72940ff8c5e001c028807928ba1d0c22088530fd620d472d829904864a340a14085a1923b8c76940198226021402c8191054e03fc09d801881ff014c042c08519d2006407f808500f21d0c7b88e5b06f2483a09dc0071c9903fe0428019000e44dc136408581fe04ec042801900b218bc1a0832720c6324209dc019027644dc94a81d0827704ec00c418f817601e208ccf95015104260fd8d52810b0424042818f0232009400c80590c5e18ec14d83e70b3608040d6833d049208b419b8365a772327a19ec00715b2325c11d8cf2821302140c7811902110cde134919083f7001c19e8e64810b021407fc01901fe44dc7c584ed03f60cdc64d40ff800e33bc7478d52810b006402c862f08d20d9489b835301fe178c956849d01520fcc36c8f95010a327457589b486cb006402c80a9000e18bc7ca8ad9192e08ec31d8cf286a7009408c88d281771d0c05d873a8033394c02c8f8b09da18bc00c41fb8b7607ea1a0c63b00b10cf6a2e843500d10cde67e8ae30475042603c873f0fb61d0c75f80250e4645d421a84ed02110c6e0038d5280d309c431a80791daa1cec116874700d200c475e43198a82376a18ac0071cc90bc625194b6854f2b8415342ef888a046c283853882fb428c021844902f9081e08d818f040d0bb6352843085bf073c0bb42cfa6b638aa165c58d07590b1e21a85c3233d02ee7c288530e8e02ea14bcae1175d09b67478d46845716ec9f79174843b1d2404841db8e360ebc38841a1800e338a0a5c4e709d2052a0bbc447034102fe27f84970b1a02fc0bb41c188e61e1ca5585e10f1105f60be92050a4207049ae4159800e05620e0c4730859068624b81a082ef00744d1409582ee42bc04a41bf837e0cdc18c417da65e11cc013844925a6105a081c123213d03a627285a700c1035e23c80e8818748bc1678068810b39bc56e8de480df18dc7ca405fa882353202cc05900be01bc0038e2301860e4c69c80851c364cac0814085800e388c5ca81cf0932111c0158415082616f42df8457014e13ec6c58e31010a18c405482e920f5030e02f8059000e388c0378cd9018634e406b8e1b0746040e634843d08a2262c3188e310ba6441c2f6822d0b5e0bba06bccd9000e388c0e781d508ae166c0538d8b1c6218c44cf89ad01ae38b416584ff1325035e31888b11f2a411c0b980a90e7624949f6817d1b85030e0038e23172a073c045804905221f542238e31233e18c42eb82f11f260e02042c3e703b5017e02c8007052e017c0378637010a06543bd849b01ae0b1c16f80c30206))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc442987270ffa1a749b584c5019a0fe41fb824f04a61f2c3fa8275110e1eb46da85cb0c29011e25b809502460fd40518047280e465c3dd845d1cf616bc5d380a909be35c2023c123012a01b402384b7014618c425080a91da6202c4208cbd1d9a06f408a4047824602540e7806d006a10ec25b80a307ea0f8c2508af1008e32f42a082c90b02081c8d58cae824712dc04a863100da12846788ed90932095c091809d04be4dc491384be824702540368cf10c62501c24c802b0106053c22e83192852208a023c3e3037a520c02391bb273200549a8406d896e01d4017806c822b093c1298265065e03de04b9003002a539a04ac0950c62128407b809d25961ff47a78fc3000e097c08a8c9701aa34fc28f8d1b2a1e4eca08ac631094203dc04e8531259503de2508007065a325ca0387bb1a36202c69f40958c6212849a5806d83a2027200dc08d00da025407b801b022902f622380bc8037006c70891bd0e823f343a1872702da160c2598ae1039e11148cf92570a3219242eb8ee5024636746d841238bae145422287870b5e178476e8cb70d9e1b6438d87130152148c37b82db044d04562228cff017b467c0248071093200ac93280830b5202f473840f7855e0256046806d1cea02340368095000e073c145863f06260c3467840b785763e7c4b181a6812b0234036801b013a097c00381cf016e46f43a08ec90e8605b422e863f039e0c6404a926f0aca02a436786d50da213b41f28f970e261be407b81f7039a03ec29a40f7896a0a2c4308bd917aa18fc189845d0e4e022c04f83110012091420b8b730b5e3b742e184d5049e3a2412987f30f960e7410c879d050102de8de87411f9a05b4145863f08ba0c4c05b81ad038e071474e81eb03da08fc6d18101077a523c01685072806038406e82bb0b5e0dfc09840b7851618fc18991bd0e7e1ccc0b68075096a155404f82e1006202dc0838057045a18fc25a828b0626027c00482150c4e173c00a845d10c2523c091921f29ba0a2c18984b5013e00540048413082e085423b85bf0b7a3e740a69033028e08bc2f084a480433b743c3401b8aaa042408a817119fe475c1418e371ce212cc0248071093200ac8cb905d0036008407b80cf24ae10cc2ef841882e333fc3dd9197280e399c1fa849f006a379440591ab1b2d04561578aad23ad04260e780c080db02340368109048604545fe8cff039e0abc22282cf0946411c39d87471f461d04764873f0e6605cc019842503aa15541f7859b0c924fdca0b81b128be1b3c35e8c0102e206fc6f28541274e06d4052856909da427c080946500ae1c7425e8ef111cd05c69fb864907de505c35e8ef30dd6427c2df810102e2532a0dfc1bf26a211dc15342cf88ae36c2157c0071ccd045608481cf0207166c32183ef28be1174a0b86f90dea040c2de82eb022a46ec11f85d516e5040e32183ef282e1bd437c845d0b36517ca4f85ed022a173c08142a7801a44b2121c08d054e3582084c06d04860abc70880071cce42d401984a319fe04240b68425035a37946d891410f0e11dc2d782ce855f090c01984a300da001c0e782af0536027412f90b5006e46f40b6873b084a4dfc3a381ad0c5e3e8c13283131bb60b866d187870b5e487c167ccb7206607d2157c007052e02740848cf08487073c12142a784da0a6e0e78297896211144d9863f0ba60dd479381dc84db001c6aa42439ac207be00381a11aa901b60e7806d00564a7c24c8eed280e0a5c00381ef0946131a0f7c1ef1bba35cc1368dcc83df07bc1218d6a83df090c0f78dc6852f08cc14b8d131a0e202c24f82431a150a5e14b8d4505e2202a14bc243052e0fd424f834e852f34fc170880a8467340468b81ef8db2545419d406d83de073c03690b51c2242d4121809c80db0a5c6988583000e355c14d8d1300da08cc6a2429b800e355c2c18107088a499427693b32262442a14bc29b0932001c14b91171a150a6e14b809d067e355214bc1cf048712c401584470c7e174c4d981dd042a3c9a100c16905ca10a20f7c1cf03de001c6ed8de516ae2d220f7c1ef09460804697824305c107be0e782010db20a5c04e825f02de14ac21a81ef0a66469a14bc2970932090c8a081a11b050a5e136809d04be1174295426d8db211142af8e7a8487160c119c4450a5508063df80a8811b023463d40ed84920d22046c0ed011a080410d82330942131c7e88dd484673f4494f82570326002404384731dae09943188233049e1c9c76688031082180c2b0928684673b5c13284a11baa1504461905e840303b4250808d040208cc1218dbb04da202c6f8426d813a39c40d68dbb0e3e35e484e877110a604dc124c4b3009214640ae4243896e028c12182491b8a09362508631244d090e25b80a30e3e27841218249894218c430881ad1ce23932121c5831b9e35a47388107035a07ac7e68801250d08ce076821b865a3532100c4b70c62086c051823304861ff4250820084873d3c3c982ff27f638ca119c6310942095c0c38087010211cc0048ed704ca37fc96591790ff9086e11986310942086c69392271a7908ce12b8187065a18c42508d2725961ff47a7879328a6094c1f2838c843700cc13d8631094248f43a387fb04034b2c6ff41ff82f618fc1f18257010e0b0c07c847728a906e672681a1896211440acc9b3289d) (ReplayFast.packedGroup 6 0x6248b1807b0af504fe3e082af1ff20a2c813809b062601147728ee70399046e0728095006e20742ca83ef0012409c9cc813e81cb025400d81cf02360304813804500623fe4145863f062603940e384fc81cb18fc21e9307058208b42dd80e4823700dc04a801b023605d40b3871f0299059e00d809502ea10f40c68167055d04ce02484b31ce2057407d813308e906363189337241202a20bac43d170a39ba0a6c43d170a05340b3d42523ad0536003809d1042369208dc037012a006c21e81cf1fa2046c0a6871f07c62e146f290191b6105360e7801b006e025408d8fd1029a006c21e80a9170a0cca0a6c18d087a02a40a68b851bc90536003843d07e60f740b18e6708a2247208dc007087a2f4c08d8257253e064c043800908e64e649ca834c8237100c5c28484812b02540a681cf03dd00460c6811b0021053600d80950f82358204ac037003610f476388fb04ae0f5201bc01b0ed200dc00381cf034233c201bc01b0ed21f0467f401b806e386c04a913f0035025625b8095006e0d0204ac01b006e001c16f8cd308d6389200dc037003638b201bc03718f600dc04a811481ff303c9ad8c24812b073c01b801b02ee322a01bc01b006e025407f813a826b073c0d04095839e068404a412384ae067c08940b9939a46a204ac037003602e409180ff1cae47fc7708135013a001c7198d99020e059c16b80951b9e0624a814135a3fe3f4440e800927323bd40ca8ee123fe02a46cf8dd50662083204ac0951fb903fe89f80fe824702e401b81cf003602f472b80eda3fe12cc36580ed0966475c1418049240e2b84879819507d246ec6b740b9806e006c05c813b227e0c6c0038e650207066c82840b9806e006c05c821b1cb502e62228e7b0b5e1264015841309da450c8a080b91abe343c0818d2d020e048c68f87bf1a82059c16b945120c2032a091d1412286343c0838d5f0b5e111420984ed22161d7c7b894508207343ca0387bb1a3e35040528efb12c102e62228e7b0b5e00ac8a18e6f0172514204ac80d0ebd00de04a81030716073c00d8095006e040c73a80ff09fe125c145863f248e0c4c2d785bd0b7e3edc03c87431ee2449a081c007012a073c0dc8037012a006c0e7810302460a5c04e826d094613fc24b80070c7e491c8b5845d0b7a16fc2098079001a1d0c39d87c90e8e44ec807914504ca06b41898fb71b46376c0b29125246e3fac36780a9065e082c1ae4123852e03fe0038e62806f025401b81cf000e338c56b8b48806f0a6c01b40958036025407f8e5b19d2395c09184b7005e37fa091c00703a2393c2ca83ef0c9201249cc90be81ff025400d80ff1cb633a409181351a9601e47e587fd250e1604a7c4123824633a209ad0d719d1048e25080070246351c6938d3d08a218c40b585b709724dfc2d786cf0b021924a47895d056a1c6a091d42d086a18c409a40ff812a396c0e88ce8817f1924a0b40958036073c07f8095029a048c8b5845d09fe192405f858d0a5e14e428b812b05ea0914a6041239dfa4cc427f858f092e491c22e85bd0b7e104c00e8fb700123ee42ba9399032e0e841c38261024602a20a6c4b7029a001c732802f03a238120a6ccef19fa12dc0518ae9029a11cc32483ef27ee505c0d886bd27320024896414d99fa12dc051864907de4fdca0b81b12896478204ac0ff00360b7c04a4137a4ae10d4a088136812b39bc0a6809482e31d0c7e588530ffa2e941639336829b18c4250942d00f210d425c87431f96467c36788530ffa170c94386150b021bb4a304095812a33f207fc01b029a03fc01b800708d6399a07fc0ff000e354c86b8e64829b006c0e78177088a05343188e6e829b357467d81358c92049c4ae85810c9212e48cd86cf0b5e1c6c15a948e82631a9c176412383e207e429c408f8a1a4e0a00dc01b18d2006c09a808f0036386a047c01b024639d404741238036048c31d81e28247006c69c801b006622547184119896e011e31780588037006c0238115800e320a046cc8f096e0452023c08d0036011a08ac02f18b902568eb8265088a467c2e18ba522f2213a023c1cf008e0a5c6474047808e02543dd82570a3e3dbc0a78631272e081425084c50ffa3f0c1018564812b011c04a84a1019b02a44058c4c812b501c2508e43088e49942768631040a13143fe8fc3187a31cc0ba94ee808f3054023820529c5011e0238c3d27ee05cc318945a808f545c177401b811a006c0238095017a023400d8095008e073c06684b7005e045420d806d19990456222919f0b8601249cc91d704ca2e94429880307c618249438581027d03362aa84b70c6200bc73880cd022a197c091928702325362091c7fd1f96048a08ac0cd088a495c28c919f096e00bc3188ae10aaa00b4283841705ba069c0e68dbb06020eec2a081150bba16041ac88cb20f9048e03b8ccc822b105c2ee9490819b15548798e37088a467c06681a907d90336222802d0a0e105c2ee9468812b011c2508095065a03343dd851f0c6234bc2c192cb0ffa3f0c222926509da4ecc69040cd808e02541968631019a12642508445228239ec2d7811525961ff47a7941f0151045669284df1a0503360158499280e3bb4041814f0c6208cc2a0844503ea208a05cc0b910810256023841b00da0cb464e406d8c62128403c84b90e861cec7e586d50da2)) (q (ReplayFast.packedGroup 6 0x4d12040c0370942160c26287fd0f26001c9a59051192d01b68288d38806f05f4006401ba37a3f2c3fe8583098a11b40068027237a05b4206400d801a00dc63d8007006e320c00d91030101006e036800d003600dc7478c28810302ec040800d003601b401b8abb18522adc0c74081811a003400d8081017700dc647406d80da023601b811480db00dc0368c15001a006c31b808d088a39ec2d78084811b00dc614408584d21e9c300406d806e02f460a403781de003400d863700da00dc16c8cfe806f003400d829d096e0d04042800d003618dc01b408588ba39ec2d7800d003618dc3d2406d80ea01e404687431ee201b40068549003501b6006801b010a001c077806d1cca09ac05d406d800e01b473340ef801a03bc00d40bb8c6e40f2042c00d003602ec0a380ef00f21cfc399873b0e8e1d0c7c2863705e212247dd82f11ac2403c04281df1c21021611a8fbb077a0212076c05511e902ee006801b0c6e0df2046c00d02760034674808d001a006c7478d4c811b0034092800d0036022c14e84b700c60124259807903a605c2042c4a30066403c45f812681030d14250863502be0d8201bc2d91cb5003605d8037000e320c0768081010a0034091808c810302140768113001b00dc00680ff010251040768037023610dc09b8c83001a01fc0d0411b8102128c01b800d01fe4d84260400d801a02ee14e80bb026d020601b84b702360a740298081068230aa08dc03701da02140e7811b026e0d8c00381a1184904de01b8081191d046e0468115006f00dc9998037053a020425b805306823582077c29d017712dc1a040818176020409f8ab7047502ee25b8081053a014c08d4081810a03b404086090225020609f8c8b010202ec04280ef030e18c4006813f09420fcc62e8583259641f43fe87fb0a761e4c3a3827b137e06b49db81488103020408dc13f185103be09f8c8b027e0fcc077829f189903be09f800d18b902060038085017603b412b800d027e47fc07781870102021c00484731dae09945c2843501fe4a1c4018853174a170c8cf8c8281ff081464540ef801a02ec076808523fe001c09f840307e612dc07f80ef013a09f414f8c4681ff003405d80ed010a1c7c8ff8007027e046c64080ef849204da05dc139182a12dc07f829d00a618d409c80ef094201e424487430e763e1442987470d3a30a413880bb22ce0aac0ef8a9e81ff001c09c80ef096e03b4046809d005e03fa09cc4a1080612dc01b90a7053a18d44d3806281df03bc09c8c1526b612dc14e823c82bf10d46e5414785f600da09fc037027310f41b0408d810a03b401b801b039e023460a87230272044e37383e50c9216340ed90be811b00dc60a81cf003600dc076800d022631746458723011a4d2c3188c8f027310d409ac4b102b1044e01b800d18ba03b409f9103006e323a006c08501da006c25b800d01de02240c98257071d033631f9024811b128c614400d810a03b401b801b039e03bc94f8009011a10d474082570326021c23b8473253e002400683e3022638dc9a8929b019a051a089d29f0012095c0c9808708e6023421a842d1db6087c38f83e30226175c09a83b1057e178c15c4135a6264df2089c3ed21e5023694f800904ae064c0438473043e11dc006871f23fe0f8c0468e3726a24a6c0a381ff07c6033610f8451047e3b6c21682b90bae52f49bd408d970a044c6278c8d203230fa042c175006e006c003808d010a126c09a8c6f1dc230dc2dd80cc826b03b40e781a102ea02140468037003602a409a8ee1093616ec09c8c3f019b033419d8ebf0d9e1f7c3ad93ca827351444208c291d9a414209ac4b30d9502160038037010a320a066c5bb29010216042813501d9021600d803701da021409c8181019a30549ad8c8e8273301c94a8c5e819b301494a8c2a811b05d404280ed006e006c0e7808d02be02a40038c83019a2a745a440cd819a31740aa8c290946034e19881af01a61d248d480010272094a0afc01b006e03b40428175011a02a462680cd18ba323c0b38c28819b001c1f980a91dc203349609027188e0dac61b40cd800e320c25980491ce2057407d9257086a057a046c00701da00dc00d81cf011a320c60a84b10e4610d40ac408d811a00dc05480cd1829059e19881af02cd02360038037003602346418c1525b61c8a046c08501da00dc0464181827e323a0bac037191603b401b81cf02ea001c0d08c8282eb021401b8c5d191e0934054416784f609544df413f896e00ba042c0a9010a03b40778ee1006e006ca14813e82bf2e1426b40cd819a01f43a18727273652fc60d40cd82be3132042c0a901de03b401b801b080612dc0e780851fa2033455a8c270b76072421b827d16923234a729050819b1b64066813e829b1ec40dd413f987a16ec19d40cd9dda11dca5d832f0b763642042cc8b010a313436c8163027e323c06080cd1851021604284d70806033406082b0819b128c066413f8c620fcc2a093ed1082206c9ed85fe810b1284318801110160214616411b8c6212841f983dd138630b2077c0ed006e006ca1d8c1481db00dc63440e58052060496a80ef010100de01b801b080603b408c80e481db12dc251829081cb16ec1a540958d4a196c33385c10bdd00de0e7801b01ca025401b80ed23fe046c2c6807b0c9204fa03dc49b0a9a) (q (ReplayFast.packedGroup 6 0x18fc12b83e301f20b0c043847308ee11e494d921d047d016e02d8018844f12449e1421f8032057a10dc6612115084e22685d30c7a17b206bc211267a41ca026c63d095a174c979949d009a035a039c0730a9a10ba0d9c4ad089a1ada08ec15f028211ec08a40698c8a119c123947b057a047201cc63304e212a41e28069077e4b943d0879f03663d3c3a388190c063a9475e88751e1216c401c91611f82172a106c1af0229082e0198154840f05e455341ed82ca07b2102d0f105d21a5420c41f5830e06fa0f7c1f522e9024674880908037006c23381ee826701c409940a78c76029a0fbc66d03ed023e24b808e84070bd414941ff8a9e49b20eec63f03b907de33282a482ab12a40aa400da49243e400640d381a6040a0aac27b1d75034e0aa80d283eb2d0c3ef41ef8c96008c1239378800f001c9c541ed800e247a0f1c00710dd075e00394d283a7001c55741d1800e2ac20dfc0071c8106ee0038cf88373001c5f341b5800e2fa20d8c00717c906a60038e0a834f001c664419b800e32e20cbc00717dd06560038bea831f001c5b8418d800e18e20c4c007087d06060038e2a82fb001c67a4175800e39a20b8c00719ed059e0038e0882bf001c6434151800e31da0a4c0071ca1051e0038e528287001c6cd4141800e36a209fc0071b5504ee0038c388273001c6554137800e361a098c0071cd9049e0038e6a824b001c7144123800e37a208dc0071ba104660038d6c822b001c6f04113800e377a081c007189103fe0038e6081d3001c72f40df800e368206ac00719d902ee0038e5c8163001c5e7408d800e3162036c00718c9018e0038cd480bf001c6864043800e356a00dc49500463a2c9b482b7089d003616b83350195001e00684b700be010c00d8f37000e4a54a61401b8162003402f804300c6023401e8637003603a48ab92352526170c9a5806d1cae037c6cf406d803601b472d40b1803612dc0068063053a00646ff408d80363532036c4a1000e18dc00680511ef60bf425c874310a611045d286150fd609bc7a9406380360034278801b1a9a010e02f8e8f00da017c006804306e6018c021c00d00da010c02f84a3011a1c8c21a8247226e01e42dd8fcb0ffa4e1405d84c50c5e035400682470036523c2c681d70161035694a85bb1b623cec73740bb801a091c02f8723086a006c2c084bd16b61924a4786cf01631c440ed88ee811b0034036805f226e115400682470036396c25d85b680ff1634a7c406d80be03a403c873f0fb645d42dd87430e4e3afc7b88fd70946003402887f90c0a51242ad82730161018e00d8e1a80bf017c0068063096e001c036807f1e6e530a036c06300be01b49dc807f800e006c0068d4d05463932036c08d00be006c1cb405f811a0464031800d00da017c05d9137022601fc06a892b1c6103561f984a301aa131483e87fd1e9e1f642dd9175227217fc2ad8e2c81ab12dc00680190b06035203fc08d00c60464036805f0176128c03f84c50ffa3d3c7f9407f833e126c0068455008604c425b801900fe160427c85d1255a11fc0a040bb80c6023408c806d00be001c4958e2280bf128c04584b7001a006400d8bbf1c3637fc0038e4d226e115472d86730176514c2e186cf255a11cc23f805f1cae0544965405f8036067c9ba805e81ab08dc5f8823a80db023408c80ff001a040c89b8113015201b406a8e3080db022c7f9884110963b34118806d04e20efa089c4b7001a00646f68b7704b5040e04680ff096e001c5ea8e2304760d0473340ff815212dc00680190036386c06a8dfe811b0234031800d1312008c1698247003635346aa84370c920f54077c257258d0236031808d001a008c169829d02c2091c0038e6717b618fc1fd8304811b02340068023048e2e1421a806700622252046c00d00460b4c0744063803612dc0468063011a03bc003800d15d6336467891370599023600684b701de3cdc64e800d000e33c4123913719fe115404640ef803633a2037c4f300dd03a600d813a81ab18dc134887f077d02ee31884a104e2050c42a885304621d4440182ab22ce077c909408d84f61e444208b62803712dc0468341003502c6744825304260c3c3c689b8813b0e1496e408d801a04bc00d808188be091c31f934529ae52b4a1a401b801a190400d40378176414200dc007003600dc731401b800e023401b84b7001a02044c4801904be02747128637003602c4679401b8c6e006a046c007011902c624c803d004e11847fa806700ca499429485e7133d023601b800d01022624318808d094212dc00c809d01aa4d2c05840d5801a02044c4808d268502c625b800d00320274669926119b9023600380370102003404689890c62128425b801904be02c404e408d806e02040068989007a01c40138461011a0f4c802859d1cf649940328529022e0904074408d896e003400c825f06a2334a040c03701020c5401b8081011a0c6a05dd33d2901023601b8081000e040c9ad8cee8103020401b809d096e00341468018810302042c18037000e023471294411aad02362c184db0c6212840038037011a4d2c64b408d810200dc2c192870ffa3f2c03c800719a62b640a840818102001c01b8e66810318c401b80811db2095c2508583000e13143fe8fc31e9e023406a8d3e811b12842c184c50ff61d1c00684a11f9e) (ReplayFast.packedGroup 6 0x12a40af803325d9000e00080030e3e06fa001c00302de059a001c001009e000c475820b0119000e001803302aa013a001c6d9068614fc0278001095223ac0694001824a032c045800301ca0002001c0a70116002c14a804f024a09c411781cb1259000609280a7010a06fc0b3804f028200045a1875e80030f140b7804f05ae12a482887970e4e3f6c3a7835f1d7a000400180c90ab65072053c0a70066087a053c125009e0d5c75e4085814e04940278633277202142349181028d029e09280cb009e233c13884a90016022c046813b014e05a406281028197013c467821e818b061c48a40a7814e000c002874c814f06bc8ca821c812b070485640898bce0162036c5bb21621c8c744860500aa15740f5405ba85e002c9ad8130809f002c098404d851a010201fceaf0261005e17181a88027059c098819d01d1002e005804d0026166411340138026013422b800a802705040dc803f0026016c00580f502ea001c00b8088807f0d04005849709fe117492385bd0b7e16bc009804d0b1e007414e80c51f6e3ee42ba814f0d9e32da009c3410016013c14b863f009a016c027803f00da11740ba800702e200ac94f92651cf606fc27d85af0b7a1b6404a801307de505a04ac8b70299016e02d834081030a74062845d0c7e3b74a4f405b80160a740628297014e002c026805b02be0204005804d1a8601e439d874700da403c0d680330e861c9c7b893f70d9e0a74201860909720254302818d01be16bc42b817329961fb4116818921bd029e036804d0102002c99880bb07ea00ec053409587ea0252053c0790e861cec393874722e606b404ac7b10e3a04341294081809a002ca038170802f0fd400b404d801615b40b3800b009a06e404081152212022605380e88103013400580810a0e00b4045808902ea05b404a81ad019606fc3c385af1329032e05681832642038c1b48912812b013404a815f01160204005802d0a0e02240ba91bd0e761d1c0dc900f22e6029c1474095809a002c04085070c823db40ba85af02da025408a910901d252ac1168e88812b141c7b685af04ce26540df408182ce0134040814102be05940198107224601dc21a87430e7e3afc3998057045a02540df8341058a523a04ac04d02ca057c083803300ee1cfc3998057045a1cec3a380950372029c005409580da3e8c13283410c7e0f94160408182ce002c320804d010208bc0a08115054205d2040d13701020134005864103da0504823873b0e8e03a48b981ad07ea01b43bc803b07ea03aa040c00b0c8205d2026c00b009a45dc0b8404d809a02040b881670016014408e800b012a111493285050932147c0df8175028206e436c81f7040a3bcc953409582ce0144005811d0016147c0df817502821b6408380e902de002c0158499012a13b416b820101961d7c3ab87c90e8e0d7c0ef9172812b44f4005408182be0d04005812f01010136005803fa27e05c2005c03f0016051c2258094807f0374005803f0116013201fc0dd001600fc14e81790c8a12c422589b325e6174c84481dd002a002418e82891e4e3e8480393a10366148c2f6869301c10376005845100160d0425889b3053a05e45a4400b8c76002a044cf810222236a020d32500310096088812122220a14822400ba85e002a00bc4a723d5002e02c814700821c8c04480410e4610d401f8247270a005c08f800b004a523ca70821b0b46170407e85090a6901b604584a7051d01a60348112808301b40b0804119d101b6020814680d316ec1988d90808301a402080dd00da0144a1781bf053a05e40d080f98112072206ec03f0e3e01b60b0834080d350bc0b8404180da05840208069182a037465e8cd919f615041f980f9094e44dc67840dd807e037467d80a90db23364134888081bb02b408f802503060374276822b19b101a60368c15053a05e4034803e80db01b41a040f984d2417a036c15f11d600fa020c151007e3b840b8403f807e50bc0a3403fa85e050401f813528760d0201fc141008200fc09a817102ea01441a0806d011203e411c811481f303e403781be80db06e40364135808200fc02881b902ce05d48ad8435011204d41a0404182a200fc020817b02f223340ac404182a201040bdc29d068101060a8804102f2056609280e900db06545a4404182a2050401f8171024a10e425383f3006601040b3917f04460452020d17b298900fe01f8c7b008200fc036815910fa320a0acc041007e057c6348723086a30f4a1d8645095a3ebc62e8f7b0e7e322c3ed935e808301040ac8161892a4f420acc03f18290546256863d04a101060af803f807e01040a88e8f1c3505460a3866f19d1010601f8041028d00fe01f8465012b18f493a403f828200fc04a83410e4610d4123833902e902561a0803f00da1c8c21a863f048e1634159943c807f01b401f866f00820ffc67840418c8a12b42328e9708f20a740b0824729ae04a408b93d9296900fe1a0817100460a740e7863f048e11a499180951156010401f885080ff01fc0df406da26e31ec0a8817b226e01b40ac81b703a207ec61841d1836e3cec0fd8c66836f16bc1094159a26e0a7410384b100da112c0ac417ba6ce01b20a8c15102f601b20a8d137182901b689b815103a206dc03641d183a607445a4422f841a059a0bdc44b0c8d03e60bd829d039e)))) (q (q (ReplayFast.packedGroup 6 0x1c601b87990621005e3248016807300dc02780a30a26065a00bc01708ba3b643df809d295a0ad49f94017806e0a740e7809300e2005c1458ff90626071c0414017806e3f440058017009e028c0cb4017806e01c40498017053a073c7728039050e08fc18580ef011217dca2185ab20ad0226296852713da277a01cc03701263f4414e800b039e475c160823f038e02448014017806e3f44005829d039e022404e809300e23b9438c871b0d7a0284a2683b500722d7c8eb93af08e6005a050c03705161be4066409d806e3f44005829d039e02f40158499225a027425a80d8813b004c01b4071806e3f44005809b040611cc2598070812700dc7e8800b008a071403e90271ce202462398071a5aa005a005c037294e19342cb800b00e1022e48e80ed122102160f3891a80e300dc0e184af00fa01c4101864d0b2e022404288068113196c332945f08e252c2042c0370b2e12bc32684cf08f211dc0e1807d00e2080c813828b243a00541858ee5201a0afc04e80e681073b94066407d806e01140e2809880e300dc2578287038e400a037c03729a20192033c071006d018603e87430e823dc4764806080cb50bc0af40618ad608a4302405f8922421202dc4af006d012e03a83ef0006192400293f70d7a521a00dc4b5095a006a020c235024500fe09b82d9027d00f69a9803680732d7c37d83b92005005e01c80170146012c05d4039824e01040d44037a85e006a00cc037037e057c00d8019007a01c401c805f1e6e06640c3814708be13ec9ac90d1200a09042d38117016a018201cc17100b6057c01c80790e861c9c01f405b82be006400d8f37028e019c0f1817108be009c038803d21aa4684802835500ca016c067806080cf057c00d8989024a019c0af801b1e6e051c00c85070281019e0af801b03aa3cdc0a3864108be006428381ed00fa1d0c7c2873f203e019c00d8f37028e009c00c84ed007a26240ba80072416045488580471f11019e0af801b1312011c00c81d51e6e051c320850703da01f40ca873f203e1d0c7c28075006e06fc25c8f730d9e16bc00d8f37028e117c01e82210032141c01381e309da01c4033866b020244d406380a1044a17ca033c01b007a262479b8147004e006411682a9055a09941de8ff104ba030c1c8405b8612537a027cae1016100de0af80370036190402d403782be0d0c0ea8037009e05c201bc01b131200dc9a1814680bf006c8d0805b9e6e051a027c15f00362624027834300b606ac12c891280b70064276801b007a535479a8147086a3cf2027c16b02de05f2006c107282610e400680d48097006c0a380410282014c05180e923ae0994816935e808701040a3802f00a5010602181470096010409f8f370276013c09c87230872440c06f404f8082014c79b813b2582409c06f80090872020c0e481f48097051c025801b1e6e057c7ec80e8809704c40a3801b1e6e057c96d915a808704540a38043006e057a021c1470282434c3ae87dd26bd000600083168083000402f403b827206140cd40398036262409240379e6e006a00cc01b1e6e0062018d3f1003500660a38027003241fc7b6845f082611cc23c845f0036262412e85af006200dc00d898900a201e43a18f710e4e4eb40c08e890c02093c30282190c1e055c531403780c60d1c0dd403383da05a409c40319542009c01e92e90066019a00cc03707761a8c018801b15423fdc00d80371312006422f907f04ba3db41dd8031007a19ac78181291e1e073402c86fd0e0a0e4413b81be806f006c01e802708be4bac20940338bce4872018c01b131200f47b68117011219aa011c167005e04c200dc0010085002e2578495099d00060058001285e05d2005c05b0046002c67f80370062006c14e80390082333401980a90c6605c4249858b15e22bb401d92af0b8617448a684f9031632f201dc05b0046002c67f80370062006c6788f77276a1d2201cc05b004605c42c5800b19fe006c01b8031182a416423187490e961f6439987e7007233c421c84f723fa1d14203403980b6008c93d8170806f008c00d800b00b6190406d403180b633a4011c01b053a002c01180310262323c02091b724ce164494e8e111cce067c24e8de5007602e40544031a85e00c2019c039003500c6011815f0c82051c9dc801a8047006c005820b02624e7c11a8e5b0b76035a00dc01b285e049200dc01b0096008c0af8033009d008e00d806f009600dc011877b02ce458c991820d0062024a037c06f00b63362037c05b02e2006c02d806f294633c2037c03b009f055401bc00b1c62006c005804b0261006e00580011cde00dc0058001009e082c645801b1c59013e00081748097162c06840378002016c67d4001a85e0002008c2f70606012c18f40018002016c0b840058b3619241f7944c80070fbc05f40018002000c0df871f000a013c0a084f303dd000e002806f028200040088002800b000c0029197028d00160018005037e1eec0a3400580060014a03808c800b001402780070641001602784a9000600141f98146800b1eeca039197037e075c002880b023100160df86d908de001416b950f0711000e0018141006e08bc042909d02290216027827b0952024201bc08500060504001808b037e0234027845f1cf616bc01b408d828e01bc0a0408b8002116c042c04f04f6) (ReplayFast.packedGroup 6 0x5c2008c011009218bc010803300a604c403c87431f0a5002008d42f02cd003617c8309002d0026021832b0071000e013800300a6009c92385af0002000c00880150012069c14c81a88013009c27f849708ba104c00480030b1a14e400e92470b7e16f4000923921ca01240df801f03220b2c7db81f303f2003401290e103e1009e01480270926051a013c03f028d00460148011000200f40a3802b08ba13fc003802703aa163429792590a7203cc2738039001a0ca437381bf003e4fe2015c445007626da014c03d0051009e019800100de011403c806f0052051c013849700421d0c01b84150b5e4eb2011c95911f2079c4a94001a85e00a40a3942f0002012c0b34001a85e014ca178019004200ac08380230c660002015d42f003200a40a3804d093200ac0108399006a1cc43c182110b5e42ca01ac029028e1264015801900ae017401a843501fe105401dc03b0bba0122026c019046a0082022c019034d00e6028812a802f014400b403788be0192019c04d00c9009e01380648003001c00040318aaa00ca017c1d503d900b600381408047001c09f4015a85e0082008c02300060082003c01101d2010402380070016004401b8447005a00ec01c85d7012a1e1c03285e10bba00bc4a3898b222201544834011802a00c40278010806301048bb80590062006400a8053073206ea00ac05900620064010801521ba051a00ac0590062006401a8021046a01e439f873300ae04043a18ebf005a445c283878708e616bc10782d501c2005405580ad0089016622b80418052051a018c029028e013c0d3803100ca01040fe404f805245dc0a3403f80b6218a01bc04f006d0006000803e8083000402040478002011a029c0010681012e00085628093000402c404582ba00da021c0f1006d00ee8cf8036807340ec01b402fa40e00da014c0370002014a012c097006d008e0008e1a80430004092401f8002098a00bc001049500460008062801712cc01b4007809200da001c05f006d000601b800100220004003859b00950006a178167285e000c00081148007007c01b800702a601dca1780030282029401180370e76262403283f5006a1c72001d42f0006051c01b828b0c86002ca17916b005a141c0ca84b5053a073c00380750002005c22e82150f0e008475480252226178405785390e0e02da001c037000e000c011d10301d1007e01b8007285e01d401140139242021447a4011853a0422003d42f0c92000408a803702e200440098fa7253e06fc000801f20ba053c0ba80070db20cc43cd884b104a18141688568803f00dc0b8801100263e9c94f801f02ea02340df401f82e2051c01b801100263e9c94f81bf0002007ca148068803f0044009929f037e00dc36c81631dda11cc198813d0f86206c1ad801f077a16045d44013806e00440008009005600a400991ff07c6064c12b82bf0586021c2398099035a08b4132802f28ce046a017c22d04ca093ca338797029230440a14013806e004c0df802b131200ea009c03723ae099473881ad037e00a400081150282056c1b34011806e00e414e81cf000226240178013096a0a2c7fc902701360044022830b260e358c1dd82c104ae18942f081bf0bca39ec01dc0f9028d00be00080371ce212cc024815d01f6495c21a91d704ca04cc41c802b028d005e01b82151091004617b9128801700dc25a86f50bf618a2002c8f5120a079447f4001806e00042c6800b000a06f40bf905a801747fc03d4005800216342a6800b000a051c047803700ce13fc2c6829d039e26240bb864908ba00e4297853901e604ac17a82f307d609143e3871916e612d403540058002001437186dd053a002c0e78011034e063c001801704f10046008800b02e100460058001000a1b8c36e829d039e192401c8017005e004421a8722805f00dc017800301fd005e01b8b891f8a48d2008c03700021b8c36e86e70b1a153414e81cf096a0a2c04480110166005c2ea8ee50e32187c03985732201005e17390ea802300dc33b90070b9e3aa2002c649001600042c6829d039e00e40028037096648d45a485d70022076c4034005801600042a6800d028e00140d3800304f1003627f849722490016000858d0016005c002800d0006037a00bc5032235003601b898900ca0594006807e800b00dc000858d001604b44c4806501aa10e4002941300fd001601d93ff02710006005800102e9000e01b8989119a0192000c00b0006059c005801702e200dc002800b0c92000c01c829d039e05b400083db10921be411087130e3200243678581042a01840a34001806e262403291bd0e823f343a187271ee205b414e800b039e19240018039000a12d41458089002e218411f8043035a000415d809100da094c0a3832f16e6020421085d509f607fc0a5814100e20e1474e85812019000601b81ad001606d40d8829d039e12d414580890c12262403283bd1dca07a410b810b020a0002048c0370c9200e414e81cf047e0a2ca1c4043806e002c324800300720a740e78005096a0a2c044823f237a1d0c393801710c20c441f582bb04c200dc14584b5013e002400a800b00720a740e793a504a611dc197912d028a060c0214089806e0bdc18181c50621001601b800b0006005c0114003806e0a740e781bd0006030400283b501ed020e01b81c5279d)) (q (ReplayFast.packedGroup 4 0x1c0c38480248007000ca17801100420f140df81d500820004004801b08ba11cc2088015082a003c27d850500920644240847f0016007c00c80070bc600342d68b1b0cee0014381801d04fe068a002c003285e001c00881d5077a001429b87150346146c1da8082802b0044a178019000e075491785210a52004c4b48039060e005a009c003003e50bc003801103aa004c10481a3025a009a009d42f002200841e281bf077a0ed438a836f06e2244a004c003285e004401083c5037e07540008019000e004c0d1812d00fa00540048039064a009c1b68022804f50bc0088021003208d4a17801100420f140df8027070a24e2014d42f0022008400080190b5e391c0b84027802250bc01083c1078a252449e894b127e043c9124023802250bc00c893700410056009942f002200841e281bf00920ef400a83850e12008a00ac013285e004400c8015000600440ea942f00420f140df8001000e068c09683c1078e2424485867b0d56219c3dc92ff11fa0db447c4025a85e004401083c1078e0094484890d03b2242a012c011285e005400c40138002007c009801c803f000ca17800700220754017803102f90076a178011003223d400ac1070059004e008942f0032008400381d5001208d4488400580220ef400281e100250046a1780110002) (q (ReplayFast.packedGroup 1 0x841e281bf00020024239801b08ba11fc005801f0032104427d80150006022c003801307060012003c009285e010400084730036117420880150092) (ReplayFast.packedGroup 0 0x285e012431d81310002008402381a4800300a4a1780110082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34353 : (runProg 6 (evenMask 217) (s34353,get4 s34353 0) p34353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h2 h8 h18 h21 h22 h38 h47 h52 h54 h72 h82 h85 h108 h111 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34353 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z826,Z5192,Z826,Z826⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6683 u47 47) u111 111),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z7451,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R Z294 u72 72),Z3880,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1173,Z5813,Z1173,Z1173⟩,⟨(R u101 Z1896 101),Z6850,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z565,(R (R Z4741 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1387 91),Z6126,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2155 108),Z7037,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3294 128)⟩,⟨⟨Z702,(R (R Z4853 u8 8) u72 72),Z702,Z702⟩,⟨Z1544,Z6453,Z1544,Z1544⟩,⟨Z2435,(R (R Z7197 u47 47) u111 111),Z2435,Z2435⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z967 91),Z5351,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1787,Z6737,Z1787,Z1787⟩,⟨Z2850,Z7654,Z2850,Z2850⟩⟩,⟨⟨Z406,(R (R Z4012 u8 8) u72 72),Z406,Z406⟩,⟨Z1208,Z5970,Z1208,Z1208⟩,⟨(R u37 Z1961 37),Z6901,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 Z607 108),(R (R Z4761 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1421 91),Z6170,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2253 108),(R (R Z7063 u47 47) u111 111),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3321⟩,⟨⟨Z718,(R (R (R Z4886 u8 8) u72 72) u124 124),Z718,Z718⟩,⟨(R u27 Z1566 27),Z6512,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2511 u17 17) u53 53),Z7257,(R (R Z2511 u17 17) u53 53),(R (R Z2511 u17 17) u53 53)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1025 116),(R Z5421 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6767,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u128 Z2893 128),(R (R Z7707 u47 47) u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,⟨(R Z1252 u72 72),Z6024,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6934,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z645,(R (R Z4788 u8 8) u72 72),Z645,Z645⟩,⟨(R Z1498 u85 85),Z6226,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u37 Z2285 37),Z7122,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3376⟩,⟨⟨Z755,Z5075,Z755,Z755⟩,⟨Z1614,(R (R Z6550 u47 47) u111 111),Z1614,Z1614⟩,⟨(R (R Z2592 u82 82) u118 118),Z7337,(R (R Z2592 u82 82) u118 118),(R (R Z2592 u82 82) u118 118)⟩,Z3596⟩⟩,⟨⟨⟨Z181,Z3840,Z181,Z181⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z5491 u22 22) u124 124),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u116 Z1860 116),Z6819,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2933 121),Z7774,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z509,(R Z4460 u124 124),Z509,Z509⟩,⟨(R Z1354 u82 82),Z6072,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u121 Z2093 121),(R (R Z6987 u47 47) u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3194⟩,⟨⟨Z680,(R (R (R Z4811 u8 8) u22 22) u72 72),Z680,Z680⟩,⟨Z1527,Z6308,Z1527,Z1527⟩,⟨Z2345,(R (R Z7165 u47 47) u111 111),Z2345,Z2345⟩,Z3420⟩,⟨⟨Z789,Z5108,Z789,Z789⟩,⟨(R u128 Z1645 128),Z6607,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2677 116),(R (R Z7372 u47 47) u111 111),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z878 u82 82) u85 85),(R Z5314 u22 22),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6719,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2806,(R (R Z7463 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨Z298,(R (R Z3976 u8 8) u72 72),Z298,Z298⟩,⟨Z1183,(R Z5869 u124 124),Z1183,Z1183⟩,⟨(R u101 Z1901 101),Z6861,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z579,(R (R (R Z4748 u8 8) u72 72) u124 124),Z579,Z579⟩,⟨(R u91 Z1391 91),Z6132,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2159 108),Z7043,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u128 Z3304 128)⟩,⟨⟨Z706,(R (R Z4863 u8 8) u72 72),Z706,Z706⟩,⟨Z1548,Z6464,Z1548,Z1548⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7232,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z5361,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,(R (R Z6743 u47 47) u111 111),Z1799,Z1799⟩,⟨Z2856,(R (R Z7662 u47 47) u111 111),Z2856,Z2856⟩⟩,⟨⟨Z429,(R (R Z4024 u8 8) u72 72),Z429,Z429⟩,⟨(R (R Z1224 u8 8) u22 22),Z5992,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u37 Z1974 37),Z6907,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u108 Z611 108),(R (R Z4768 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1426 91),Z6186,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2262 108),Z7073,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3327⟩,⟨⟨Z722,(R (R Z4894 u8 8) u72 72),Z722,Z722⟩,⟨(R u91 Z1580 91),(R (R Z6516 u47 47) u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R Z7267 u47 47) u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1035 116),(R Z5431 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1848,Z6771,Z1848,Z1848⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7733,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R Z484 u2 2),Z4168,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6038,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2058,Z6938,Z2058,Z2058⟩,(R u121 Z3144 121)⟩,⟨⟨Z668,(R (R (R Z4796 u8 8) u72 72) u124 124),Z668,Z668⟩,⟨Z1504,Z6254,Z1504,Z1504⟩,⟨(R u101 Z2307 101),Z7129,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3384⟩,⟨⟨Z771,(R Z5085 u124 124),Z771,Z771⟩,⟨(R Z1628 u64 64),Z6563,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2616 u52 52),Z7347,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3603⟩⟩,⟨⟨⟨Z191,Z3859,Z191,Z191⟩,⟨(R u21 Z1151 21),(R Z5584 u124 124),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6824 u47 47) u111 111),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2937 121),(R (R Z7803 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4568,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1358 u82 82),Z6080,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u121 Z2106 121),(R (R Z6996 u47 47) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3203⟩,⟨⟨Z684,(R (R Z4826 u8 8) u72 72),Z684,Z684⟩,⟨Z1531,Z6312,Z1531,Z1531⟩,⟨(R Z2354 u38 38),Z7178,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3441⟩,⟨⟨(R Z798 u8 8),Z5144,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1649,(R (R Z6611 u47 47) u111 111),Z1649,Z1649⟩,⟨(R u116 Z2689 116),Z7426,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R Z5326 u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨Z1759,Z6723,Z1759,Z1759⟩,⟨Z2816,(R (R Z7481 u47 47) u111 111),Z2816,Z2816⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3984 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z5954,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1932 101),Z6884,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 Z595 108),(R (R Z4752 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1397 27),Z6146,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2170,(R (R Z7048 u47 47) u111 111),Z2170,Z2170⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z710,(R (R Z4869 u8 8) u72 72),Z710,Z710⟩,⟨Z1552,(R (R Z6474 u47 47) u111 111),Z1552,Z1552⟩,⟨(R u128 Z2475 128),Z7239,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z995,Z5372,Z995,Z995⟩,⟨Z1815,Z6752,Z1815,Z1815⟩,⟨(R u54 Z2862 54),(R (R Z7680 u47 47) u111 111),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4035 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1229,Z6000,Z1229,Z1229⟩,⟨(R u101 Z1996 101),Z6915,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z630,(R (R Z4772 u8 8) u72 72),Z630,Z630⟩,⟨(R u21 Z1455 21),Z6193,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2271 108),Z7080,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3352⟩,⟨⟨Z729,(R (R Z4900 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1590 91),Z6537,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 Z2547 54),(R (R Z7285 u47 47) u111 111),(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z5441 u22 22),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6781,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2917 57),Z7742,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z497,(R Z4314 u22 22),Z497,Z497⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6061,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2062 u72 72),Z6972,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u54 Z3166 54)⟩,⟨⟨Z672,(R (R (R Z4801 u8 8) u22 22) u72 72),Z672,Z672⟩,⟨Z1512,Z6264,Z1512,Z1512⟩,⟨(R u101 Z2322 101),Z7137,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3390⟩,⟨⟨(R Z775 u111 111),(R Z5090 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1632 u64 64),Z6578,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2623 116),Z7354,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3863,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1158,Z5676,Z1158,Z1158⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6833,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z546 91),Z4688,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1378 91),(R (R Z6084 u47 47) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2134,(R (R Z7004 u47 47) u111 111),Z2134,Z2134⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z688,(R (R Z4834 u8 8) u72 72),Z688,Z688⟩,⟨Z1536,Z6320,Z1536,Z1536⟩,⟨Z2374,(R (R Z7183 u47 47) u111 111),Z2374,Z2374⟩,Z3447⟩,⟨⟨(R Z803 u8 8),Z5174,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1653,(R (R Z6653 u47 47) u111 111),Z1653,Z1653⟩,⟨(R u116 Z2696 116),Z7434,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),Z5341,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1763,Z6731,Z1763,Z1763⟩,⟨(R Z2830 u53 53),Z7646,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3996 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1199,Z5962,Z1199,Z1199⟩,⟨(R u101 Z1938 101),Z6893,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2999⟩,⟨⟨Z602,(R (R Z4756 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1401 27),(R (R Z6151 u47 47) u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2205 108),Z7058,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z714,(R (R Z4879 u8 8) u72 72),Z714,Z714⟩,⟨(R u27 Z1559 27),Z6494,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2479 108),Z7248,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3787,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R Z5416 u124 124),Z1006,Z1006⟩,⟨Z1822,Z6756,Z1822,Z1822⟩,⟨(R (R Z2884 u52 52) u64 64),Z7695,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4044 u8 8) u72 72),Z460,Z460⟩,⟨(R Z1248 u72 72),(R (R Z6010 u47 47) u111 111),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2016,Z6924,Z2016,Z2016⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1483,Z6204,Z1483,Z1483⟩,⟨(R (R u108 Z2275 108) u124 124),(R (R Z7113 u47 47) u111 111),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3359⟩,⟨⟨(R Z749 u47 47),Z5025,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1597 91),Z6546,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u54 (R u18 Z2559 18) 54),Z7301,(R u54 (R u18 Z2559 18) 54),(R u54 (R u18 Z2559 18) 54)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3830,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z5462 u22 22),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u116 Z1856 116),Z6785,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2929 57),Z7757,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z504,(R Z4356 u22 22),Z504,Z504⟩,⟨Z1330,Z6065,Z1330,Z1330⟩,⟨(R u57 Z2070 57),(R (R Z6977 u47 47) u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u54 Z3178 54)⟩,⟨⟨Z676,(R (R (R Z4806 u8 8) u22 22) u72 72),Z676,Z676⟩,⟨(R Z1522 u22 22),Z6286,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2332,Z7146,Z2332,Z2332⟩,Z3413⟩,⟨⟨Z781,(R Z5098 u22 22),Z781,Z781⟩,⟨Z1640,(R (R Z6583 u47 47) u111 111),Z1640,Z1640⟩,⟨Z2639,Z7362,Z2639,Z2639⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3873,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1163 21),Z5770,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1892 101),Z6842,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2946⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1382 91),Z6106,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2144 108),Z7014,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3246 128)⟩,⟨⟨Z698,(R (R Z4843 u8 8) u72 72),Z698,Z698⟩,⟨Z1540,(R (R Z6330 u47 47) u111 111),Z1540,Z1540⟩,⟨Z2378,Z7192,Z2378,Z2378⟩,Z3469⟩,⟨⟨Z815,(R Z5187 u124 124),Z815,Z815⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6666,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2738 101),Z7442,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z827 u72 72),Z5195,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1712,(R (R Z6684 u47 47) u111 111),Z1712,Z1712⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z7453,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R Z295 u72 72),Z3881,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1180,(R Z5814 u124 124),Z1180,Z1180⟩,⟨(R u101 Z1897 101),(R (R Z6851 u47 47) u111 111),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z567,(R (R Z4742 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1388 91),Z6129,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2156 108),Z7038,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u128 Z3298 128)⟩,⟨⟨Z703,(R (R Z4855 u8 8) u72 72),Z703,Z703⟩,⟨Z1545,Z6454,Z1545,Z1545⟩,⟨Z2450,Z7200,Z2450,Z2450⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z970 91),Z5352,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1788,Z6738,Z1788,Z1788⟩,⟨Z2853,(R (R Z7655 u47 47) u111 111),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4016 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1210,Z5972,Z1210,Z1210⟩,⟨(R u37 Z1962 37),Z6902,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z608,(R (R Z4762 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1422 91),Z6171,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2256 108),Z7066,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3322⟩,⟨⟨Z719,(R (R Z4887 u8 8) u72 72),Z719,Z719⟩,⟨(R u27 Z1570 27),(R (R Z6513 u47 47) u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),(R (R Z7260 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,(R Z5422 u22 22),Z1032,Z1032⟩,⟨Z1845,Z6768,Z1845,Z1845⟩,⟨(R u128 Z2894 128),(R (R Z7718 u47 47) u111 111),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z475,(R Z4131 u22 22),Z475,Z475⟩,⟨(R Z1253 u72 72),Z6030,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6935,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z647,(R (R Z4789 u8 8) u72 72),Z647,Z647⟩,⟨Z1500,Z6234,Z1500,Z1500⟩,⟨(R u37 Z2294 37),(R (R Z7123 u47 47) u111 111),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3378⟩,⟨⟨Z758,Z5076,Z758,Z758⟩,⟨Z1617,(R (R Z6552 u47 47) u111 111),Z1617,Z1617⟩,⟨Z2594,(R (R Z7338 u47 47) u111 111),Z2594,Z2594⟩,Z3598⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3841,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R Z5507 u22 22) u124 124),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6820,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2934 121),(R (R Z7782 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z510,Z4508,Z510,Z510⟩,⟨(R Z1355 u82 82),Z6077,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u121 Z2096 121),Z6992,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z3196 128)⟩,⟨⟨Z681,(R (R (R Z4812 u8 8) u22 22) u72 72),Z681,Z681⟩,⟨Z1528,Z6309,Z1528,Z1528⟩,⟨Z2348,Z7173,Z2348,Z2348⟩,Z3432⟩,⟨⟨Z790,Z5123,Z790,Z790⟩,⟨Z1646,Z6608,Z1646,Z1646⟩,⟨(R u116 Z2680 116),(R (R Z7383 u47 47) u111 111),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z898 18),(R Z5315 u22 22),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6720,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2811,Z7466,Z2811,Z2811⟩⟩,⟨⟨Z300,(R (R Z3980 u8 8) u72 72),Z300,Z300⟩,⟨Z1184,Z5871,Z1184,Z1184⟩,⟨(R u101 Z1902 101),(R (R Z6869 u47 47) u111 111),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z582,(R (R Z4749 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1393 91),Z6134,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2160,Z7044,Z2160,Z2160⟩,(R u128 Z3305 128)⟩,⟨⟨Z707,(R (R Z4864 u8 8) u72 72),Z707,Z707⟩,⟨Z1549,Z6470,Z1549,Z1549⟩,⟨(R u108 Z2472 108),(R (R Z7233 u47 47) u111 111),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z982 91),Z5362,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,Z6746,Z1812,Z1812⟩,⟨Z2857,Z7665,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4026 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5994,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1985 101),Z6909,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z612,(R (R (R Z4769 u8 8) u22 22) u72 72),Z612,Z612⟩,⟨(R u91 Z1428 91),Z6189,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2264 108),Z7074,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3339⟩,⟨⟨Z723,(R (R Z4896 u8 8) u72 72),Z723,Z723⟩,⟨(R u91 Z1584 91),Z6526,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z7270,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1036 u82 82),(R Z5432 u22 22),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u108 Z1849 108),Z6773,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2904 116),Z7735,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z485 u2 2),Z4175,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6044,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2059 u72 72),Z6940,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z3149 121)⟩,⟨⟨Z669,(R (R Z4797 u8 8) u72 72),Z669,Z669⟩,⟨Z1506,Z6256,Z1506,Z1506⟩,⟨(R u101 Z2310 101),Z7131,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3385⟩,⟨⟨(R Z772 u111 111),Z5086,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1629 u64 64),Z6564,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2618 u52 52),(R (R Z7348 u47 47) u111 111),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3613⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3860,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1152 21),Z5592,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1878 37),Z6827,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2939 121),Z7806,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4614,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1363 27),(R (R Z6081 u47 47) u111 111),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2112,Z6999,Z2112,Z2112⟩,(R Z3209 u118 118)⟩,⟨⟨Z685,(R (R Z4827 u8 8) u72 72),Z685,Z685⟩,⟨Z1532,Z6314,Z1532,Z1532⟩,⟨(R Z2355 u38 38),Z7179,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3443⟩,⟨⟨(R Z799 u8 8),Z5158,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u128 Z1650 128),(R (R Z6612 u47 47) u111 111),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2692 116),Z7428,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),Z5327,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨Z1760,Z6725,Z1760,Z1760⟩,⟨Z2824,(R (R Z7638 u47 47) u111 111),Z2824,Z2824⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3988 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1196 u85 85),Z5955,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1933 101),Z6889,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z596,(R (R (R Z4753 u8 8) u22 22) u72 72),Z596,Z596⟩,⟨(R u27 Z1398 27),Z6147,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7051,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z711,(R (R Z4872 u8 8) u72 72),Z711,Z711⟩,⟨Z1553,(R (R Z6475 u47 47) u111 111),Z1553,Z1553⟩,⟨Z2476,Z7242,Z2476,Z2476⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1000 18),Z5388,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1817,Z6753,Z1817,Z1817⟩,⟨(R u54 Z2863 54),Z7688,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4036 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,Z6006,Z1232,Z1232⟩,⟨(R u101 Z1997 101),Z6917,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z631,(R (R Z4778 u8 8) u72 72),Z631,Z631⟩,⟨(R u21 Z1461 21),Z6194,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7108,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3353⟩,⟨⟨Z732,Z4946,Z732,Z732⟩,⟨(R u91 Z1591 91),Z6538,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u54 (R u18 Z2548 18) 54),Z7295,(R u54 (R u18 Z2548 18) 54),(R u54 (R u18 Z2548 18) 54)⟩,Z3577⟩⟩,⟨⟨⟨Z149,Z3824,Z149,Z149⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),(R Z5443 u22 22),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u108 Z1853 108),Z6782,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2923 57),(R (R Z7743 u47 47) u111 111),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z498,(R Z4334 u22 22),Z498,Z498⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6062,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2063 u72 72),Z6973,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u54 Z3167 54)⟩,⟨⟨Z673,(R (R (R Z4802 u8 8) u22 22) u72 72),Z673,Z673⟩,⟨Z1513,Z6270,Z1513,Z1513⟩,⟨(R Z2325 u111 111),Z7139,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3401⟩,⟨⟨(R Z776 u111 111),(R Z5093 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1634,Z6580,Z1634,Z1634⟩,⟨(R u116 Z2626 116),Z7356,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3864,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1160 21),Z5678,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1889 101),(R (R Z6834 u47 47) u111 111),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z548 91),(R Z4724 u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z6093,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2135,Z7007,Z2135,Z2135⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z689,(R (R Z4836 u8 8) u72 72),Z689,Z689⟩,⟨Z1537,Z6326,Z1537,Z1537⟩,⟨Z2375,Z7186,Z2375,Z2375⟩,Z3449⟩,⟨⟨Z804,(R Z5175 u124 124),Z804,Z804⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6654 u47 47) u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7435,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z945 27),Z5345,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,Z6732,Z1765,Z1765⟩,⟨Z2839,(R (R Z7647 u47 47) u111 111),Z2839,Z2839⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4000 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1200 u85 85),Z5966,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1940 101),Z6895,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z604 108),(R (R Z4757 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1402 27),(R (R Z6152 u47 47) u111 111),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2222 u111 111),Z7059,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z715,(R (R Z4883 u8 8) u72 72),Z715,Z715⟩,⟨(R u27 Z1560 27),Z6498,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7249,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3789,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1014 u52 52),Z5417,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1825,Z6758,Z1825,Z1825⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7697,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z462,(R (R Z4048 u8 8) u72 72),Z462,Z462⟩,⟨Z1249,(R (R Z6011 u47 47) u111 111),Z1249,Z1249⟩,⟨Z2019,Z6926,Z2019,Z2019⟩,(R u57 Z3124 57)⟩,⟨⟨(R Z640 u5 5),(R (R Z4785 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1494 u85 85),Z6210,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2276,Z7116,Z2276,Z2276⟩,Z3372⟩,⟨⟨Z751,(R Z5051 u124 124),Z751,Z751⟩,⟨(R u91 Z1598 91),Z6547,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 (R u18 Z2560 18) 54),(R (R Z7302 u47 47) u111 111),(R u54 (R u18 Z2560 18) 54),(R u54 (R u18 Z2560 18) 54)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3835,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z5476 u22 22),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1857,Z6787,Z1857,Z1857⟩,⟨(R u121 Z2930 121),(R (R Z7761 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z506,(R Z4363 u22 22),Z506,Z506⟩,⟨Z1345,Z6066,Z1345,Z1345⟩,⟨(R u57 Z2076 57),Z6980,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z3181 u64 64)⟩,⟨⟨Z677,(R (R (R Z4807 u8 8) u22 22) u72 72),Z677,Z677⟩,⟨(R Z1524 u22 22),Z6288,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2335,(R (R Z7147 u47 47) u111 111),Z2335,Z2335⟩,Z3415⟩,⟨⟨Z783,(R (R Z5099 u22 22) u124 124),Z783,Z783⟩,⟨(R u128 Z1641 128),(R (R Z6584 u47 47) u111 111),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2646,(R (R Z7365 u47 47) u111 111),Z2646,Z2646⟩,Z3635⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3874,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1164 21),Z5779,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1893 101),(R (R Z6843 u47 47) u111 111),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z557 91),(R (R Z4738 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),Z6108,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2145 108),(R (R Z7022 u47 47) u111 111),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3263 u111 111)⟩,⟨⟨Z699,(R (R Z4845 u8 8) u72 72),Z699,Z699⟩,⟨Z1541,(R (R Z6332 u47 47) u111 111),Z1541,Z1541⟩,⟨Z2379,Z7193,Z2379,Z2379⟩,Z3470⟩,⟨⟨Z822,Z5188,Z822,Z822⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6667,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2740 101),Z7444,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z828 u72 72),Z5235,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1726,Z6713,Z1726,Z1726⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z7455,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R Z296 u72 72),Z3882,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1181,Z5816,Z1181,Z1181⟩,⟨(R u101 Z1898 101),Z6857,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z570,(R (R Z4744 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1389 91),Z6130,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2157 108),Z7041,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3299 128)⟩,⟨⟨Z704,(R (R Z4861 u8 8) u72 72),Z704,Z704⟩,⟨Z1546,Z6460,Z1546,Z1546⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7228,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),Z5356,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1789,Z6739,Z1789,Z1789⟩,⟨Z2854,Z7658,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4020 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1219,Z5986,Z1219,Z1219⟩,⟨(R u37 Z1970 37),Z6905,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z609 108),(R (R Z4764 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1423 91),Z6172,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2258 108),Z7071,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3325⟩,⟨⟨Z720,(R (R Z4890 u8 8) u72 72),Z720,Z720⟩,⟨(R u27 Z1571 27),(R (R Z6514 u47 47) u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z7263,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1033 116),(R Z5425 u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1846 108),Z6769,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2895,Z7721,Z2895,Z2895⟩⟩,⟨⟨(R Z480 u2 2),Z4140,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1254,Z6034,Z1254,Z1254⟩,⟨(R (R Z2035 u8 8) u38 38),Z6936,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z665,(R (R Z4792 u8 8) u72 72),Z665,Z665⟩,⟨Z1501,Z6248,Z1501,Z1501⟩,⟨(R u37 Z2296 37),Z7126,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3380⟩,⟨⟨Z761,Z5077,Z761,Z761⟩,⟨Z1620,Z6561,Z1620,Z1620⟩,⟨Z2613,Z7343,Z2613,Z2613⟩,Z3601⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3854,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,(R Z5508 u22 22),Z1148,Z1148⟩,⟨(R u108 Z1862 108),Z6821,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2935 121),Z7785,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z511,Z4512,Z511,Z511⟩,⟨Z1356,Z6078,Z1356,Z1356⟩,⟨(R u121 Z2100 121),Z6993,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 Z3197 128)⟩,⟨⟨Z682,(R (R Z4814 u8 8) u72 72),Z682,Z682⟩,⟨Z1529,Z6310,Z1529,Z1529⟩,⟨(R Z2351 u38 38),Z7176,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3433⟩,⟨⟨Z793,Z5131,Z793,Z793⟩,⟨(R u128 Z1647 128),(R (R Z6609 u47 47) u111 111),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2683 116),(R (R Z7390 u47 47) u111 111),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R Z5316 u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨Z1756,Z6721,Z1756,Z1756⟩,⟨Z2813,(R (R Z7474 u47 47) u111 111),Z2813,Z2813⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3982 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,Z5891,Z1193,Z1193⟩,⟨(R u101 Z1903 101),Z6872,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z588 u44 44),(R (R Z4750 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1395 27),Z6138,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2161,Z7045,Z2161,Z2161⟩,(R u128 Z3306 128)⟩,⟨⟨Z708,(R (R (R Z4865 u8 8) u72 72) u124 124),Z708,Z708⟩,⟨Z1550,Z6472,Z1550,Z1550⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7236,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R Z5370 u124 124),Z989,Z989⟩,⟨Z1813,Z6748,Z1813,Z1813⟩,⟨Z2858,(R (R Z7673 u47 47) u111 111),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4028 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5996,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1987 101),Z6911,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z618,(R (R Z4770 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1446 u124 124),Z6190,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2267 108),Z7076,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3341⟩,⟨⟨Z724,(R (R (R Z4898 u8 8) u72 72) u124 124),Z724,Z724⟩,⟨(R u91 Z1585 91),Z6534,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R (R Z7278 u47 47) u111 111),Z2537,Z2537⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R Z5437 u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u116 Z1850 116),(R (R Z6774 u47 47) u111 111),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u128 Z2905 128),(R (R Z7736 u47 47) u111 111),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z488,(R Z4254 u22 22),Z488,Z488⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6054,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2060 u72 72),(R (R Z6941 u47 47) u111 111),(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z3155⟩,⟨⟨Z670,(R (R (R Z4799 u8 8) u22 22) u72 72),Z670,Z670⟩,⟨Z1507,Z6258,Z1507,Z1507⟩,⟨(R u101 Z2311 101),(R (R Z7132 u47 47) u111 111),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3386⟩,⟨⟨(R Z773 u111 111),(R Z5088 u22 22),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1630 u64 64),Z6570,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2619 u52 52),Z7351,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3614⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3861,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1154,Z5596,Z1154,Z1154⟩,⟨(R u37 Z1879 37),Z6829,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2940 121),(R (R Z7810 u47 47) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4616,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1371 27),(R (R Z6082 u47 47) u111 111),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2117,Z7001,Z2117,Z2117⟩,Z3211⟩,⟨⟨Z686,(R (R Z4828 u8 8) u72 72),Z686,Z686⟩,⟨Z1534,Z6316,Z1534,Z1534⟩,⟨Z2362,Z7180,Z2362,Z2362⟩,Z3445⟩,⟨⟨(R Z801 u8 8),Z5163,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u128 Z1651 128),Z6622,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z7429 u47 47) u111 111),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u22 22),Z5338,(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22)⟩,⟨Z1761,(R (R Z6726 u47 47) u111 111),Z1761,Z1761⟩,⟨(R Z2827 u53 53),Z7643,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨Z343,(R (R (R Z3990 u8 8) u22 22) u72 72),Z343,Z343⟩,⟨(R Z1197 u85 85),Z5958,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1935 101),Z6891,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 Z598 108),(R (R Z4754 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1399 27),(R (R Z6149 u47 47) u111 111),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2198 108),Z7056,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z712,(R (R Z4874 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1554 27),(R (R Z6476 u47 47) u111 111),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u128 Z2477 128),(R (R Z7243 u47 47) u111 111),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3784,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1001 18),(R Z5400 u124 124),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1818,Z6754,Z1818,Z1818⟩,⟨Z2869,Z7691,Z2869,Z2869⟩⟩,⟨⟨Z455,(R (R (R Z4040 u8 8) u72 72) u124 124),Z455,Z455⟩,⟨Z1238,Z6008,Z1238,Z1238⟩,⟨(R u101 Z2000 101),Z6920,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z634,(R (R Z4780 u8 8) u72 72),Z634,Z634⟩,⟨Z1470,Z6198,Z1470,Z1470⟩,⟨(R (R u108 Z2273 108) u124 124),Z7110,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3355⟩,⟨⟨Z735,Z4948,Z735,Z735⟩,⟨(R u91 Z1592 91),Z6539,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u18 Z2551 18),Z7296,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3578⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z5445 u22 22),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u116 Z1854 116),Z6783,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2926 57),Z7746,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z499,(R Z4348 u22 22),Z499,Z499⟩,⟨Z1307,Z6063,Z1307,Z1307⟩,⟨Z2064,Z6974,Z2064,Z2064⟩,(R u54 Z3175 54)⟩,⟨⟨Z674,(R (R (R Z4803 u8 8) u22 22) u72 72),Z674,Z674⟩,⟨Z1516,(R (R Z6274 u47 47) u111 111),Z1516,Z1516⟩,⟨Z2329,(R (R Z7140 u47 47) u111 111),Z2329,Z2329⟩,Z3403⟩,⟨⟨Z777,(R Z5096 u22 22),Z777,Z777⟩,⟨Z1635,(R (R Z6581 u47 47) u111 111),Z1635,Z1635⟩,⟨(R u116 Z2627 116),(R (R Z7357 u47 47) u111 111),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3620⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u21 Z1161 21),Z5694,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1890 101),Z6837,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4733 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z6094,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2138 u44 44),Z7010,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u128 Z3239 128)⟩,⟨⟨Z690,(R (R Z4838 u8 8) u72 72),Z690,Z690⟩,⟨Z1538,Z6328,Z1538,Z1538⟩,⟨Z2376,Z7190,Z2376,Z2376⟩,Z3463⟩,⟨⟨Z806,Z5177,Z806,Z806⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6656 u47 47) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7438,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),(R Z5349 u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,Z6733,Z1773,Z1773⟩,⟨Z2841,Z7650,Z2841,Z2841⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4004 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1201,Z5968,Z1201,Z1201⟩,⟨Z1958,(R (R Z6896 u47 47) u111 111),Z1958,Z1958⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z605,(R (R Z4758 u8 8) u72 72),Z605,Z605⟩,⟨(R u27 Z1403 27),Z6162,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2250 108),Z7060,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3317⟩,⟨⟨Z716,(R (R Z4884 u8 8) u72 72),Z716,Z716⟩,⟨(R u27 Z1564 27),Z6510,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u128 Z2481 128),Z7251,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3791,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,(R Z5418 u22 22),Z1021,Z1021⟩,⟨Z1831,(R (R Z6759 u47 47) u111 111),Z1831,Z1831⟩,⟨(R u116 Z2891 116),Z7699,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z463,Z4052,Z463,Z463⟩,⟨(R Z1250 u72 72),(R (R Z6012 u47 47) u111 111),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2028,(R (R Z6927 u47 47) u111 111),Z2028,Z2028⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z642 u5 5),(R (R Z4786 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1495 u85 85),(R (R Z6214 u47 47) u111 111),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2281 37),Z7118,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3373⟩,⟨⟨Z752,Z5071,Z752,Z752⟩,⟨Z1606,Z6548,Z1606,Z1606⟩,⟨(R u116 Z2570 116),Z7305,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3837,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z5478 u22 22) u124 124),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6788 u47 47) u111 111),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2931 121),Z7770,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z507,(R Z4364 u22 22),Z507,Z507⟩,⟨Z1349,Z6068,Z1349,Z1349⟩,⟨(R u57 Z2080 57),Z6983,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u128 Z3187 128)⟩,⟨⟨Z678,(R (R (R Z4809 u8 8) u22 22) u72 72),Z678,Z678⟩,⟨(R Z1525 u22 22),Z6305,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2341,(R (R Z7158 u47 47) u111 111),Z2341,Z2341⟩,Z3417⟩,⟨⟨Z784,(R Z5100 u22 22),Z784,Z784⟩,⟨(R u128 Z1642 128),Z6605,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2674 116),Z7368,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3637⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3875,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1167,(R Z5811 u124 124),Z1167,Z1167⟩,⟨(R u101 Z1894 101),Z6846,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z558 91),(R (R Z4739 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),Z6110,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2148,Z7025,Z2148,Z2148⟩,(R u128 Z3292 128)⟩,⟨⟨Z700,(R (R Z4847 u8 8) u72 72),Z700,Z700⟩,⟨Z1542,Z6341,Z1542,Z1542⟩,⟨Z2380,Z7194,Z2380,Z2380⟩,Z3472⟩,⟨⟨(R Z824 u72 72),Z5189,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6681 u47 47) u111 111),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u54 Z2764 54),Z7447,(R u54 Z2764 54),(R u54 Z2764 54)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),Z3708,(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17)⟩,⟨(R Z829 u72 72),(R Z5313 u22 22),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6716,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),(R (R Z7456 u47 47) u111 111),(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨(R Z297 u72 72),Z3883,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1182,(R Z5866 u124 124),Z1182,Z1182⟩,⟨(R u101 Z1899 101),(R (R Z6858 u47 47) u111 111),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z576,(R (R Z4747 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1390 91),Z6131,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2158 108),Z7042,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u128 Z3300 128)⟩,⟨⟨Z705,(R (R Z4862 u8 8) u72 72),Z705,Z705⟩,⟨Z1547,Z6462,Z1547,Z1547⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7230,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),(R Z5360 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1791,Z6742,Z1791,Z1791⟩,⟨Z2855,Z7661,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4022 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1223 u22 22),Z5990,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u37 Z1971 37),Z6906,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 Z610 108),(R (R Z4766 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1425 91),Z6185,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2260 108),Z7072,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3326⟩,⟨⟨Z721,(R (R Z4892 u8 8) u72 72),Z721,Z721⟩,⟨(R u27 Z1572 27),(R (R Z6515 u47 47) u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),Z7266,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1034 116),(R Z5427 u22 22),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z6770,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7725 u47 47) u111 111),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R Z481 u2 2),Z4156,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6036,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6937,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z666,(R (R Z4795 u8 8) u72 72),Z666,Z666⟩,⟨Z1503,Z6250,Z1503,Z1503⟩,⟨(R Z2299 u47 47),Z7128,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3382⟩,⟨⟨Z764,Z5081,Z764,Z764⟩,⟨Z1623,Z6562,Z1623,Z1623⟩,⟨(R Z2615 u52 52),Z7344,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3602⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3858,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1150 21),Z5568,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u116 Z1863 116),Z6823,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2936 121),(R (R Z7789 u47 47) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4539,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1357 u82 82),Z6079,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u121 Z2102 121),Z6995,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u128 Z3200 128)⟩,⟨⟨Z683,(R (R Z4822 u8 8) u72 72),Z683,Z683⟩,⟨Z1530,Z6311,Z1530,Z1530⟩,⟨(R Z2353 u38 38),Z7177,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3439⟩,⟨⟨Z796,Z5136,Z796,Z796⟩,⟨(R u128 Z1648 128),(R (R Z6610 u47 47) u111 111),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2686 116),Z7425,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R Z5318 u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨Z1758,Z6722,Z1758,Z1758⟩,⟨Z2815,Z7477,Z2815,Z2815⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3983 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,Z5953,Z1194,Z1194⟩,⟨(R u101 Z1904 101),(R (R Z6876 u47 47) u111 111),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z592,(R (R Z4751 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1396 27),Z6145,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2168,Z7047,Z2168,Z2168⟩,(R u128 Z3310 128)⟩,⟨⟨Z709,(R (R Z4867 u8 8) u72 72),Z709,Z709⟩,⟨Z1551,(R (R Z6473 u47 47) u111 111),Z1551,Z1551⟩,⟨(R u108 Z2474 108),Z7238,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3512⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3763,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u18 Z992 18),Z5371,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1814,Z6749,Z1814,Z1814⟩,⟨Z2859,Z7676,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4032 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1228,Z5998,Z1228,Z1228⟩,⟨(R u101 Z1988 101),(R (R Z6912 u47 47) u111 111),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3105⟩,⟨⟨Z628,(R (R Z4771 u8 8) u72 72),Z628,Z628⟩,⟨Z1447,Z6191,Z1447,Z1447⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z7077 u47 47) u111 111),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3351⟩,⟨⟨Z726,(R (R Z4899 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1586 91),Z6536,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z7281,Z2541,Z2541⟩,Z3574⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),(R Z5439 u22 22),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨Z1851,Z6777,Z1851,Z1851⟩,⟨(R u57 Z2916 57),Z7739,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z492,Z4307,Z492,Z492⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6058,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2061 u72 72),Z6944,(R Z2061 u72 72),(R Z2061 u72 72)⟩,Z3158⟩,⟨⟨Z671,(R (R (R Z4800 u8 8) u22 22) u72 72),Z671,Z671⟩,⟨Z1510,Z6262,Z1510,Z1510⟩,⟨(R u101 Z2320 101),Z7135,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3388⟩,⟨⟨(R Z774 u111 111),(R Z5089 u22 22),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1631 u64 64),Z6572,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2621 116),Z7353,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3862,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1157,Z5639,Z1157,Z1157⟩,⟨(R u37 Z1882 37),Z6830,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2941 121),(R (R Z7835 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4684 u124 124),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),(R (R Z6083 u47 47) u111 111),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2122,Z7003,Z2122,Z2122⟩,(R Z3233 u64 64)⟩,⟨⟨Z687,(R (R Z4831 u8 8) u72 72),Z687,Z687⟩,⟨Z1535,Z6318,Z1535,Z1535⟩,⟨Z2367,Z7182,Z2367,Z2367⟩,Z3446⟩,⟨⟨(R Z802 u8 8),Z5170,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u128 Z1652 128),Z6624,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7432,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z5340,Z936,Z936⟩,⟨Z1762,Z6729,Z1762,Z1762⟩,⟨(R Z2829 u53 53),Z7644,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z3992 u8 8) u22 22) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1198 u85 85),Z5960,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1936 101),Z6892,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u108 Z600 108),(R (R Z4755 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1400 27),(R (R Z6150 u47 47) u111 111),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2200 108),Z7057,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 Z3314 128)⟩,⟨⟨Z713,(R (R Z4876 u8 8) u72 72),Z713,Z713⟩,⟨(R u27 Z1558 27),Z6486,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7246,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3786,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1003 18),(R Z5415 u124 124),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1819,Z6755,Z1819,Z1819⟩,⟨(R u54 Z2875 54),(R (R Z7692 u47 47) u111 111),(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z459,(R (R Z4043 u8 8) u72 72),Z459,Z459⟩,⟨Z1240,(R (R Z6009 u47 47) u111 111),Z1240,Z1240⟩,⟨Z2011,Z6921,Z2011,Z2011⟩,(R u57 Z3117 57)⟩,⟨⟨Z637,(R (R Z4782 u8 8) u72 72),Z637,Z637⟩,⟨Z1476,Z6202,Z1476,Z1476⟩,⟨(R (R u108 Z2274 108) u124 124),Z7112,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3357⟩,⟨⟨(R Z747 u47 47),Z4989,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1596 91),Z6545,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u54 Z2558 54),Z7297,(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3828,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1135,(R Z5452 u22 22),Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z6784,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2928 57),(R (R Z7754 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z501,(R Z4354 u22 22),Z501,Z501⟩,⟨(R u18 Z1324 18),Z6064,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u57 Z2067 57),Z6976,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u54 Z3176 54)⟩,⟨⟨Z675,(R (R (R Z4804 u8 8) u22 22) u72 72),Z675,Z675⟩,⟨Z1519,(R (R Z6276 u47 47) u111 111),Z1519,Z1519⟩,⟨Z2330,Z7143,Z2330,Z2330⟩,Z3412⟩,⟨⟨Z778,(R Z5097 u22 22),Z778,Z778⟩,⟨(R u128 Z1636 128),(R (R Z6582 u47 47) u111 111),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2630 116),Z7360,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3868,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1162 21),Z5703,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1891 101),Z6840,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4735 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),Z6095,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2140 u44 44),(R (R Z7011 u47 47) u111 111),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 Z3241 128)⟩,⟨⟨Z691,(R (R Z4842 u8 8) u72 72),Z691,Z691⟩,⟨Z1539,(R (R Z6329 u47 47) u111 111),Z1539,Z1539⟩,⟨Z2377,Z7191,Z2377,Z2377⟩,Z3465⟩,⟨⟨Z810,Z5181,Z810,Z810⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6665,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7439 u47 47) u111 111),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z5350,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1786,Z6736,Z1786,Z1786⟩,⟨Z2843,Z7652,Z2843,Z2843⟩⟩,⟨⟨Z352,(R (R Z4008 u8 8) u72 72),Z352,Z352⟩,⟨Z1206,Z5969,Z1206,Z1206⟩,⟨(R u37 Z1959 37),Z6899,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 Z606 108),(R (R Z4759 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1404 27),Z6169,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2251 108),Z7062,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3319⟩,⟨⟨Z717,(R (R Z4885 u8 8) u72 72),Z717,Z717⟩,⟨(R u27 Z1565 27),Z6511,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),(R (R Z7252 u47 47) u111 111),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1022 116),(R Z5419 u22 22),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6762,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2892 116),(R (R Z7700 u47 47) u111 111),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z471,Z4107,Z471,Z471⟩,⟨(R Z1251 u72 72),Z6022,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2032 u38 38),Z6930,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z643 u5 5),(R (R Z4787 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1496,Z6225,Z1496,Z1496⟩,⟨(R u37 Z2284 37),Z7119,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3375⟩,⟨⟨Z753,(R Z5073 u22 22),Z753,Z753⟩,⟨Z1608,(R (R Z6549 u47 47) u111 111),Z1608,Z1608⟩,⟨(R u116 Z2581 116),Z7333,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3595⟩⟩,⟨⟨⟨Z175,Z3839,Z175,Z175⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z5480 u22 22),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u108 Z1859 108),Z6791,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2932 121),(R (R Z7771 u47 47) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z508,Z4448,Z508,Z508⟩,⟨Z1352,Z6070,Z1352,Z1352⟩,⟨(R u57 Z2083 57),Z6986,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u128 Z3188 128)⟩,⟨⟨Z679,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z679,Z679⟩,⟨(R Z1526 u22 22),Z6306,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2342,Z7161,Z2342,Z2342⟩,Z3418⟩,⟨⟨Z787,(R Z5101 u22 22),Z787,Z787⟩,⟨Z1644,Z6606,Z1644,Z1644⟩,⟨(R u116 Z2676 116),Z7371,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3639⟩⟩,⟨⟨⟨Z290,Z3876,Z290,Z290⟩,⟨Z1168,Z5812,Z1168,Z1168⟩,⟨(R u101 Z1895 101),Z6848,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z560,(R (R Z4740 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1385 91),Z6124,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2154 108),(R (R Z7029 u47 47) u111 111),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3293 128)⟩,⟨⟨Z701,(R (R Z4852 u8 8) u72 72),Z701,Z701⟩,⟨Z1543,Z6343,Z1543,Z1543⟩,⟨Z2381,Z7196,Z2381,Z2381⟩,Z3475⟩,⟨⟨(R Z825 u72 72),(R Z5190 u124 124),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6682 u47 47) u111 111),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),(R (R Z7448 u47 47) u111 111),(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34353 ok34353)
