import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s31762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864776899690758172) (lf 57349) (lf 57349)) (node (lf 12148121733) (lf 1026930677478359080) (lf 12148121733) (lf 12148121733)) (node (lf 14966972615) (lf 693629113969360904) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 8781650092559614853200) (lf 2040053) (lf 2040053))) (node (node (lf 92919001325701) (lf 1080971124496269356) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176664227982) (lf 1035937877941076026) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711753881) (lf 140746884644876) (lf 16711753881) (lf 16711753881)) (lf 141304358756543)) (node (node (lf 117110136348821) (lf 13423370336) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 999873890375589896) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 8191048004439824875540) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408153)) (node (node (lf 51129237020685) (lf 109961364111384) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575613) (lf 14765416540) (lf 12953575613) (lf 12953575613)) (node (lf 69826572574767) (lf 13959299140) (lf 69826572574767) (lf 69826572574767)) (lf 3277149))) (node (node (node (lf 1138823) (lf 783713205909569566) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 8855247897879028072492) (lf 15503532199) (lf 15503532199)) (node (lf 131955422773448) (lf 891787497708224520) (lf 131955422773448) (lf 131955422773448)) (lf 2023655)) (node (node (lf 1171471) (lf 864790093830291508) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530132) (lf 9150666030031676768320) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967070931) (lf 8117504218126684389388) (lf 14967070931) (lf 14967070931)) (lf 70926621089889)) (node (node (lf 14429642887) (lf 1080980471888609364) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 9529876494) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720617126) (lf 999880487445495828) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375413)) (node (node (lf 14832345229) (lf 7084324429206577840156) (lf 14832345229) (lf 14832345229)) (node (lf 12027736550504854511682) (lf 135802303053884) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140203773255855) (lf 140751448047696) (lf 140203773255855) (lf 140203773255855)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 864783496760524840) (lf 4630618117) (lf 4630618117)) (node (lf 7181131821) (lf 963864884700430380) (lf 7181131821) (lf 7181131821)) (node (lf 12544308438262509879316) (lf 7674485122781442850828) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114816699)) (node (node (lf 14026907785) (lf 109963646165050) (lf 14026907785) (lf 14026907785)) (node (lf 2023609) (lf 1117018065336205412) (lf 2023609) (lf 2023609)) (node (lf 14832803997) (lf 84671925010446) (lf 14832803997) (lf 14832803997)) (lf 3162371)) (node (node (lf 12416393365) (lf 125357412614240) (lf 12416393365) (lf 12416393365)) (node (lf 12953559197) (lf 936830094340128788) (lf 12953559197) (lf 12953559197)) (node (lf 893035) (lf 8781650059574266019860) (lf 893035) (lf 893035)) (lf 3547567)) (node (node (lf 10671546511) (lf 1080973872201596956) (lf 10671546511) (lf 10671546511)) (node (lf 647235) (lf 1112503470458011718) (lf 647235) (lf 647235)) (node (lf 8657969233) (lf 936857579513495620) (lf 8657969233) (lf 8657969233)) (lf 3178881))) (node (node (node (lf 13355786375) (lf 1144006673658003496) (lf 13355786375) (lf 13355786375)) (node (lf 15906349229) (lf 1117002670428586030) (lf 15906349229) (lf 15906349229)) (node (lf 14967038151) (lf 6936669403027247153164) (lf 14967038151) (lf 14967038151)) (lf 16443613373)) (node (node (lf 15944596496403) (lf 107215269396544) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543145) (lf 9150666050922397696102) (lf 4362543145) (lf 4362543145)) (node (lf 1004422578034032798) (lf 999877188910612494) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178765)) (node (node (lf 102815008792731) (lf 1144039659006836836) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 12617932860) (lf 12953575583) (lf 12953575583)) (node (lf 1639370194860933164) (lf 1062934181703090202) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3293515)) (node (node (lf 1581213) (lf 7895981169550786134046) (lf 1581213) (lf 1581213)) (node (lf 1053962173398139018) (lf 8190984947447971807240) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 2056439) (lf 1071978764487606340) (lf 2056439) (lf 2056439)) (lf 1026904287253135384)))) (node (node (node (node (lf 155655) (lf 954870333855924252) (lf 155655) (lf 155655)) (node (lf 1026919682631073954) (lf 1144024267790204968) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 14966972559) (lf 103363220307976) (lf 14966972559) (lf 14966972559)) (lf 2007269)) (node (node (lf 7379454317793297612932) (lf 1144021519279570988) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 483379) (lf 1080966172667281466) (lf 483379) (lf 483379)) (node (lf 1117010369560772760) (lf 891789696731480076) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445881521099734106334)) (node (node (lf 7822230218758660702340) (lf 126457260564582) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550665754) (lf 1112473779751305228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676963) (lf 108861583835156) (lf 15906676963) (lf 15906676963)) (lf 3162395)) (node (node (lf 10537361549) (lf 1144024266716463128) (lf 10537361549) (lf 10537361549)) (node (lf 17248559289) (lf 14899634270) (lf 17248559289) (lf 17248559289)) (node (lf 110620845065368920025317422) (lf 15972810820) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211615))) (node (node (node (lf 1204363) (lf 963857191004717086) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 8855274919476792344620) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 1071931485487398920) (lf 14698586323) (lf 14698586323)) (lf 17249018101)) (node (node (lf 1216014782356905990) (lf 963869285632622644) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12685058197) (lf 1035944475950366804) (lf 12685058197) (lf 12685058197)) (node (lf 16846119067) (lf 8191345237617185357836) (lf 16846119067) (lf 16846119067)) (lf 14167680482238152966240)) (node (node (lf 31337759285257) (lf 1144030866671910996) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221977645) (lf 693635709898276884) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121098343) (lf 7674737328758622568468) (lf 8121098343) (lf 8121098343)) (lf 3359031)) (node (node (lf 121508719730837) (lf 7084333436405832597532) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768159698950) (lf 1112510066856788028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762365821102) (lf 140752253354076) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 954855489308098600) (lf 10000375941) (lf 10000375941)) (node (lf 7181131811) (lf 1080958476085887020) (lf 7181131811) (lf 7181131811)) (node (lf 16443482325) (lf 9445372553860781031436) (lf 16443482325) (lf 16443482325)) (lf 17249034461)) (node (node (lf 1204243) (lf 102263910301754) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 1144040762612105318) (lf 1564839) (lf 1564839)) (node (lf 53332690034719) (lf 9530015758) (lf 53332690034719) (lf 53332690034719)) (lf 3260675)) (node (node (lf 12416393353) (lf 131948912312387) (lf 12416393353) (lf 12416393353)) (node (lf 12684992669) (lf 1112511163684077588) (lf 12684992669) (lf 12684992669)) (node (lf 1007723) (lf 108861986488346) (lf 1007723) (lf 1007723)) (lf 3260741)) (node (node (lf 14966841503) (lf 9371909845535072895004) (lf 14966841503) (lf 14966841503)) (node (lf 876611) (lf 990906279244038224) (lf 876611) (lf 876611)) (node (lf 141303419347153) (lf 1071965570347876420) (lf 141303419347153) (lf 141303419347153)) (lf 86870747275294))) (node (node (node (lf 13355901063) (lf 837764098019508268) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 864790090944610356) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 8117261023746805940236) (lf 122609976631447) (lf 122609976631447)) (lf 1153058959936815292)) (node (node (lf 46731190542357) (lf 1035935129564659776) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 666607515064238088) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 8191246159524894654478) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293453)) (node (node (lf 8043492070650799079562) (lf 1117019164512288870) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325179) (lf 1466436) (lf 17114325179) (lf 17114325179)) (node (lf 15906726061) (lf 8117504225823265783834) (lf 15906726061) (lf 15906726061)) (lf 3244369)) (node (node (lf 1368227) (lf 837756398552432670) (lf 1368227) (lf 1368227)) (node (lf 7449747535) (lf 78074452492296) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 8191291226307494019142) (lf 2056403) (lf 2056403)) (lf 1116976279800709144)))) (node (node (node (node (lf 548883) (lf 1026906486276390940) (lf 548883) (lf 548883)) (node (lf 1026919682631073924) (lf 8855473075661373751336) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1513271053890756686) (lf 120955406614536) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547829)) (node (node (lf 1155085) (lf 95666840535086) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 1035937878343729216) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 1062926485121695756) (lf 6376104027) (lf 6376104027)) (lf 9408965512754617893054)) (node (node (lf 5838675991) (lf 136352865214584) (lf 5838675991) (lf 5838675991)) (node (lf 855787295844221082) (lf 16577036300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6913024071) (lf 129752305074196) (lf 6913024071) (lf 6913024071)) (lf 3293467)) (node (node (lf 103914386186389) (lf 9371657643955939688476) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 15972810803) (lf 1630403) (lf 1630403)) (node (lf 140203907735783) (lf 122059079008326) (lf 140203907735783) (lf 140203907735783)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1026907585788018718) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 954873083708735532) (lf 2751782921) (lf 2751782921)) (node (lf 14698569875) (lf 9445624753240890982408) (lf 14698569875) (lf 14698569875)) (lf 2056315)) (node (node (lf 11745353871) (lf 1035935128759353396) (lf 11745353871) (lf 11745353871)) (node (lf 466967) (lf 1144031966519083094) (lf 466967) (lf 466967)) (node (lf 51133398294557) (lf 8781650055176219508748) (lf 51133398294557) (lf 51133398294557)) (lf 17249067201)) (node (node (lf 1261038683667218440) (lf 1035945571368353878) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11658617006051033448476) (lf 16577101844) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7584129065) (lf 9445624759837960749076) (lf 7584129065) (lf 7584129065)) (lf 3359035)) (node (node (lf 17044242358287) (lf 7084360458003596869660) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486430125394151096454) (lf 135803645329476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211053) (lf 130857722298476) (lf 7584211053) (lf 7584211053)) (lf 3539321))) (node (node (node (lf 1006706695) (lf 1026913083346157608) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965354530) (lf 9150666019036560490540) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1098999269653364884) (lf 666609715228344332) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846135485)) (node (node (lf 10134659219) (lf 1116994971498381370) (lf 10134659219) (lf 10134659219)) (node (lf 2023591) (lf 1080980466318442580) (lf 2023591) (lf 2023591)) (node (lf 52232909938719) (lf 122055320911886) (lf 52232909938719) (lf 52232909938719)) (lf 3449251)) (node (node (lf 32437673631771) (lf 139647305891936) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592287) (lf 12013748250) (lf 4362592287) (lf 4362592287)) (node (lf 16040943843) (lf 129752707727386) (lf 16040943843) (lf 16040943843)) (lf 3211591)) (node (node (lf 8191210140077751713934) (lf 8855464061865049227292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1794255) (lf 5460866824533992112136) (lf 1794255) (lf 1794255)) (node (lf 140753663525072) (lf 1062963868517138500) (lf 140753663525072) (lf 140753663525072)) (lf 756688309610414104))) (node (node (node (lf 1188963496369373188) (lf 109964250415148) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026049777679) (lf 1035937877538422836) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711868629) (lf 103363488743436) (lf 16711868629) (lf 16711868629)) (lf 1153055660864929980)) (node (node (lf 99516071190675) (lf 1116999922857476160) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 9127223304) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 8191345238716696985614) (lf 70925010313297) (lf 70925010313297)) (lf 3244303)) (node (node (lf 1286173) (lf 1144046256076603504) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751483038) (lf 13289021510) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676909) (lf 108864268189756) (lf 15906676909) (lf 15906676909)) (lf 3391829)) (node (node (lf 15369314467) (lf 1080950779504492574) (lf 15369314467) (lf 15369314467)) (node (lf 5302181903) (lf 666607516205088776) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 8781641079862801956934) (lf 2007157) (lf 2007157)) (lf 756690508633669660)))) (node (node (node (node (lf 1138821) (lf 1116999920441557020) (lf 1138821) (lf 1138821)) (node (lf 3154436131) (lf 6862999537914772619308) (lf 3154436131) (lf 3154436131)) (node (lf 184725470445649) (lf 140746616209416) (lf 184725470445649) (lf 184725470445649)) (lf 974951)) (node (node (lf 147337511141389) (lf 1116988374428614702) (lf 147337511141389) (lf 147337511141389)) (node (lf 64325524299797) (lf 954868680561950784) (lf 64325524299797) (lf 64325524299797)) (node (lf 14967087323) (lf 8117459182130410602508) (lf 14967087323) (lf 14967087323)) (lf 70927023808577)) (node (node (lf 10671546515) (lf 116557561462868) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 936847138179645452) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407143297191) (lf 8117414150532183326740) (lf 131407143297191) (lf 131407143297191)) (lf 3162411)) (node (node (lf 10537312397) (lf 8855193845887406506012) (lf 10537312397) (lf 10537312397)) (node (lf 1459212463387459588) (lf 17181335680) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 140203907735727) (lf 120960238452816) (lf 140203907735727) (lf 140203907735727)) (lf 3244397))) (node (node (node (lf 872488965) (lf 774711504212951080) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 1080973873275338796) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045637) (lf 8191345235418162102280) (lf 64327672045637) (lf 64327672045637)) (lf 2056411)) (node (node (lf 1171593) (lf 1144013270727770164) (lf 1171593) (lf 1171593)) (node (lf 1515699) (lf 136352864600160) (lf 1515699) (lf 1515699)) (node (lf 1567305453124927516) (lf 7305577264003856629774) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 17249018097)) (node (node (lf 10268893333) (lf 1117010364661170262) (lf 10268893333) (lf 10268893333)) (node (lf 12685107357) (lf 891794094777851924) (lf 12685107357) (lf 12685107357)) (node (lf 1621357445350457384) (lf 9445669795834234535956) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3375425)) (node (node (lf 10671579287) (lf 900822190524940316) (lf 10671579287) (lf 10671579287)) (node (lf 114912455614601) (lf 130853897093188) (lf 114912455614601) (lf 114912455614601)) (node (lf 70926084202577) (lf 990895278289092668) (lf 70926084202577) (lf 70926084202577)) (lf 3359103))) (node (node (node (lf 4764852231) (lf 1080956278874701864) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 837765194645454894) (lf 7315365933) (lf 7315365933)) (node (lf 12618104422856248573974) (lf 8191020978444014092300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17248919773)) (node (node (lf 14161207443) (lf 109964250579008) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1144050653250650208) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424395685918) (lf 846754799835119630) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178761)) (node (node (lf 10404368998033204142098) (lf 1080989264223535204) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228243487) (lf 936833390257528858) (lf 4228243487) (lf 4228243487)) (node (lf 62129722662957) (lf 8117414153830718210074) (lf 62129722662957) (lf 62129722662957)) (lf 3162443)) (node (node (lf 12953313433) (lf 9150666010240467468316) (lf 12953313433) (lf 12953313433)) (node (lf 1925315) (lf 630578719186059272) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 1062970465587003460) (lf 2056437) (lf 2056437)) (lf 109964250251288))) (node (node (node (lf 11342520455) (lf 1026927928967725100) (lf 11342520455) (lf 11342520455)) (node (lf 104465350049934) (lf 1080962874132398132) (lf 104465350049934) (lf 104465350049934)) (node (lf 16711868569) (lf 120955675049996) (lf 16711868569) (lf 16711868569)) (lf 115457138711704186634616894)) (node (node (lf 99516339658901) (lf 116561655914580) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416524441) (lf 135798813392904) (lf 12416524441) (lf 12416524441)) (node (lf 6913040483) (lf 6936669407425293664276) (lf 6913040483) (lf 6913040483)) (lf 3391763)) (node (node (lf 33537051025421) (lf 900805697581842456) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601592) (lf 13960110160) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 69826572574827) (lf 129754989428796) (lf 69826572574827) (lf 69826572574827)) (lf 3490135)) (node (node (lf 11611218053) (lf 900818892795314216) (lf 11611218053) (lf 11611218053)) (node (lf 14027448519) (lf 8191020976244990836744) (lf 14027448519) (lf 14027448519)) (node (lf 7852564565) (lf 8191345275000580702288) (lf 7852564565) (lf 7852564565)) (lf 783712106397941788))))) (node (node (node (node (node (lf 155653) (lf 878307490923020316) (lf 155653) (lf 155653)) (node (lf 15369412781) (lf 1035937876733116456) (lf 15369412781) (lf 15369412781)) (node (lf 16040714439) (lf 7305604282303086018568) (lf 16040714439) (lf 16040714439)) (node (lf 16712114405) (lf 8781650099156684619868) (lf 16712114405) (lf 16712114405))) (node (node (lf 11342651529) (lf 1116987274916986924) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664227982) (lf 1080973874214862906) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136353804878024) (lf 846753700323491852) (lf 136353804878024) (lf 136353804878024)) (lf 140204578824415)) (node (node (lf 6641530511650192507012) (lf 125357748478052) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124059) (lf 806222408020246540) (lf 4094124059) (lf 4094124059)) (node (lf 1876069) (lf 9445426601454356086804) (lf 1876069) (lf 1876069)) (lf 3424537)) (node (node (lf 51131384569877) (lf 1026930676404617240) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559295) (lf 14764925020) (lf 17248559295) (lf 17248559295)) (node (lf 61030076833839) (lf 14764703812) (lf 61030076833839) (lf 61030076833839)) (lf 3293533))) (node (node (node (lf 1204359) (lf 837756401438113822) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 7084387488397454164012) (lf 11745419427) (lf 11745419427)) (node (lf 5839167571) (lf 936823494653018120) (lf 5839167571) (lf 5839167571)) (lf 2023639)) (node (node (lf 25840603750407) (lf 878307492533633076) (lf 25840603750407) (lf 25840603750407)) (node (lf 12685090997) (lf 9372026958916594040896) (lf 12685090997) (lf 12685090997)) (node (lf 16846151899) (lf 8191291194421656813580) (lf 16846151899) (lf 16846151899)) (lf 70926621089857)) (node (node (lf 7895918115861830975622) (lf 1117009265149542484) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 12013649934) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584145509) (lf 1062930883168206868) (lf 7584145509) (lf 7584145509)) (lf 3391797)) (node (node (lf 14832607389) (lf 774704904257503260) (lf 14832607389) (lf 14832607389)) (node (lf 12027664488512300269574) (lf 891816085010481203) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9372026984762366017742) (lf 122060555403356) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195253))) (node (node (node (lf 4630683653) (lf 878307491728326696) (lf 4630683653) (lf 4630683653)) (node (lf 3959808035) (lf 9371909854331165917228) (lf 3959808035) (lf 3959808035)) (node (lf 14832804051) (lf 8190993956846249820172) (lf 14832804051) (lf 14832804051)) (lf 16846250171)) (node (node (lf 1712269) (lf 109964250529850) (lf 1712269) (lf 1712269)) (node (lf 1564851) (lf 1144039663100477540) (lf 1564851) (lf 1564851)) (node (lf 121510666338460) (lf 7305604285601620901902) (lf 121510666338460) (lf 121510666338460)) (lf 3195139)) (node (node (lf 1253525) (lf 126453166162016) (lf 1253525) (lf 1253525)) (node (lf 103915996946589) (lf 990890334245060628) (lf 103915996946589) (lf 103915996946589)) (node (lf 7449960547) (lf 9445732846229017837588) (lf 7449960547) (lf 7449960547)) (lf 3178821)) (node (node (lf 14966579351) (lf 1117002669220626460) (lf 14966579351) (lf 14966579351)) (node (lf 745551) (lf 1112510067527876678) (lf 745551) (lf 745551)) (node (lf 141303419363565) (lf 990900775847247940) (lf 141303419363565) (lf 141303419363565)) (lf 3309953))) (node (node (node (lf 10134610055) (lf 1144021519011135528) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 1144024268192858158) (lf 15906218125) (lf 15906218125)) (node (lf 14967038103) (lf 693631312992616460) (lf 14967038103) (lf 14967038103)) (lf 16443482301)) (node (node (lf 46730922074131) (lf 1026926277485690944) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362543129) (lf 9372063014101892137072) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915530088606) (lf 1152999578522910734) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3195149)) (node (node (lf 120407060603027) (lf 1144039662764933220) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114341567) (lf 12617441340) (lf 17114341567) (lf 17114341567)) (node (lf 1639371844329701420) (lf 1153006175592677402) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3342667)) (node (node (lf 1581209) (lf 774706003769131038) (lf 1581209) (lf 1581209)) (node (lf 1695823) (lf 8781280757807751200776) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 1153043558988234820) (lf 2023635) (lf 2023635)) (lf 1035911486507892760)))) (node (node (node (node (lf 286727) (lf 963856091493089308) (lf 286727) (lf 286727)) (node (lf 1026915284316078212) (lf 8486529186987256873000) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 16040714383) (lf 9127362568) (lf 16040714383) (lf 16040714383)) (lf 2007253)) (node (node (lf 1155211) (lf 864786795295408174) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 1144016568389992506) (lf 417827) (lf 417827)) (node (lf 136353804779672) (lf 936825693676273676) (lf 136353804779672) (lf 136353804779672)) (lf 9445881521099734106302)) (node (node (lf 7822230220957683957892) (lf 131954818244720) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105016045559963) (lf 9395658764) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443613413) (lf 114359142055956) (lf 16443613413) (lf 16443613413)) (lf 3195163)) (node (node (lf 12684861595) (lf 1080947480969609240) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620231151800) (lf 16577708126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332567638062) (lf 17180917828) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3318163))) (node (node (node (lf 1335435) (lf 963877533244899358) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 900825490133614636) (lf 15503515783) (lf 15503515783)) (node (lf 14295916691) (lf 1152996279988027400) (lf 14295916691) (lf 14295916691)) (lf 16712114361)) (node (node (lf 1216014783430647814) (lf 98965375418420) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16443154581) (lf 1080980472224153684) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675162) (lf 8781641047976964751372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14167680482237615964224)) (node (node (lf 1261021641035644936) (lf 117657073090646) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738221977629) (lf 9932529684) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584145449) (lf 8117459186528457113620) (lf 7584145449) (lf 7584145449)) (lf 3408183)) (node (node (lf 121508719730829) (lf 783712103512260636) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023060679) (lf 999902477677985843) (lf 127008023060679) (lf 127008023060679)) (node (lf 9372026984762097385646) (lf 129757271130206) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3408249))) (node (node (node (lf 1155205) (lf 963862688562855976) (lf 1155205) (lf 1155205)) (node (lf 1342104577880981538) (lf 1116987273641721900) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14832803989) (lf 5682263784414951669772) (lf 14832803989) (lf 14832803989)) (lf 17249034429)) (node (node (lf 1812111379) (lf 1026922978950807610) (lf 1812111379) (lf 1812111379)) (node (lf 1564823) (lf 1117024662405972080) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 108861181181966) (lf 69825498701911) (lf 69825498701911)) (lf 3318163)) (node (node (lf 1253513) (lf 131954482479200) (lf 1253513) (lf 1253513)) (node (lf 7084401006900703232156) (lf 1062930883168067604) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16040960235) (lf 114359544709146) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 122606218076303) (lf 1080949679992864796) (lf 122606218076303) (lf 122606218076303)) (node (lf 876635) (lf 1062963873282097232) (lf 876635) (lf 876635)) (node (lf 140753663541484) (lf 1153030364848504900) (lf 140753663541484) (lf 140753663541484)) (lf 102263910064186))) (node (node (node (lf 13356032135) (lf 878304193461829676) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 8855301945472603127860) (lf 3154436111) (lf 3154436111)) (node (lf 118211661586583) (lf 8191048000041778364428) (lf 118211661586583) (lf 118211661586583)) (lf 1153058959936684220)) (node (node (lf 46732801155093) (lf 1080969473014235200) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 806225706286743560) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 9445624756539425865742) (lf 53332690051153) (lf 53332690051153)) (lf 3326221)) (node (node (lf 8043618172539944263818) (lf 1144040762276560998) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 974916) (lf 12819226783) (lf 12819226783)) (node (lf 16175177957) (lf 9445669799132769419290) (lf 16175177957) (lf 16175177957)) (lf 3260753)) (node (node (lf 1859747) (lf 864777996316704798) (lf 1859747) (lf 1859747)) (node (lf 5436465167) (lf 639585918440816648) (lf 5436465167) (lf 5436465167)) (node (lf 1859795) (lf 8781587036667273412678) (lf 1859795) (lf 1859795)) (lf 1143997877564981272)))) (node (node (node (node (lf 548899) (lf 1035935127148740636) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 9150620980841263448104) (lf 1368103) (lf 1368103)) (node (lf 184724396580942) (lf 122054918258696) (lf 184724396580942) (lf 184724396580942)) (lf 16443416757)) (node (node (lf 1206988891270258692) (lf 1026916381881040942) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466531) (lf 1080973874617516096) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 1071933684510654476) (lf 6241869907) (lf 6241869907)) (lf 2105473)) (node (node (lf 5838725143) (lf 139651399639166) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065261234) (lf 1112492471449255948) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7449927751) (lf 130851816718356) (lf 7449927751) (lf 7449927751)) (lf 3326235)) (node (node (lf 121506572230805) (lf 900812294920142876) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 15973376110) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 129755660517446) (lf 132507192058063) (lf 132507192058063)) (lf 3309929))) (node (node (node (lf 1597603) (lf 1116979578335592478) (lf 1597603) (lf 1597603)) (node (lf 3825541129) (lf 109962706288684) (lf 3825541129) (lf 3825541129)) (node (lf 8043744303020015894674) (lf 8117504215927661133832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523833403)) (node (node (lf 7600842271574514024582) (lf 1080962875944468532) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417815) (lf 125357748158560) (lf 417815) (lf 417815)) (node (lf 53332555767837) (lf 9445732841830971326476) (lf 53332555767837) (lf 53332555767837)) (lf 141304358969585)) (node (node (lf 1261038683667202056) (lf 1035945575126450262) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953559227) (lf 846758097833058324) (lf 12953559227) (lf 12953559227)) (node (lf 8120999977) (lf 8117504222524730900500) (lf 8120999977) (lf 8120999977)) (lf 3391803)) (node (node (lf 34636696870927) (lf 900818891990007836) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466154191170060422) (lf 120958292295748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946257) (lf 140753327095916) (lf 62129856946257) (lf 62129856946257)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 1026927928699289640) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965370914) (lf 9372026947921477763116) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1761367) (lf 7305577262904345001996) (lf 1761367) (lf 1761367)) (lf 17248985325)) (node (node (lf 10403094675) (lf 1144016569262653498) (lf 10403094675) (lf 10403094675)) (node (lf 2023575) (lf 1080981565830070358) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 129751902421006) (lf 69825364418591) (lf 69825364418591)) (lf 3514795)) (node (node (lf 50029859676187) (lf 139651063988320) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523358271) (lf 16577151002) (lf 8523358271) (lf 8523358271)) (node (lf 16846282987) (lf 130852219371546) (lf 16846282987) (lf 16846282987)) (lf 3227975)) (node (node (lf 1302685) (lf 9150611967044938924060) (lf 1302685) (lf 1302685)) (node (lf 1925327) (lf 5682227753418909384712) (lf 1925327) (lf 1925327)) (node (lf 958547) (lf 1071971067906097220) (lf 958547) (lf 958547)) (lf 837753102903230488))) (node (node (node (lf 1188972292462395396) (lf 954857688331354156) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61027123585039) (lf 1080973873812209716) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430150809) (lf 9395798028) (lf 14430150809) (lf 14430150809)) (lf 2089087)) (node (node (lf 99516339626131) (lf 1144019867797536832) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 12013600776) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457348688) (lf 8707854072781503954958) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260687)) (node (node (lf 15944730714125) (lf 1144046259834699888) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 13288529990) (lf 1581121) (lf 1581121)) (node (lf 1080994218402152620) (lf 114361826410556) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359063)) (node (node (lf 12148121763) (lf 900814494748737576) (lf 12148121763) (lf 12148121763)) (node (lf 7449862223) (lf 7305577260705321746440) (lf 7449862223) (lf 7449862223)) (node (lf 8121131109) (lf 9445723866517553774662) (lf 8121131109) (lf 8121131109)) (lf 878294296783290396)))) (node (node (node (node (lf 1204357) (lf 1144021518205829148) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 7084360466799689891884) (lf 6912598055) (lf 6912598055)) (node (lf 14027448521) (lf 846751501300236296) (lf 14027448521) (lf 14027448521)) (lf 974935)) (node (node (lf 1206988891270258692) (lf 1144009972192886830) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11363464596172608782356) (lf 1080969471202164800) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14832853203) (lf 8191246158425383026700) (lf 14832853203) (lf 14832853203)) (lf 70927023743073)) (node (node (lf 14429642899) (lf 1026937272601968724) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1112510063635562508) (lf 1548349) (lf 1548349)) (node (lf 1108016365720846534) (lf 891794094777991188) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195179)) (node (node (lf 12684861589) (lf 9150341751067296202780) (lf 12684861589) (lf 12684861589)) (node (lf 1459221259480481796) (lf 17180917879) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 140203773485287) (lf 122059750096976) (lf 140203773485287) (lf 140203773485287)) (lf 3309933))) (node (node (node (lf 1409359877) (lf 783718703467708456) (lf 1409359877) (lf 1409359877)) (node (lf 3154485283) (lf 1117002670294368300) (lf 3154485283) (lf 3154485283)) (node (lf 51132995510293) (lf 8781641045777941495816) (lf 51132995510293) (lf 51132995510293)) (lf 2056379)) (node (node (lf 14026924169) (lf 1144021519816441908) (lf 14026924169) (lf 14026924169)) (node (lf 1564857) (lf 139651399532640) (lf 1564857) (lf 1564857)) (node (lf 1567303803656110108) (lf 7674512145478718750734) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 17249018049)) (node (node (lf 10268893321) (lf 1144031962425442390) (lf 10268893321) (lf 10268893321)) (node (lf 106115557138605) (lf 1112497969544347668) (lf 106115557138605) (lf 106115557138605)) (node (lf 1621361844068073512) (lf 8191345242015231868948) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3408193)) (node (node (lf 10671579279) (lf 837755299040804892) (lf 10671579279) (lf 10671579279)) (node (lf 13490512009) (lf 135805658841156) (lf 13490512009) (lf 13490512009)) (node (lf 8657969261) (lf 1071960072789721148) (lf 8657969261) (lf 8657969261)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1080971124227833896) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 8855301942174068244526) (lf 7315234829) (lf 7315234829)) (node (lf 14967038163) (lf 8781316788803793485836) (lf 14967038163) (lf 14967038163)) (lf 17248919741)) (node (node (lf 14161240211) (lf 954868683447631936) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 8855473108646722584676) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 891790796243107854) (lf 140202699612375) (lf 140202699612375)) (lf 3211529)) (node (node (lf 10404369013426501156891) (lf 1080989267981631588) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341871) (lf 936847139119169562) (lf 8523341871) (lf 8523341871)) (node (lf 1639371844329750628) (lf 8191201130125690634266) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3195211)) (node (node (lf 1581215) (lf 9372026939125384740892) (lf 1581215) (lf 1581215)) (node (lf 1925339) (lf 7305541231908302716936) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 1071977664975962180) (lf 2007267) (lf 2007267)) (lf 963853892469833752))) (node (node (node (lf 13490004103) (lf 1035922481624170540) (lf 13490004103) (lf 13490004103)) (node (lf 130854635823270) (lf 1144013269855109172) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711852233) (lf 122055186694156) (lf 16711852233) (lf 16711852233)) (lf 141304358985967)) (node (node (lf 117108525703317) (lf 117661167083606) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622825) (lf 891787497708085256) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 693635711039127572) (lf 15504023779) (lf 15504023779)) (lf 3227925)) (node (node (lf 51129237069837) (lf 900812294651707416) (lf 51129237069837) (lf 51129237069837)) (node (lf 1441222253865320508) (lf 13959618640) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 62129856929839) (lf 130854501072956) (lf 62129856929839) (lf 62129856929839)) (lf 3539287)) (node (node (lf 15369347241) (lf 900825489865179176) (lf 15369347241) (lf 15369347241)) (node (lf 14966989007) (lf 8707529810309797806088) (lf 14966989007) (lf 14966989007)) (node (lf 7852564533) (lf 8781641085360360095824) (lf 7852564533) (lf 7852564533)) (lf 878300893853155356))))) (node (node (node (node (node (lf 286725) (lf 109961632899100) (lf 286725) (lf 286725)) (node (lf 15369412741) (lf 1080973873006903336) (lf 15369412741) (lf 15369412741)) (node (lf 13893165199) (lf 7674539163777948139528) (lf 13893165199) (lf 13893165199)) (node (lf 16712114389) (lf 9445804943405474496604) (lf 16712114389) (lf 16712114389))) (node (node (lf 13490135177) (lf 1116999921515298860) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 1144024268998164538) (lf 1466419) (lf 1466419)) (node (lf 117661972889752) (lf 7305757406889440149516) (lf 117661972889752) (lf 117661972889752)) (lf 140204578824383)) (node (node (lf 7822122132367603810436) (lf 125357748936804) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228341787) (lf 1112470481216372748) (lf 4228341787) (lf 4228341787)) (node (lf 6778806341) (lf 103364025614356) (lf 6778806341) (lf 6778806341)) (lf 3490073)) (node (node (lf 51131384569869) (lf 1035937875659374616) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559225) (lf 16577691740) (lf 12953559225) (lf 12953559225)) (node (lf 69826438291503) (lf 14898937924) (lf 69826438291503) (lf 69826438291503)) (lf 3342685))) (node (node (node (lf 1335431) (lf 109961767116830) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 900822191598682156) (lf 15503515811) (lf 15503515811)) (node (lf 6107619411) (lf 990866690986770440) (lf 6107619411) (lf 6107619411)) (lf 2039929)) (node (node (lf 43433863667727) (lf 109963243511860) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 9372062987713613070400) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070875) (lf 8781587004781436207116) (lf 14967070875) (lf 14967070875)) (lf 70926620958785)) (node (node (lf 1253401) (lf 1117009268907638868) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 9530433550) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121016421) (lf 1071938082557165588) (lf 8121016421) (lf 8121016421)) (lf 3424565)) (node (node (lf 103914386137229) (lf 8855211860285916020764) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 936852081955274803) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9372026984762366017710) (lf 129757136912476) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3309941))) (node (node (node (lf 10000343173) (lf 109962438205480) (lf 10000343173) (lf 10000343173)) (node (lf 7181033507) (lf 1026915279752134700) (lf 7181033507) (lf 7181033507)) (node (lf 14295916693) (lf 8707502790911056789516) (lf 14295916693) (lf 14295916693)) (lf 16846119099)) (node (node (lf 1712265) (lf 954865384912748602) (lf 1712265) (lf 1712265)) (node (lf 1466535) (lf 1080990367828803686) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 7674539167076483022862) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 101715094446217) (lf 126456924258400) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 1112510064172433428) (lf 12685058221) (lf 12685058221)) (node (lf 8255299691) (lf 103364428267546) (lf 8255299691) (lf 8255299691)) (lf 3195205)) (node (node (lf 12819095695) (lf 1144024266984898588) (lf 12819095695) (lf 12819095695)) (node (lf 876623) (lf 999907975236206643) (lf 876623) (lf 876623)) (node (lf 132507192107217) (lf 999907975236206660) (lf 132507192107217) (lf 132507192107217)) (lf 83572212391960))) (node (node (node (lf 11208351879) (lf 810742500255236140) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 7084387492795500675124) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430036119) (lf 7305604284502109274124) (lf 14430036119) (lf 14430036119)) (lf 15906611389)) (node (node (lf 46731190509587) (lf 1026927930309902400) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120705081) (lf 135798813253640) (lf 8120705081) (lf 8120705081)) (node (lf 1144036915530023070) (lf 7674737325460087685134) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244301)) (node (node (lf 120409073885339) (lf 1080990367493259366) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 16577429564) (lf 12819325103) (lf 12819325103)) (node (lf 16175177963) (lf 7674737332057157451802) (lf 16175177963) (lf 16175177963)) (lf 3178833)) (node (node (lf 105563720745112) (lf 9371720695450234617886) (lf 105563720745112) (lf 105563720745112)) (node (lf 5436465223) (lf 9445363544462503018504) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1071986461069115460) (lf 2023603) (lf 2023603)) (lf 1080947482781679640)))) (node (node (node (node (lf 548871) (lf 85771235885084) (lf 548871) (lf 548871)) (node (lf 1026919682362589316) (lf 8855464068462118993960) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 8781650092566125265038) (lf 108860778528776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007221)) (node (node (lf 1171595) (lf 954858787842981934) (lf 1171595) (lf 1171595)) (node (lf 417811) (lf 954873085050912832) (lf 417811) (lf 417811)) (node (lf 136353670561944) (lf 990868890010025996) (lf 136353670561944) (lf 136353670561944)) (lf 9445881521099733975230)) (node (node (lf 7822230220957885309060) (lf 131954818703472) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138001394393243) (lf 12013633548) (lf 138001394393243) (lf 138001394393243)) (node (lf 134156258156770) (lf 120956211920916) (lf 134156258156770) (lf 134156258156770)) (lf 3244315)) (node (node (lf 14832345243) (lf 7895918118056491204636) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 15839158380) (lf 565315) (lf 565315)) (node (lf 110621361578709332299202606) (lf 114362497499206) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3375457))) (node (node (node (lf 1597579) (lf 86870747512862) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 864785692898099244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698602707) (lf 8117459179931387346952) (lf 14698602707) (lf 14698602707)) (lf 17249018041)) (node (node (lf 1216014783430770703) (lf 107214464090164) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424759956) (lf 1117009269243183188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 9445723834631716569100) (lf 1810525) (lf 1810525)) (lf 17249067257)) (node (node (lf 1261038683667218452) (lf 117660831187030) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738221912093) (lf 12013699092) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121016361) (lf 8191246162823429537812) (lf 8121016361) (lf 8121016361)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 9371729701549977747484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489772093634) (lf 135802974158916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9372022478413690945710) (lf 130856782774366) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3424633))) (node (node (node (lf 1220741) (lf 92368305651752) (lf 1220741) (lf 1220741)) (node (lf 1342130966160048162) (lf 1144008871808598060) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16443416725) (lf 81373255860236) (lf 16443416725) (lf 16443416725)) (lf 16846266589)) (node (node (lf 1812127763) (lf 1035935129162006586) (lf 1812127763) (lf 1812127763)) (node (lf 2023615) (lf 1144046260170244208) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 114358739402766) (lf 53332690001951) (lf 53332690001951)) (lf 3326211)) (node (node (lf 1515673) (lf 136348770959456) (lf 1515673) (lf 1515673)) (node (lf 4362592315) (lf 1112519959777230868) (lf 4362592315) (lf 4362592315)) (node (lf 15906726115) (lf 120956614574106) (lf 15906726115) (lf 15906726115)) (lf 3342661)) (node (node (lf 122606218043535) (lf 1116978477548699676) (lf 122606218043535) (lf 122606218043535)) (node (lf 1486246157188972610) (lf 1112519964743286878) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507124990160) (lf 990906273405468740) (lf 132507124990160) (lf 132507124990160)) (lf 105562444947520))) (node (node (node (lf 7305658333200028598407) (lf 864785695783780396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228243471) (lf 954873084245606452) (lf 4228243471) (lf 4228243471)) (node (lf 9076798001593970114710) (lf 8781343810401557757964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058959399813308)) (node (node (lf 46732801187861) (lf 1080971125838446656) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 1112470480947937288) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 8117504219226196017166) (lf 70925010329693) (lf 70925010329693)) (lf 3162383)) (node (node (lf 8043618171440365453450) (lf 1117024658312331376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 2023492) (lf 17114325167) (lf 17114325167)) (node (lf 132507057823917) (lf 8191345245313766752282) (lf 132507057823917) (lf 132507057823917)) (lf 3293521)) (node (node (lf 11611218083) (lf 1080973872335814686) (lf 11611218083) (lf 11611218083)) (node (lf 6375989319) (lf 8117206978352254140424) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 9445669823322025230406) (lf 1859763) (lf 1859763)) (lf 1144021517937393688)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080971123422527516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 9150666016837537234984) (lf 3154452519) (lf 3154452519)) (node (lf 184725470322766) (lf 129751499767816) (lf 184725470322766) (lf 184725470322766)) (lf 991351)) (node (node (lf 147336437276676) (lf 1035935128356700206) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466515) (lf 1117002671636545600) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 1152998479011282956) (lf 6241869851) (lf 6241869851)) (lf 70927023808625)) (node (node (lf 10671562903) (lf 139651400097918) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 135799081828364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143526599) (lf 140747421515796) (lf 131407143526599) (lf 131407143526599)) (lf 3440927)) (node (node (lf 103914386186381) (lf 8412471988117571960860) (lf 103914386186381) (lf 103914386186381)) (node (lf 1859779) (lf 15972884590) (lf 1859779) (lf 1859779)) (node (lf 132507192058031) (lf 130855172161606) (lf 132507192058031) (lf 132507192058031)) (lf 3178861))) (node (node (node (lf 7158066364012550996100) (lf 1144001176099864606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 1026930677746794540) (lf 11342766217) (lf 11342766217)) (node (lf 1744981) (lf 8191291192222633558024) (lf 1744981) (lf 1744981)) (lf 2089211)) (node (node (lf 9597722761) (lf 1116991672963498036) (lf 9597722761) (lf 9597722761)) (node (lf 516119) (lf 126457259802720) (lf 516119) (lf 516119)) (node (lf 1567305453124927572) (lf 9445804899425009385484) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 141304358969537)) (node (node (lf 10268893333) (lf 1080981567642140758) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 1112492471986126868) (lf 12685107381) (lf 12685107381)) (node (lf 8121098281) (lf 8191291198819703324692) (lf 8121098281) (lf 8121098281)) (lf 3277117)) (node (node (lf 52228882915343) (lf 810733701276532764) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466157489704943750) (lf 135804450734148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8657969263) (lf 140753461313646) (lf 8657969263) (lf 8657969263)) (lf 3219847))) (node (node (node (lf 1543626759) (lf 1035920282600914984) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 9372062976718496792620) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 7674512144379207122956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17248985309)) (node (node (lf 14161191059) (lf 1144021520219095098) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361316282518) (lf 1117024657037197408) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 130851414065166) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3547567)) (node (node (lf 50031738740763) (lf 1035953267949748324) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 846761396367941658) (lf 4228341791) (lf 4228341791)) (node (lf 1941613) (lf 140747824168986) (lf 1941613) (lf 1941613)) (lf 3293511)) (node (node (lf 12953313437) (lf 8855473069064303984668) (lf 12953313437) (lf 12953313437)) (node (lf 1695883) (lf 76974940848136) (lf 1695883) (lf 1695883)) (node (lf 958515) (lf 1153035862406725700) (lf 958515) (lf 958515)) (lf 864774700667502616))) (node (node (node (lf 1188972293469052934) (lf 94567328907308) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131403384938639) (lf 1144024268595511348) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868617) (lf 108861046964236) (lf 16711868617) (lf 16711868617)) (lf 70927023726687)) (node (node (lf 117108525670547) (lf 1144021520621748288) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526441) (lf 16577003528) (lf 12953526441) (lf 12953526441)) (node (lf 1585337444088922204) (lf 8781641049076476379150) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3293455)) (node (node (lf 33537051025429) (lf 1144050654123114616) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441187619047702584) (lf 16577511494) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1957999) (lf 120958896275516) (lf 1957999) (lf 1957999)) (lf 3408215)) (node (node (lf 15369412771) (lf 7895981175048344272936) (lf 15369412771) (lf 15369412771)) (node (lf 6375989263) (lf 7674512142180183867400) (lf 6375989263) (lf 6375989263)) (node (lf 8121131093) (lf 8781650087062056714310) (lf 8121131093) (lf 8121131093)) (lf 774704907143184412)))) (node (node (node (node (lf 1335429) (lf 756691608145297438) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 900818893063749676) (lf 11342766243) (lf 11342766243)) (node (lf 16174948559) (lf 7305757404690416893960) (lf 16174948559) (lf 16174948559)) (lf 2040055)) (node (node (lf 11611119757) (lf 1144021519413788718) (lf 11611119757) (lf 11611119757)) (node (lf 11363716799950966136882) (lf 1116998268757999680) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 8781541968785162420236) (lf 16846135515) (lf 16846135515)) (lf 70927023743041)) (node (node (lf 10671546503) (lf 1035944471856726100) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 999897532962947084) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108016365720846502) (lf 936830091722784788) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309867)) (node (node (lf 14832345237) (lf 6641602571436743295004) (lf 14832345237) (lf 14832345237)) (node (lf 11953940565910645915652) (lf 17181892736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203773452495) (lf 129756331606096) (lf 140203773452495) (lf 140203773452495)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 810740301231980584) (lf 4630585349) (lf 4630585349)) (node (lf 3959808045) (lf 1144024268058640428) (lf 3959808045) (lf 3959808045)) (node (lf 64327672045589) (lf 78074720927756) (lf 64327672045589) (lf 64327672045589)) (lf 17114816747)) (node (node (lf 1712271) (lf 864793392365174842) (lf 1712271) (lf 1712271)) (node (lf 1515687) (lf 1035953272043389028) (lf 1515687) (lf 1515687)) (node (lf 14832853205) (lf 8117234003248553295886) (lf 14832853205) (lf 14832853205)) (lf 17248952513)) (node (node (lf 1253527) (lf 1144031966183538774) (lf 1253527) (lf 1253527)) (node (lf 12953559221) (lf 936830091722645524) (lf 12953559221) (lf 12953559221)) (node (lf 1925227) (lf 8781641052375011262484) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 12819095707) (lf 900825489059872796) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 936857579513495603) (lf 14027399305) (lf 14027399305)) (node (lf 7584194641) (lf 8117459208518689669180) (lf 7584194641) (lf 7584194641)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 1116985075893731368) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 1026930677881012270) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134471) (lf 9445399575458545303564) (lf 14430134471) (lf 14430134471)) (lf 17248788669)) (node (node (lf 7748434236364146507923) (lf 963875882702389312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 9150621013826612281444) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579551) (lf 936826793187901454) (lf 140202699579551) (lf 140202699579551)) (lf 3227913)) (node (node (lf 10404369013426366930962) (lf 1117018061242564708) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575611) (lf 999883785980239898) (lf 12953575611) (lf 12953575611)) (node (lf 13429734148749317144620) (lf 936833390257668122) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244363)) (node (node (lf 1286297) (lf 9372062967922403770396) (lf 1286297) (lf 1286297)) (node (lf 1794187) (lf 7674476113383164837896) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 1153042459476590660) (lf 2007251) (lf 2007251)) (lf 83572212629528))) (node (node (node (lf 92919001325703) (lf 1035935128222482476) (lf 92919001325703) (lf 92919001325703)) (node (lf 130853629116558) (lf 8855301948771138011194) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295834777) (lf 129751768203276) (lf 14295834777) (lf 14295834777)) (lf 141304358887647)) (node (node (lf 99516071190661) (lf 117661167542358) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622809) (lf 936823494652878856) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 7674539170375017906196) (lf 15772475619) (lf 15772475619)) (lf 3277077)) (node (node (lf 51131384569883) (lf 900818891721572376) (lf 51131384569883) (lf 51131384569883)) (node (lf 1441222253865320504) (lf 16577593424) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 69826572574823) (lf 140750105870396) (lf 69826572574823) (lf 69826572574823)) (lf 3178845)) (node (node (lf 15369412777) (lf 954873083440300072) (lf 15369412777) (lf 15369412777)) (node (lf 16040730831) (lf 8781316786604770230280) (lf 16040730831) (lf 16040730831)) (node (lf 7852433461) (lf 9445723872015111913552) (lf 7852433461) (lf 7852433461)) (lf 837755301926486044))))) (node (node (node (node (node (lf 548869) (lf 109964250284060) (lf 548869) (lf 548869)) (node (lf 810742502202294404) (lf 1117002670025932840) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 16040845519) (lf 8117261021547782684680) (lf 16040845519) (lf 16040845519)) (lf 16712114357)) (node (node (lf 13490266249) (lf 1144008872681259052) (lf 13490266249) (lf 13490266249)) (node (lf 434227) (lf 963872581281824826) (lf 434227) (lf 434227)) (node (lf 136353804877976) (lf 8117414146134136815628) (lf 136353804877976) (lf 136353804877976)) (lf 140203773386943)) (node (node (lf 7822230220957885309074) (lf 126457260105830) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8254873627) (lf 806229005090111500) (lf 8254873627) (lf 8254873627)) (node (lf 7315693637) (lf 9932668948) (lf 7315693637) (lf 7315693637)) (lf 3522841)) (node (node (lf 10537361557) (lf 1080973871933161496) (lf 10537361557) (lf 10537361557)) (node (lf 17248559293) (lf 14898937907) (lf 17248559293) (lf 17248559293)) (node (lf 110621361578709332567834702) (lf 15838576708) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3162463))) (node (node (node (lf 1597575) (lf 109964250300446) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 837764095133827116) (lf 11745419399) (lf 11745419399)) (node (lf 14430150867) (lf 999873890375729160) (lf 14430150867) (lf 14430150867)) (lf 13872528070710259515448)) (node (node (lf 1215997190170861574) (lf 109964250480692) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416622741) (lf 116561655103572) (lf 12416622741) (lf 12416622741)) (node (lf 14698569883) (lf 9445669791436188024844) (lf 14698569883) (lf 14698569883)) (lf 70926084087873)) (node (node (lf 13745439023113) (lf 1144030862913814612) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064438813) (lf 16577052686) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040425) (lf 1153002877057794068) (lf 6913040425) (lf 6913040425)) (lf 3506485)) (node (node (lf 121506572181645) (lf 6862972507520915324956) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 990895278289027123) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 130856648556636) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619))) (node (node (node (lf 1122437) (lf 109964250382376) (lf 1122437) (lf 1122437)) (node (lf 7181131823) (lf 1035922479141093420) (lf 7181131823) (lf 7181131823)) (node (lf 121510330785941) (lf 8781289767206029213708) (lf 121510330785941) (lf 121510330785941)) (lf 17249034477)) (node (node (lf 114358739894408) (lf 963872584167505978) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466519) (lf 1117019164847833190) (lf 1466519) (lf 1466519)) (node (lf 53332690034775) (lf 103363622961166) (lf 53332690034775) (lf 53332690034775)) (lf 3252619)) (node (node (lf 10268876937) (lf 131950724382816) (lf 10268876937) (lf 10268876937)) (node (lf 12685058205) (lf 999880487445356564) (lf 12685058205) (lf 12685058205)) (node (lf 909419) (lf 10335322138) (lf 909419) (lf 909419)) (lf 3227973)) (node (node (lf 14966579343) (lf 963856088607408156) (lf 14966579343) (lf 14966579343)) (node (lf 745539) (lf 1112511167039520838) (lf 745539) (lf 745539)) (node (lf 141303419363537) (lf 1062958370958917700) (lf 141303419363537) (lf 141303419363537)) (lf 85771235647516))) (node (node (node (lf 13355835527) (lf 878300894926897196) (lf 13355835527) (lf 13355835527)) (node (lf 129754989961356) (lf 8855274923874838855732) (lf 129754989961356) (lf 129754989961356)) (node (lf 122609976631495) (lf 7674539165976971395084) (lf 122609976631495) (lf 122609976631495)) (lf 1153058959936815324)) (node (node (lf 29139004497941) (lf 1035933476740448320) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 2023475) (lf 3825541145) (lf 3825541145)) (node (lf 1144036915261587614) (lf 8117459183229922230286) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3260685)) (node (node (lf 6862900449933387776138) (lf 1117019160754192486) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 557107) (lf 12819325087) (lf 12819325087)) (node (lf 15906726117) (lf 9445624763136495632410) (lf 15906726117) (lf 15906726117)) (lf 3211601)) (node (node (lf 1335331) (lf 900822190659158046) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 5460875831733246869512) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 8117504250012521594950) (lf 2056419) (lf 2056419)) (lf 1080971123154092056)))) (node (node (node (node (lf 286739) (lf 107212853477404) (lf 286739) (lf 286739)) (node (lf 1026919682631024772) (lf 9150611973642008690728) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1712209) (lf 114358336749576) (lf 1712209) (lf 1712209)) (lf 16443547861)) (node (node (lf 1269899) (lf 963865987097739310) (lf 1269899) (lf 1269899)) (node (lf 1482931) (lf 109964048465984) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 999876089398984716) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766)) (node (node (lf 2080579607) (lf 136352864755832) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610971) (lf 9396215820) (lf 138001528610971) (lf 138001528610971)) (node (lf 1892455) (lf 122055723565076) (lf 1892455) (lf 1892455)) (lf 3277083)) (node (node (lf 86322065875085) (lf 711654509474201628) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 16577822828) (lf 581699) (lf 581699)) (node (lf 140203907735787) (lf 120959567364166) (lf 140203907735787) (lf 140203907735787)) (lf 3440993))) (node (node (node (lf 1335443) (lf 107212987695134) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 8855301941074556616748) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 8191246156226359771144) (lf 14430134419) (lf 14430134419)) (lf 1153058410315284664)) (node (node (lf 9961593105864873598982) (lf 1026919680415924276) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516153) (lf 1144030867007455316) (lf 516153) (lf 516153)) (node (lf 53332555817045) (lf 8707863078881247084556) (lf 53332555817045) (lf 53332555817045)) (lf 17249067249)) (node (node (lf 10330428896601853558792) (lf 1026938375871692886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661785629) (lf 9933086740) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098341) (lf 8781541973183208931348) (lf 8121098341) (lf 8121098341)) (lf 3506487)) (node (node (lf 1302559) (lf 6862999529118679597084) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 114361222430788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 140752387571806) (lf 1974385) (lf 1974385)) (lf 3449251))) (node (node (node (lf 1105927) (lf 107213658783784) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370924) (lf 9150620983040286703660) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 134705007206549) (lf 6936642381429482881036) (lf 134705007206549) (lf 134705007206549)) (lf 16846266557)) (node (node (lf 82814444134824463330082835) (lf 1080971125435793466) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1368215) (lf 1144050658216755320) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 120955809267726) (lf 69825498701855) (lf 69825498701855)) (lf 3416479)) (node (node (lf 1269787) (lf 136352529055840) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 10335182874) (lf 4362592303) (lf 4362592303)) (node (lf 16846266603) (lf 122056126218266) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 122608365592719) (lf 1144000075715575836) (lf 122608365592719) (lf 122608365592719)) (node (lf 1695939) (lf 1153051255569743923) (lf 1695939) (lf 1695939)) (node (lf 140753663541456) (lf 999913472794427460) (lf 140753663541456) (lf 140753663541456)) (lf 702645114081869848))) (node (node (node (lf 1122313) (lf 878307491996762156) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 109963243159604) (lf 7449468943) (lf 7449468943)) (node (lf 14430150857) (lf 9445426597056309575692) (lf 14430150857) (lf 14430150857)) (lf 1126034063100707004)) (node (node (lf 83418980840616371454885892) (lf 1116998270033264704) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622761) (lf 693629112828510216) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 8781587005880947834894) (lf 70925010329681) (lf 70925010329681)) (lf 3211535)) (node (node (lf 8043618172539877081226) (lf 1117024662070427760) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 13288128563) (lf 17114325151) (lf 17114325151)) (node (lf 16175177901) (lf 12617023548) (lf 16175177901) (lf 16175177901)) (lf 3342673)) (node (node (lf 12148088995) (lf 1144024267119116318) (lf 12148088995) (lf 12148088995)) (node (lf 7449731143) (lf 81372987424776) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 8191345269503022563398) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 711654512359882780)))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 900815594528817196) (lf 6912548903) (lf 6912548903)) (node (lf 1513271053890756686) (lf 130851011411976) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1040503)) (node (node (lf 147337511018500) (lf 1080971124630487086) (lf 147337511018500) (lf 147337511018500)) (node (lf 1482805) (lf 1144024269400817728) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 7674737324360576057356) (lf 6376087579) (lf 6376087579)) (lf 70927023808609)) (node (node (lf 14429659287) (lf 963886877818667092) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 1112497969007476748) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 131407143526567) (lf 846758098370002964) (lf 131407143526567) (lf 131407143526567)) (lf 3490079)) (node (node (lf 121506572230797) (lf 8486258964412544385052) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221260487139394) (lf 17180917811) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 140203907735759) (lf 140750776959046) (lf 140203907735759) (lf 140203907735759)) (lf 3195245))) (node (node (node (lf 1089541) (lf 1144021518340046878) (lf 1089541) (lf 1089541)) (node (lf 12416524425) (lf 1035937877001551916) (lf 12416524425) (lf 12416524425)) (node (lf 51132995625029) (lf 8707800026287440527368) (lf 51132995625029) (lf 51132995625029)) (lf 2056427)) (node (node (lf 1171597) (lf 1116999922052169780) (lf 1171597) (lf 1171597)) (node (lf 93696104730989123072213014) (lf 131954818023520) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 81373390077966) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358904001)) (node (node (lf 84122774184073) (lf 1080981571400237142) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107373) (lf 135799618699284) (lf 12685107373) (lf 12685107373)) (node (lf 1621361844068073572) (lf 8781587009179482718228) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 7084387479601361141788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14027399367) (lf 135804584968260) (lf 14027399367) (lf 14027399367)) (node (lf 7584211025) (lf 891816085010546748) (lf 7584211025) (lf 7584211025)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 1035935127954047016) (lf 2617368583) (lf 2617368583)) (node (lf 4094009357) (lf 8855247898978539700270) (lf 4094009357) (lf 4094009357)) (node (lf 12618104419007622332438) (lf 8117234002149041668108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17248985277)) (node (node (lf 10403111059) (lf 109964048818240) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1144046255204073568) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 140747018862606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3383707)) (node (node (lf 10404224882845128286226) (lf 1035953271707844708) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523341883) (lf 891797393312735258) (lf 8523341883) (lf 8523341883)) (node (lf 62129722712165) (lf 846761396904886298) (lf 62129722712165) (lf 62129722712165)) (lf 3342663)) (node (node (lf 1302681) (lf 9150620974244193681436) (lf 1302681) (lf 1302681)) (node (lf 1794243) (lf 6936606350433440595976) (lf 1794243) (lf 1794243)) (node (lf 111830139851395718072385586) (lf 999920069864292420) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 109961364463640))) (node (node (node (lf 1188972293469052932) (lf 1026915282369413164) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 131404458745999) (lf 963869282746941492) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430052505) (lf 114358605185036) (lf 14430052505) (lf 14430052505)) (lf 115457138711704186634747966)) (node (node (lf 117110136283283) (lf 116561655455828) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711688377) (lf 846751500763291656) (lf 16711688377) (lf 16711688377)) (node (lf 1585337444088922192) (lf 84672327663636) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3326223)) (node (node (lf 51129237069845) (lf 1144050657881211000) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705601592) (lf 13959299123) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129856929895) (lf 122058407919676) (lf 62129856929895) (lf 62129856929895)) (lf 3424599)) (node (node (lf 12148121769) (lf 774711501327269928) (lf 12148121769) (lf 12148121769)) (node (lf 7449731087) (lf 8117233999950018412552) (lf 7449731087) (lf 7449731087)) (node (lf 8121131061) (lf 9445732873716808532038) (lf 8121131061) (lf 8121131061)) (lf 878296495806578716)))) (node (node (node (node (lf 1597573) (lf 774706006654812190) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 810742497369554988) (lf 11745435815) (lf 11745435815)) (node (lf 16174948553) (lf 8117414143935113560072) (lf 16174948553) (lf 16174948553)) (lf 2089207)) (node (node (lf 774704907278172292) (lf 878304193998700596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 1144019866924875840) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853147) (lf 9445624755439914237964) (lf 14832853147) (lf 14832853147)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 1080980468130512980) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 1112511163147206668) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108012517094375590) (lf 990873288056537108) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326251)) (node (node (lf 12684861581) (lf 6862963500321660567580) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 103366106054716) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 130855843250256) (lf 140203773452463) (lf 140203773452463)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 837761898996252712) (lf 1409392645) (lf 1409392645)) (node (lf 7181033517) (lf 7896161321232462676012) (lf 7181033517) (lf 7181033517)) (node (lf 64327135043605) (lf 7305550241306580729868) (lf 64327135043605) (lf 64327135043605)) (lf 17114816731)) (node (node (lf 1155209) (lf 878307492936286266) (lf 1155209) (lf 1155209)) (node (lf 1515671) (lf 1080989268317175908) (lf 1515671) (lf 1515671)) (node (lf 14832853149) (lf 8781316789903305113614) (lf 14832853149) (lf 14832853149)) (lf 1157564758855909568)) (node (node (lf 10268876937) (lf 125353654517856) (lf 10268876937) (lf 10268876937)) (node (lf 12953559213) (lf 936847138716516372) (lf 12953559213) (lf 12953559213)) (node (lf 7449976939) (lf 9445723839029763080212) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 14966579355) (lf 1026930676673052700) (lf 14966579355) (lf 14966579355)) (node (lf 114362699792520) (lf 936857586157355078) (lf 114362699792520) (lf 114362699792520)) (node (lf 70926084186193) (lf 8781641074365243818044) (lf 70926084186193) (lf 70926084186193)) (lf 3441023))) (node (node (node (lf 11208302727) (lf 1116999921246863400) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 1035937877135769646) (lf 12684992653) (lf 12684992653)) (node (lf 14430134423) (lf 84671790792716) (lf 14430134423) (lf 14430134423)) (lf 16443613405)) (node (node (lf 1220629) (lf 105562445185088) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 9150666049822886068324) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088654) (lf 990869989521653774) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3326217)) (node (node (lf 10404369013426501148690) (lf 1117018065000661092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953575599) (lf 12616958003) (lf 12953575599) (lf 12953575599)) (node (lf 1639371844329750572) (lf 990876586591420442) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3260747)) (node (node (lf 12953297049) (lf 9371702681051725103134) (lf 12953297049) (lf 12953297049)) (node (lf 1925259) (lf 8117197971152999383048) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 1062971565098647620) (lf 2007219) (lf 2007219)) (lf 107212585041944))) (node (node (node (lf 110512261111943) (lf 1080958477897957420) (lf 110512261111943) (lf 110512261111943)) (node (lf 130854635823246) (lf 109963645812794) (lf 130854635823246) (lf 130854635823246)) (node (lf 16711852185) (lf 130851279847436) (lf 16711852185) (lf 16711852185)) (lf 141304358887615)) (node (node (lf 117110136316053) (lf 13422911584) (lf 117110136316053) (lf 117110136316053)) (node (lf 9150449853405299277976) (lf 936847137911209992) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504007331) (lf 8117261028144852451348) (lf 15504007331) (lf 15504007331)) (lf 3375385)) (node (node (lf 33537050976269) (lf 864774697781821464) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441222253865304120) (lf 14764703795) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 62129856897071) (lf 13288128580) (lf 62129856897071) (lf 62129856897071)) (lf 3195229)) (node (node (lf 15369314437) (lf 109962437853224) (lf 15369314437) (lf 15369314437)) (node (lf 14027448463) (lf 84671522357256) (lf 14027448463) (lf 14027448463)) (node (lf 13724918087123332661300) (lf 8707863116264642429008) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 878304192388087836))))))
set_option maxRecDepth 524288 in
private def p31762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c00c861d025e207431742b581d604b2097c7d105b60acc30d861d05720aec17b862b05fa20ec23d812f05ae236c3ea85fd01d6044421188bd056a23cc31a868d098a385c3b986d70dfe04b215ac61b06ae0ad2211c08f10890b5e22982bb0572186c16b8111084624642fe80eb08ae110431d88c8888317f430d844088af023c18c88c908830d3415a442382220af415d82b905b6114c04786a70d3e1104211831908ae247c493859110a9115e088861b0bfa03ac09686d30dfe1a3436b84c50ee6385a211c1110c36179c3f2851f084603ac1cf812d08ae39b437f44418d3e00b401483dd08660b6c22085e70fca17f407587711cee20fa3f2c635124d1dc616d85fd01d618d4369444187aa00b434f802907ba10cc16d83df011e00ac18c85ef0a021104270868d10b9110614b83dd088219ac0e984c288830a7c333857103a60d2a14fc3dd053d0b5e016802907ba10cc1ef802b0fba20f416b412f8566114c016802907ba20ec23d843305fa18ac17b82b90fa20b6c30e83df07aa00ac0108859076a223409787dd05af1a9c34f87e50fd618d42f785010ad6199c334829f8346130a097c2bd05760ae416d82870c36023c088812f12320b5c34f8131124e1bfc31a86d706321ca4462834d056d04be08882870c36023c21185fd01d604bc37f87010dae1b3c3b987230ee2385c14f844106360c742768e671191223630d88db11be1f5421185fd01d6044409786ff0e021b5c36787730ee2385c276844090b318ac14b802b0032216410648618e4e1c0242ec9270bfa03ac36948598056006427d850d0ae2081a42ac2bd05761a2c2f3851c90770bf417b82bb05720acc30d861d0fa21f5c088883a909713ec28f48498b22148241dc2db050e023c46b88ff0d4e1a7c48589130c6a0c6434588c10b220d3418e8907042e0adc72f83748fb71cec393c7b70e451c16320868c85af085c10a891d111a1484747859f123e1a7449342b585b60a1c1188e2b05410ace30e883b0c5e1c1415a82b305e60bf417b82d70e4e11ec23a8917115223743ed85fd01d6212418e829f0e461b3c39d83748e4f187441d862f0e0a1c9c47f861d0c5e0bf4242861d0c5e0bdc46b861d0c5e0aec34f884b05fa1f5a425c10f122618d434684dd104920ee015860700322076301820c8fc700ac010868b0d1a16642c8846304591c16382847b0e4f11c447d47058e4e1c1448b847511ed1c9e17988a908ea2292382c02900320bcc17e81090e0a18643f180eb165d1c1617b82bd05761f4404687270e0a2374424881d042a223c14185950b3e24d434e893a8e0b0bdc23a88d708ea1f44393883b0fc603ac2fe82d70e0a23fc31a883f8c761b4a393c83b107d1c1615d82b9011e0c643e8883b0fc603ac2fe82d7057a023442586d312a2232434e881d128e0854448859505051b4e143869f11a604b418e8705053e1b4c393484b85760ae400c82f30c561874015868d08b617bc27d820c8fc70bf417b82bb0c3a1f543f1883d8fba1a9c34f87e50fd618d42c8868a9077085c41d881d107a212615d82b9011e231c422c63b063120fe4988475120d20f615d82b9011e11d447f88c10d3e0c64320891290770bdc46e847511ad20762fe828705ae0d3418e82b70e521b5c390829c8fa3023c42e861d1d1a21644268e8b10821a7c30088610c5e18d415c82bb05ae0bf4179868d0d160c643e8883d098a16642c8883f050e20ec42a834d0c32086c422884b08e21374424881d01d6043c714c12d056e38a437f48458c32044415b872f0da61de470b884908f62112745c61d1d151dd621187751c2d3a3e11485950a413a36426861d0d4e2104745c2f71d131804317489b9136221c11e88d29d0f18d42f74e8582960222741c8ef0d4e2532740c12305a908b611682d49cff39a44684e7d89ba074273dc4771cf30f741ea8e4f0c3e18d4344868b06de138273bc2910c3e19042f74e75828e0222739c02b0032082a738c08b005600641338345041939be046808b0296031a736c7bb0ee509fe31a868a84fb09f4164827e9cd707a411646fd8f3a1bf2338c49f02d1176633885d90cd939a6148863b062d399e14883109ccb182c3374e63869e39861be82b71cbf38a439c4e5d8c42089427f851c9c4b38943ac4e5b953e2b5c3518ad89cb3183c2864e5785f208e23c9c461075d14e63a585390d971b2c3c947998f321d1e3d387469cab0bd411c8e5385920e2a22cc61b08b139463d7872c87630e441d84e4f92ea253434f88ee9c9b08842904e4b845213ec28e487b90f614b441c47198f661c62724c38d0a0e00f41cd46c7812e1b9436387470735391e283855c9c8b1b9c721c79d0f013906365871c9c7f152c1f04e3d827e040a71dc4a10bdd38e62e28e378a9615ca38dc7b50e3538d625283e09c67014c0394e3188aa1dd62eb87751c5f1edc3d0474f8f661d3a716c5410ab938ae15b87211c531eec3944e278e3238963d986e09c4701640554e218dc2387e3d986ec827704ec16a4e1d8f661c2270dc70b0f6a1bba70cc79b0f161ba270bc42308a93856310822105a9384e1b483189c230da432083149c1f102c0594ae183e207fc01a4a1586a20df2509ca1515c214c45094a158a46149c50a4e0d8a462b2a705c2210a39045e23681170919382611083ab0a3d381e0f681f90069) (ReplayFast.packedGroup 6 0x20fa098c1e302611f8e0c18c688f570da417447278c3e18d4344466d851e0cf4176860d055911de03780c68883188442542e9811e0a443208318826304bc098844105d221d4393802b003218d43d588df0d46251c2b7866d0cce1b3c23b47ab867e1764335860d0f551c9e4a8869510761f8c4a342e9888204bc3508697107a0ba4443833f0e4d1f8e19f856f0bb10ba641e812f0d421104098802b003218d4174887f067e176433585710c1a0832174c83d06c6187c31a868b088204c409786250b220ba4243860b0cd60cfc43d42e9907a0d8c30f86350d1616442208131025e0234045802100321b4c3f182e90c1611bc33380890b8a031a3f1c3630c3e0a3c17687e285d300a400c810905d217642b7887a85d3023c1748333067e21cc3fa8869103e2194420c0ed0966054467f483d825e1a9434b86a1088204c4312886d11d623cc2b786350cda199c1a4860b090e1b4c0f24441825e110441d883d107f23cc3528950907b04bc2208131107a213446f86a3128e14cc39d893e8f5b1ebc3d6483d825e18d435086a511d61fae420861f0a5a14cc47388e30fcb164427d851d05921a2a220c12f0262110412a802b00320cf4103444184aa110435086970fd6095401580190fca17623f5c3df12e2176431a85730fbb18243354773928e1a544a844418ee6232422082ed07160d7c14dc23d112104c6097829b07ba130c09882e903c2022c3ee87eb10e91f7601580190daa1f4630684778c120832174c341069211da098c12f0c4a0a6c24383dd098604c40f0883a8263023c1ee829f1cd2130c30a87d1109a1f744a888c905d21b4c144882d021e0d5441e88df063e04c241ec3dd03c2130a3e8c6a10d4a1f4431a81e111e51f4612a802b00321f440f088eb0fcb15ac10547d18cd21834220c25500560064103429b825e112c22487d1034619443f281e51076110435086a5108223ac479861f06de1a2c2c8829a888304bc41d884d11be2544351861f06de251c3458591088120ee34b869911bd207620f85d08fcb00ac00c833d067e081a3e8c02b00321f4412a87e50e46081a3b9c08f05221dca406c6350cd11f9604784c11cd21f9435086970d4a23cc42088eb0c6a19a42b5853311c51f96047808b11be2034464831f1a0a35140b98c708fa3022c3e888750fca1fae46f86a30e06251a3f2c08b0e461eac13347d18d421a5c36a87230056006439386350cd2081c3d5c02b00321dc62b8820c8e4f022c4b88703110d1c8e14782ed05591c0e2b782668dab1a8434b86a511e621b447586350ade19a2367c33d068a11de43686a510e911062968942853714b447341d9847a222a0eac7270f5504be3e8812f03b222d423b829b03ba1fa40ea80eb0982248a0eac7e905b60a1c2608923090e17f40ea8833021e04b438086cf0e460a8214dc4770fa204bc0ec88b505b60f7440b84c308821fa4073829b0daa1c8c3678701025a04443b8429b916a039c16d8287011e39a44688325121e11bc49c8111025a1c0436787230535110623b83dd098604bc22046d1847a226223bc12f0da21c0c23b890e8e7718242b5850d0bce199a381c6d1029604bc1ea802d0042078c7418e4f1cf225b42c88635076a110424186ff0cce18247388e728dff17141df46d1825e1f440ec86d1102e1bfc24381e11d06393c73c896d0b22259c31a860b0cce15ac293895c8dff04bc3e881d90da2205c3f488b5011e022c014801903aa20cc38181e111de0d4431a86ff035a19ac22681088dff0b6c143831b06ea1cec3678723053603ac37f89228e07078472741d583aa1c0a368c7e9116a0b6c0b880e70da21b5439186cf0e0204b4088810f127220cc0ed87039c9e1b4e1b786d28dab0c6c16d828705351b4640b88b5011e1b441928e7e8da3205c45a808f011600a400c87e90206039c627845799f205ec68c41d9825e023c04581d9102e1b5422b83470359115e36a812f03b2205c147802b0032068c30682ad05da3a0c727896d0c6a115c334413186ea1ce439e86d70da21ca438182b7046204c236ac12f03b2205c0ce812f03b2205c0cd81e10da91cfe306866a8dab393c30686350cd50ace36a873e83b30acc014801902e20764116c143020907660b882b307ba130c09782b312460764259894c83b304bc48782b312460a3c01580210fca1fa41788477027a1fac0ec8e7b1d06393c4b6861f06de16442cc822c8fd724e44a683dd07aa023c045883309c2133469d8d6d02e632a23f2c0e91a191f5627d850c8ee70d7418842b3825e0acc3b8c9390dff11bc48746d3811e023408f8e7c856704bc36982b312d91b4e4a68613051e1a6c741897505da0cf431a82ad089619aa159c12f0c260a3c3e8802b00320acc176833d055a112c2ec84578ad615bc10542b388a60a3c4778e4f1cf20acc3f4844188fa243a159c59911320d3c2c88967042e18d422982e10c36023c092811109160acc09886ff0dae1ca470982b705122342159c08d011601bc20f80c6825f04bc16b82b308f62292159c2d7025e0acc30e88ab0882180c31782f711421a9c34f88b3117215ac31a8667053e19a2220c2d71156114c016802907ba10cc30e83df0056180431782b905760bdc45086a70d3e22cc45c86350bde1a2c2c8850088471874301884b057a18ba16bc61d0c0e0bcc317412f8056)) (q (ReplayFast.packedGroup 6 0x210240fc0551049202e065809502b2200670e86e08da71b4c04a47f18896130a3e7c0970da70e6402bc6eb0e6e1d3202ac08f1aaa022c6408019005201540b8817302f634546d481d70896041202ac1af011a335c5cd8b9703b6074c0eb87cf10020b8c44387b50dde01541fb83eb1b6a36843f8881f0ff21b4c135880b0222398a02ac0a9015a015c02a8e629097022c4258c80910f022c64088758dc6219604a884b8082362a3f8c1d703a606bc0468cd707be00b401083d504d20dac13c8229043e212c60c80c51b420fac05686ef0dda1bdc3da87b30e6e1d143b28757082a16bc2d186d3076a365c1c78059074a213429587f0909b023c6aa808b1902006401481731a2a04146c5843500820e62425c08d19ae023c6aa808b19020064014803900a2029c37787b50dc602540bc81731afa3454424c2a9020521061d280a910671d4c3d386f0903f022c64083df07aa16a42d785c51b66096c2a080990dd21e2c3cd8e471b15205e2308d968fd3091c1e647318f0e1ecc3b247299c4202a2392c06f0e43103c06346d78f5e1c92367c7bb0e6118be1b582788b3305ec67d4355811e0d2e19a8e688683088428f42e98052006411641d986be21ea098c12f0262076441d86fe83b304c409782f505d2182443481d912da0d043b941d9825e0bd4174860910d204c41a0877303b10d0617a83df07aa023401680210c3e18d41b1868d04fe21ec2d3822110961e4c1dd823885d318bc19f8019067a00ac107429f8c3a3a22109c96d03b325d434d894c826318bc015801903b20cfc19e82130262172a109c62f03b20cf419f802b003204c431781d906820ccc09782f505d20f7c1ea85d10702031411c821305a2087c11085ad0c6a1a34262841f03c6076c46088050fae2094144835502a21854175810f103d0766174812f107618bc04686d50b321eac432829f05920dbc0ec834b0c3e0f741ea859110921c9c14dc46109c1076636781d90d4a0a6a368c14b03c90a7e097883b0daa18d430f82e90c5e0f7c1ee83d5011a022c016802b0d161a342c8829f09c2070c1a5828f05de18341a386d705aa213433385c5046a031a1a5c83b0daa1eac31a8721069607ec368429f825e20ec36a86350c3e1a2c2c882e90c5e1b4c39081e508e60a7c39d86d08e43068c40b86d08daf18d430f828f0c1a17bc0fe85008da31b4435288e30a4a239a368c93f0a4a250a2fdc3bd04710c6622185ee85d304bc41d808d0da21b542cc88990c5e0ba41a2833510650ba6097883b0da223bc04686d50b3222641a786350c5e0c6c45a828705b2210418c86d306de39e449c82e90b22186c1a58967043607ec4ae85fb053a1c8436b8729056e04440eb87e890830d2419c8833910608f443248178c1215ac3334319906622d436a861f129a04bc1ee83d5011e205c43681e505f2052c11c82c505920c64346886509c211cc261884112451b46097883b0c5e0ccc19f8341067a234444186d103c622d440b802900321fa408180e703b621d243dc21f04f121d64ba894d07ba0f5404784e51066133c0a88d008da320ec04685990da121b60148019108921361ee884c90b3122c241814708a1213622184c28b330db42cc821f050518be31782d7025e18bc14782ef0c1a0ab41ee88590c6a2134335486591a222f435288c890b318bc097828f05de18340fb82ad011e39a41ee83d50daa0e2c0a182cb059a0d841af84e510b204040ce886510bb17a4335485987aa0f74272889b10da216434b885c90db234434b88c890b3023c441894d1066205c193885890cb1234243846d07763952426c44b107b0674261462f825e18bc41dc61d05f63a223fac36d0b4d18be097862f0dfe0bd441d87f5129a1a6c41e89748feb04bc31786ff05ea1fd241dc12f0c5e1bfc17a896d0feb20f43b946ff8dfe251c4b686a511d51bfe74186ff0d42237a37fc6a30d4a251a317c12f0c5e1fd437f87eb85920aec11c470381161c0a37fc7eb0c6a18bc1ee802b00321bfc261866b0bb218243f246ff8fd618d430f868b0d1a04bc31787f503ba123424384610dfe20723fac14b010e12323f5c62f025e00ac00c86d50fea077c2468e55077a1fac2e847f58daa023c73483dd0986219442685d88dab1fd4727462f8056006430586d5098219ac2ec85e10c6a18bc41d886c8ee71dcc350869712e118be317812e90db00ac00c894d12ea1a6c3f5896c8dab182c0478e69025e00ac00c86d510da18d433488750fd625b441f8e8290eb187c317486d825e21b472788738c3a18be17d862e90db04bc17a886510d31874317486585ea0f741ea808f129a234445a881712ea0c941c583611066139442cc4cf02a2356a422c14302051b5630586d50cd6176431a884c8dab04bc30586d505ea023c734808b108a18d4326885911920e2c133835f10bb0a6c43a485985ea022c34b838b04ce0d7c44d48458c161b543348845109b00ac00c883b90761a8434b87eb12e120ee015801912a21a5441d4845825e20fe17a883d86c60e2a36ac7f50c6a19a401580190daa237c351883b928e1fae2b587e58ade083a36ac02b00321a8435286d511d60954098c56b041d04be09781310fea18d43f5884d11be1a8c4a3861f0a5a14cc4a187e5127d1fae09786a502621fd435088eb0c6a1faa40fc1b7056e394438a47f59076) (ReplayFast.packedGroup 6 0x17fe3c585fe8ebf1e2c3e146c58f4e1b123a9c7a70ea51cae3d9872a8d831ecc360475d8f661e1a2ffc7a50bfd1d6e3d185fe879b1d7c1e647598eba0f32397c75b07991cb63b083cc8e571d641e642b78e5e0ada37cc72d056d1b2639582b6819f1be406740158d920052361c6c300291b3636680148d8b1b1400a46c18d820052715c38d0a0e00f47154e2387e2388a1a0c621068109fe30f827e907f188474746b78d6e20fa338c08f0ce1392e3108e4a9c1f1884726416b811e05aa0b3c08f02cd05b6047816c82df023c0b743b587220ed21d6c3910759382e0468e0e8167023405946898c3e1a2218bc291062d1a4630f86908d17187c3454169811e05a2219c3930865027e045809e8d1f187c34740dd852a0372156c28f0559147e310851e8a37188428d4e098c42382a28ec6210a391486310852087670e441d943af87220eba280c3950a0122ae3118e0888db188c23645e58bca22aa749c6b9107504be349812e9d2310d42614e8d85aa050415381029d171d1436d4d3b88060f8224ec49d1a7539e61c68e789d1308bc281820a9d07126473fc401053522e604688b88f3f1e2c3cf4e7d8cea162a73dc4090932210273cc25b0d8d394602e8e509ce3096c04b4e5f817e0efa728c05f05a9393e12d809a9c5f101c24c84e09c570e6c712c7990ab937d621a8df49c2301047084e138072384236fc7370dbd38466b684149beb114c09284849adb1d9c6adc6e30129175e029889a84230adc2eb8e2f0e550826108801d041134ee24d85ee91ef23dc1f683ef1c01236e46d86be8e171ed43854d19805e0422680c6db0dc71ed43714cfb87260f8267cc2911c211e7647088f50d2e23c21e0c04307860f0421d84bb07321e063c0879d0e91269624c84c292eb25d4654817d18d525d60bc81851ad922e60dd88b892e318fc34649678cfe09dc2d4431585220d9c18a49438bce154c28f85ac927f17bc48b839507c124e624c87f0926b109c2f747a18f42175a498c15d001e0942493c049031e034c0854923804a082a38bc7910e2d1b1e02085070d8d247e25b87978efe1d9a03bc7970f6a1d9a03ac077000201d237dc0ef0f4e1bea48ec0cb02b91c2638487b30e851dde3d7877686270a44189491987c2245e2a985510bdd1e6e3cd80969227005c012890784ce082a47dc20d054e0b5247bc8f31bd60fcc6f448f387d20f9c6fa479b8dd21e2c3cd8e4691df00c41f048eb824a0412473c68709c9237e33e85a891bb099c4d248db8c0219ba46bc63b0625234e1ca85ee91a313b425c48c985ea0e2a3e7c3c30f9d1cd63ce87348dd71cdc37548c782f202623bfc7b50efd231624c84e49183126432b48bd8c1619a245cc0d30ce122d601c80969167188c30f84de91570b142f6851c9153187c31688548a7314e41cd48a182e61f3a405c1731015226e01c807291330774246470f8f3a1c3a32bc67d09c9192e32586570bdd224613c85ac911f08a413d4887910e025a1c4c38307120b52446c295052600d2445c095110f38642af484d8382383a425c62d090d21060e384e08da7010436941c18382071416a48238f161e6a271c4e707a2138a40fc3d307b613822c7c5970b1e0f82382c61f06d21c12346c61f0d19205e17d82388ffb0a3c07c82f105591fe6152814102051bb603886ed0f661b623f7c6eb0a821cdc3b1c76307991fa63a287668fb701043e9c0970f97104c3e4c6eb0e6e1dba3e3c2d702051eee18181790ff91b763d386dc8f7309e411485a28e3b1ed43cb41318d2604c2188c6b309150c26302887284d70a2418441a38f761ee2052c7db06ed024e24b81b502b101561ee808f01160f540468c811aaa335c02a8311036a36bc27287ab0f92212c052817103ba07840d1819d04d635f468a82570606032c04986e90dc21e2c3d9871d0e12093c1e5815c814b1f24425805507aa0f740478d55011a335c18881b51b5e13943d5808b19021f1c0a8817902a61f2c6be86651b66096c2a080970dd21bac3c587370e3a1d8c12780a507991f1e5ce83dd00aa0f540478d55011a335c18881b51b5e13843e484c3084e2e6427286350c1617bc42587ab011632041ef802d00561ff404a83030dd235f43c586650f3636cc12d85410ac21f1c281827d0b3e14023e4c3dd00aa0f540478d55011a335c18881b51b5e13846d48817011632040478d5502f6023466b8311036a36bc1c78840862301540478d550116320442583110f9236a40bd8495012a1fbc370819b0f66345438487cf819605623e4c31100aa1f240d187ee8623207c02a808f1aaa2e646be830310460d9418847c980aa212c3e4808f1aaa022c64083dd02e205e42618d7d0cca10d46d98d8b04b61f3a3e6c057012d1f1637787458f6a1d12135c08d19ae023c6aa81b11736022c6408b9704d602943e983031afa066c68a803f0f8a025471287e88f8b1f3442687c48fa71f4c42688bc8fd305543f447c78f8e1fe43fe80a5048e08f40aa83cd1c4a026243ac36d04f121361718e6290830f7402a83d509c2114c0468cd7011632041f8805907461d44410c7b510e9207e02a808d19ae022c64087c9104209bc6da881f1b16010442080c5010a0eec6d08d9707d6016405486ef0f6a1b8c3a2809502e22132420c08d19ae0f7c04583d5018e306420f83b700a2169c6cb850f07e2))) (q (q (ReplayFast.packedGroup 6 0x9ae319826a9fcf0d4c1bc4fe586a20de23fec3470ff93f8e30687fc862b058418a4fe19fc2281c501852514013f867f085330a5a2af27f0cac70a4e2b02398c3e708221cc426a4fdf9c9238ac3a383c50ed210527eec3eb082a1dbc0554fdb8c6a1a32468c49111a13e160da84971f0a02a27ecc4991faf101c1f048d78286235a7eac3e90b6e10527e9c76f1c453f460298fcf9d2a16dc7e54fcd87a216b27e5cfa70f5d3f261b786909f8f13c42dc84109f8b10cc7d74fc384de1bbc7114fc187a6207e40f84df1f7f0dbc3454fbd83ce082a7ddc6dd11d53d967b28e8e9f4b12647d24fb987b615ca7dbc18d093e130a7dac3db09853ece02481a7013d063e0c78e8e829b1b24209413d829a04f416a4ec5880e3b1275fcebf0db13ec60c381bf1d1d079e0f386c29f5f3c6c2b94fad8d8a1b927d5ce211dad3ea675f87648edf1bdc3b74fa38e561d92364c6df0edd033e06786c88abb15042ae4fa18cfa138a2aec5bd00a60f943d787670eca1da438e874f0dba15747c6cf8d07491ece1f28fa30f653e663c3816e9e3b0f9401c8f991e3a3e827d3c7530ed13e8602986db0ea23e827d2c40909c13e8e02980950dc21b943a786dd1f430e947cfc52b0bad01de03b87ae9f3b1c742ae4f9b9c32025a7ccc0391f2f1ebc7cac7c9012d38b638e8e2c9f2712543974ecf838e3b3a7c8c3e51ae13e3e01f80969f1b149c7194919872224627c5c0230111047608e806c9f13152c2d44f878e8623aa7c2c6f70ec53e0e06882d49da73b4c0ae4f0b87de3c2a7c0cec907353dfe3a2839a9efb13ec2f74f7b80b20fc40544f798ea61d627bbc465075d23ae01e839900e210d44754f7585ae121a7b9c499034e1fc27b8ce170ef924662018918849b15041264f3382da3ccc0b44f6f80c20e441dd87929edb3b9c7b5c7431c3e3da61378e229ecf130c30586370bdd166e24c8461076a166c26f46cd8d9a1d341cd4641886a0e621b4c64106d21a2a7b2c36702d93b9e0218ee69ec71d3c74a4f6187e61caa7afc4330bdd0bc617882ac9ebb3c7c04d4f5b84ea09dc16a4f59891e0f827abc3e102da190c1894f558db61b8c7264f53812a3d463728f4f8e8e39220fac1f500693d36031806505a93d2e78d83e09e9300941064f2d87223cb27a3c14711ad39d60228e749e8b04dc16a4f4380d60b523e7c7cf01513d060698f3f808a112c0a381049e7b0d9c1894f3b88b610ca79cc0a91c42025279bc54b1c6b023c71a4f3582da3cce1b387869e63014403843078082141c182cf1f01290846182830704213cbe131804b013d3cb62a58d3a9e57015c74c4f2987ea06d40564f27811e034c08181ef00693c96081861302093c8e31d83149e43114c28783b49e3f015c1cd4f1d8dc6025a78dc54f0a9a17ba78cc3e1091e12ea78bc0cb02e6024a78ac2070416142c1564f13874a3c46134850f0b4d3c3e24e85ef0a9e0f82786c50307351e2639787889e17151c3974f0987ea23da775c3f51dd53c1e06a84329e0b00bc1054f0387e2144c1378f01874a04364198e22820f043400d81069dff095404b4ef38a1614247794efd8c9a17ba77dc1bb01653be625385ee99f7197c326849d19f617ba77bc1bb1d513bd6026820b005e0412779c49d0986193418c4ef186ca1e1a777c5470e553bb60c0843b0da53bae0da80a89dd3194c2f747b78dd21b847208e1f0f6d3b9e21d83989dcb1b8c04c4ee38dc2026a770c6bf0c6a1a4276fc1d301651d861b486410d211c063b087009dbb13ec28e4edb8142031a76cc6ad0cd53b5e1fb89429d2b0fbc74a4ed587a615ca769c70f07993b461c680530d9a1d341cc4ecf88121392766c49502b904ee0a4813a9d971bac04a4ec98e9e1d0a763c4650245356e6ad87509d87182c3354eb99d723b0a762c67d09bd3b0e065817702b13b0608c811d00693afe70f80a89d7b1c3c37980a89d77183c2284eb98e123a6275bc743092a1caa71ac4071c693ad603080349d6711841d64eb18dde02aa757c5410e5d3ab6745839a9d5714c40394ea9830e3a3a1d4c5ad09c6143c22983a89d4f12443b14ea584d202ca751c1e900693a8624a815a9d3f060401f809a9d3b061c46b4e9b894a195a74cc43b07393a360268e8c9d2f125448e4e958a260e923aac79f0ea93a3e06981689c9b00e404a4e178a821caa709c0510151383609a814105a9259e20183ae9287014413780aa91ef014405548f389a21caa473c40500ce02ca46bc0d3020923063208369062522e60da8093001202a242ac02f0205213602886e10f87387c05547b78156002c1264539871a14e23dac08d109917862f08942822f188c08b47b387ca384a3d7c3e508291b1e1c686c68f4f102c4b34657880e195a3d2c40711cd1e8e30f88548f2710043c944e787f6139a1ccc38d07310e761c6839c872f0e341cb439b871a0e6a22ac61b08a91e8630d8e168c4f185431346798c2e19e233bc6170ced0ea61c783a887430e3c1d043a7871e0e9a1d2c38f07491e462928e0c853b0a1c14e42a1850e0a821d1c38f07451e2e0c388b88f0f0a4446b474191ee0f944794737880e2302383c7410e0d1be63d786f88d9b1cdc366471f8e6e1c7a389c7370e251bde39b86f68eb71ed43ad472f8f6a1cba361c7b50d851de63c887788ec31edc3d040cf8f6e033a399c7b70e65) (ReplayFast.packedGroup 6 0x240a2fac70310ee023c73488cb21f2022c0468c7104b608f46bc90e1112517c687c869307be1ab4357863512ba256417286270be217dc2fa8535115e246c42882ef055a07dc22585731cc9054687c86b112c2439c46583570f721ef4399826b03b607840a88830a1cf023c1998e688f7343e435889610d7a256434983570c660e0c33b87b90b02224a1aac02b0032439c1aa820e9207023c73488cb06ef43e4349834d06ee0b94171895d0fc2120448147b987be0f5404687b904f943e60988054a1ef11fc08150f599ee05ec62650f398e243c612d8d78a1d70d1435688af12ba0b64875435b8c660d34046835aa1df0acc1bc50ed8e72068c1adc35b0cee224c2ba827ca1d717dc14e508b8bee422a0a8c15110210d6e2c0869d0c660d6a874c3650b511ca63948e4ca1cf023c19b8e68a1cb068c33b47198e323874127824b0796003c0ae458b87ee162a33cc6330cf11dce2e9845484271dcc1094f55807201447aa8072a1c7140c18250dfa1be0562870c5c304f93c4e17982ac8e6b0fc4789433182f20c0c04d83310e6a1b9a86fc3c301511c8e30981010e4543761ee84c2a1b7003405548298996133c41450d98c0621ca86bc7af20161d9286ac047054608dc1034fd39fa61eba0d5c1ab2169434e33185eea1a312641fd84e4819b0334087815894cb0fd453250cf8186174285ac04b216943362f78917072a3f62865c3d90b5942d612f809e8b0f014c85a87ae89af019c3b684d70f3e0f2c2c34eb388023aca2c5c58b015543262309082a18f04f424550c580b23a52858c49521611e5e3cb84b8a0fb23dc10a8051015200e4038810f06b241f27d1cfa308213afe75f8070a1870bf414f50c19f5622d254ac69f1529248e00b89228b171bd43cf858aa17f009472e83b0a17b0fbc84743b987f20ee485dc061076142e627d851aa16f0fac0288415216b1b240394711882a1b2444d43c98dc63fea1e3c3c700220f2485883030e2242ce7208250a1630c0c0be815ca15f035c0dc8168a15b0aa410350ab846a07a410350a981a204dc08450a79c8a0262852c50b0a1217ba29bc62505ae14ec29b822f0a0608222c6d0011ff5135e202876d0eca1e7c3ae84d709aa06bc22980b3076a09a4287858ca147071c23080b3076a138c134850f0ce61632850c4eb07ce105a84fc3e907ce378284ec53f11153f1e1f48ee70fd23f1a84dc1e91d19426601e87670eca1da43a2874f0dba3e341cd48ef87d216cc20b430d811e12a418688eea0170fc4805509787d2105284ac54b1fb225c41f05045a08a415a789c0591c3e1d3c78980aa9ffb150412c8303079a1cb43878e4102ba003c7fe5093807a0e62848c0410731402e3a78e1f00b2402c05484532031423e02983a4a11b05c47484ecb87321e0425a47a189723b2c3c242b587221e4a158c2dd056904ce08987a0825704cc158812aa1170b7c3134f4380d23d0a3e4c03f012a1f243d75089859e08e2843c8b90dc142161fc83fb08d9420e24c840109bd420612b8096a0ff01441f586e10dca387c36e80ab015201cc831810f06b2085483ec2e71c5141ee0bc88b8a0f301441f5814d829a01c268cc04d1a32083a83bc09d04cd41d63b584129dff1b8c77f47cb87d61f2a839c767082541c63e580949a770e4469d506f80ce10141d7506d8b821062477c8ef02d93d2600b8f4883ab0754150506b893e3fa279ec16d1e7a05a2834c04d0212419e017820ca0cb195432f8db2a0a30fc4805503f87d6104a58ec461090d2c1e24f8ea894cb06d47094a1b82fe02520d4c1a9020d28662fa862693430cb4197832714c9267650c8325133a0c744d0432594320c841928a1a940f40fc50385291405279e0da830313cd288e065803f20a2057250cc99f14320cac5114b03960e2c740da8b02a0c700f403850618082025a82fc3eb015541761f586ed80a21bb4055505b91721d9420a48b99c3a387c1fa88b8a0b31b8c3b38414a0af141c1cd505580a201645ed430580820c12829c11b0069414638786e70135413e310861f0b59413602880a6a097068c3c64e63842a398a824c05907e202ba559cab313fe14c455b504787d61052822c7e90829410e0218398a08310540218ff6a057351c81580cb1a0d275629689d4a07f14d42958ac68f9b01043e68398a07b0fac665503b87b60f4481cc6210c3e168a81bc05100e540d60288fdca06701340815031871a05fc369502f9a8e1b1c62f502d987a1b1c664406d87ae0f74163806d111940ae6c28cc920533ca4813ce1b01253e0e0268107020a0a3c7c150259ca20222811d023204a2afc2998acaa04b14c429a8ac0a0472814503852f140140863708096a03f11b41d5848ca03b0ff42e38420a03714fc1f4872a8e53014439444d9835e114c26c5019835e138280bc1811ff6391425b50158ece404e3a28ee6a02312441f3872ea01f11c41d7500d80b20e927ffc6e31c3e3ffc04a43158c760c52338c18d0ce1402e02c83a2a01312940df84e0a00f1e0425d50058732400e3c084b6a0031f2420b42a5854a040a7ffc00101513ff62a082509ff700fc0c080949ff3014c1d14ff78fd20e627fac17b1fe7010404a4ff18776022423c83ae9fdf0b5c1034fed894a05aa111c035111a088c16a46378c6e18e41f0435b86b619da7f5c017004a083a7f4c1a10985)) (q (ReplayFast.packedGroup 6 0x3be1cd87e91fa9005611680150e921bf40778b2a845b00543a18e1d0d522d3c00a838d00820a3414587430d8201645b78ae9002a1d343758ff3030a0e34020828d05161d0c360805100b238743548aef15f62b9457b4015802a031436240158d8a2bc400a8f6f045a3d4459e422d845a2e441fb8f51168e151c275838d202241ca57ec57b0155005600a8ba31ea22ce200ac041167a2ef40c0805900292bc65bb86c5028e20043628045045a2e4402085b70732411c21a87670dc63fcc0b88185020a041c0698b5495d301841dd839116b12b960c380d3011e2b9414289610f251b161168b9100820e34146828b15e2014436286f11dad03be21d80ee8f2701347f146a982f6439a116c8011ea21e4c1fe838d045a3eb4027805900a21aa457d83b7050a2bec5728aef15d20ebc04780d308ca0134171818702863a34366c187037a0c9c1ae81e48d5303143c9422d830a3d443c980410d5208b41c6828d05162ccc366839b0e861b0402880c515d11f06308850c8d9b140c2838b4b0b8a152c13085728d531e4c1fe8041071a0a34145805907e21b3436086c50d861d0c3e086f10ea20e641cd8e23074a12cc25882690a1e148c29287590a7a169c2d685c50b8e19cc3548bce845b05c4400879300820e34146828b018a2bf4026822d15de014458086c1005e1b8436c8743012e01cc1cd82551d112c061c6828d0516014436086d91f0d08b6069808f030a05c4020838d051a0a1414582e3045a42443a186c100a22b9457b82a912c23834081422d886a08b257ec041071a0a341458afb16ae014406986c10db21d0c87f479380822bf47a8880116ee2c045d18ba516ae2ca41c880610f26051c5ae88cb0ece1b8c3a28ff3073205c40c28435020e2d561548b54974b3d445d28b2a97470fac020838d051a0a2c02c86c11f5a1d0c3b28ba307312e965808b77008243b4399843507321d1c3b488cb170d2c065bb8ba510023d445748b0115dd2e961f58041071a0a3414580510d823eb43a1876521262e8e259841296032ddc1c68733174606147d68ff300a21b8c580876711952e8e5bb8afd00820e34146828b174a1b045d19020974b061c0698051174a258457b4ba5850a013c02c805115f62b9420183af0762119428c8e8c97470fac1c6828d05161b1437880ab015206bc754848f047e1d625acc045027e061c7938088900305ec7fa880121cd2bf68708afd030a05ec0c0817100820e34146828b16b22e8c8488435096640fc3b386c300b243bc87580451e8d2e8e146828b0e861d1c360876900b2232c87790eb01a60eec5d1895d17892d668708afd030a05ec0c08171167a2d645d2813f008a034c4244afd830a05ec0c0817100820e34146828b21fa1b0436c87430eca4244259903f167a2d6457e80d321ff013447550fd80a22bf45748aef15ee1ccc580814311961d9c3a29091086a43ee1548106a1c30e348708fad1fe63d4402886e10dc62bf45748e1d0ece232c8738b010e662bba870d0e1071a1b4c7f98f51086a1b8470e90e721d643b4877c3bb167143b6022813f1d3943ae1dd8b56a1cf0a341448ecca1c30e3402c8fad851a0a2c0208fad1fe51fd63fa85a28d9b0e3c146828b0082141c36650ad89f63822077c28d050e00fc0c080ee854b38341524e75877639d27a8c041051a0a1c7fd843b1ea1423602690ac9e5701047958ffaa0eb16f48224fe385520b8c7d8ce0d2065240e1f589029ea3060437dc6fb0dc93cd6848908d1fe53bc61c686d2802b0a34145838d1de21bf400a4ef1851a0a1c21d80ee9da7014c8314ea387ca423a4bec7e9082125860c5830b037a059a4aec1bf094a062c0b449598f0a1bac7fd495587f6108248dc0571d3d240e2de841491c7144c1378a5e8f1f3abc3b340f181e200d227ac6f90f1e13d2469ceab0829232e1f384eb082522be21a87cc9127118473d487787c221d61c988d290a300f412d8f51012d20c6293908e9023069c069849f1e6a063a3f0c0ed12f91efe39a86d88f7b0fa42d984148f730e3c24883ed0e551cce2528fb08e47124425d4703896e0f9c7219074825b3b9c09646cf88c2121233bc3f5015117d6024809e8be33c342b945ab89223d822d2c5bd0f5d0cde19b8ef086ef1004203851a86b716ac1e985a486ab0c0c2a38ed2864f034c0b342e3872201ac751426b88c6138207fc61301fe0bc20a8c08f21f21a4c0a8831b1cd2232c1358877063e0c8c19388e3115e204435d82e30e463f8c4ae87bf12361f843d682eb143109ae87c869304d6238c35e86bb12b2257417187bf0f5a14d442881f7211622ba171c08f02a20c6c73487b9119509ae0a8831b0e06054418d808f1cd2232c18e88af064220447f187e105c609ac4b0835721f21a4c4ac837d0e72068c1ad426b811e054418d8e69119643e434986b10d5a238c4ae834d0be20b943d882b306f9054687c85f50cba05444718693011602341aa88cb069a0ddc39c86cf03461ccc4b0863304d619dc2ba827d112608f41378877187a333c1a4817b10211cce2fa815111c60d5446583770e7a1b5c87c808d0d5a1abc4ae895921d614d4294887710a2255411e822110ea224a2fac15111c643e4349808f1cd2232c1a685f512c21ab42f8895d0f620b9487745f582a2238c0478e6911960d3487c8693011a18cc2fa895921da) (ReplayFast.packedGroup 6 0x1da40f288cb035e06ec6d28d510896125c4508d10879b19741e68da5165234423dacc151f3e364c89785b71b6217046d991111b5616bc5c68b8f0082024404b87cd0fb61b9421a84eb0dba1d1c6d2839b0cba14c4291852f00ea04943da89df08ca11744fa901f04ce293a4fac45d08ca101403384750c5a18a41d889170a321e9c16a49df880a019c1da84870a32205c13389f48f6b10140338453099a132c1da84870a32205c31687b50382167c4ef4f9fa25e010489b839b0e861d343a786df1f3e3a8a89bc0531d56148c36c91318e9e3a8a897c041226236c41f4912ea26b0704473513188163ff46c9913107ce44ce3bd8daaa2630104897c41508c61d9c3b482550dc61d1436e809521220e6c21a850304ae35e41e68d11165203a40b98da500ea35441178e99221544b622f85eea25711442445129808241d2893c5b71b614496229852307413bfe02089390f5e140c3b38eff0415268624a89a0a24712643d24707816e1c1a890c409038e02ca383c70718ed12de7738781092a10ec0bb84b6a23f0a9c0834707816e1c1a88cc6230c3e138a383cc7d0e0e43ac1f183e907ca0f9c63f8c7518f61dee03391188e0f02e45ea412d8ef61c1c096511d833a0412888c1c7222143ee0a1819b21f5446e0be84b89f1b014c7c64b2b9656232a88cc461038e138c1da859f01653e3601e8f8ca22f0e240f2511587ce12443c788caa2271e3c20a51118cfa1184271510f871a3aba886c6b104fd442e0dd8670a2130d7c1c551078c3a122a2b0c39b0f3215822d5c53f0b55441601790329c6310e421b8e3084bf0aa40d2804b020e042c092802f00ea08bc12f510380e201cc092822f20d1438622290e08353112c0d4510188a63fe287fc7470ed2104a866c6490caa433287ec7431c9143be2de8fdea1d700f483a50e78a320ed2870c0d515e10d161a28106a16707ac28043c787220f1a7fec3e51ff942ae22d8ec4a153019c23083b4872f140c1cb43c7878e3f6284ec10b210300bc10740e381c61b02839c3e520e93ff602990990f5d3d0624b8ffc828b05147a0500d86860832801c4952035093638d824ca0030a3c149820c9fe30f941f38d909fc7010c83a45638a0e158a7d6c4150ece1d1402190569f2b19f435f4f87851e0a4c2ef85ed0a1a08327c2c045026e03440824f61846e08d416a4f518a8220027a3c19102d93d0615390329e77144c5624f29826e03440914f27892a05f47fe4f05886a0e5a0d4c2a903513be613b88e69d2310147484927924e3ecc1a288109ddb406c3b2425f84be423206bc0d702dd3b46069819120653ae624f816a8cc7130c331849c9d4b195424e4e9b811a016c023888c83eb08140fa4e9980363c1274bc28f0526083a722ce4501353a46310862300ce0ed2744c1bb02d5398e21d90031dcd015e02b83988dfb01040bc83030dfa026a713c3e907ce380a48dc91b1dcd118e02081cd9f2a105209cc063039a118c06881390245389631083b4970f0fbc7fc4b2b87ca2c86029909890630f9c400c4970e550f361548d19041204941178074850b12442a38f6084971b9436e86e10e9e0fb441885d682bb0fa41f28df082330a54148816c822b046408a9032802b00540ae8b20845b13bc209415d845a0574332822d80820e34145828d045a095404b86e10d82013c3748e410512200459581bb1dee092c1e88ea4845b005459080bd050a0f341164ae789523be2142c66515ce08b4142880116563bdc5a7c4a915cb129c85243cd8a0601041cd874d0dd6389a116cb8715ca0576146828900822d7c1168b4f02f2025437486e11c8238740ae83cb079908b60a7818d093e38940bf8e910459389e713809695cb2ddc5c38ae50b5e01045af8b7f10022cac0c287331cc602525c3c665170d39f61cc87e98fd210625c3cae50b5e2ddc5c38b2b96563d445bf4b87970e20065a7880116fd2e1e0cd81bb1dee1ccc193848f066a2dfc5c384eb21421d9c3bf8143096a10d40834e638dc62e1c5e7c76721412b965e78289051601042b9853d15ca389e12b8b5e979f3ee45e788011ea238965a78ef716552f3e3328b7e978b06f41718e8c977b400404a4bab88ba17ba5d3c01f0066081a5d2c2a304112e8e32d8fda96bb0fcc73e4939808224e43d74b5987361fa44654b5785520822198c25706612d5612e909c96970b847314b4787ea3e1259cc03d1da126860218eb8864b26841924a2380c23fc23d9c1731445166e01c87b2878f10042cd401380260f1a599c0431435231e12e88c680db0b140364b29871a3bb2580c0431d312bee02290a895ef011c855467987e240321abc3570cf12bc62508f3a95df06fc74d47fd82ee3a5a37dce250735073e20481cf06da02ca354c60d0ff9005600a86650d511b1649c8414802b1aa437d8b6f16be00540208b4f011e127c12b8f2d0d892b9604b8e2704a124e63f4839a8dfb1ba42a390b28df72d7c020838d051a0a2c02c86c10dc24202362c09717221ba42a38e41079b0a24145825704a1028e0c98f40802b01041c6828d0512028c0bc801517560fd40da849702be1c3c37386f3079a025c11f8f28802b00540518179174e05cc59581711271028e1c6828d05120a2c7d68ff30dd21b847208e1d02ae057405183cb04a51aa600a8b7e850f127c748422d80820a3414386fb1fe5)))) (q (q (q (ReplayFast.packedGroup 6 0x26bc18f89b0936b0ca419189b6865f0cbc4da4a9d953e2a9454e869d15b12a9634d86a715492a7e35186a10d2a2a7a8f1c04d0552083a4ddcc87189e05dc630432f86460cbc4dd51e18a9a1402807c47b201d093612686eea3bf096c8a549ed956e27b42678acc926305ec04a471f885e046c06e467780a219da389c7130e3e24c27e5cfcb1d454776033840507611dc60ce81430ee105663858158a32301141478295027e4642575c2c5057208e457551b7833e3cba369c6d316d144f61478295108922960228e3c8ee3112c08346d3971a1b4c3b88af3007a44f45758b0d0b822e644528aeb161a2c0c5968b290cb22e0289ec2c5057208e2452c50307361d34375809704ae196c5b047718da62e343b888a496070a4c147804d04191dc616282b904720a4c147804d0ee2081a452c6d3171a0b1415c8239114a2bae149828f0096098c10348a5961a2bac45282c5057208e41478b9307d203bc0e6850304aa0822575c8a5161a2cb45758b2916462e048ad82570cca2d82575c40b05222cb45948b81225e2d440b980950f921b8c5b88767082a1dec1f38b88914b00f40218aea8da7011c3694825831a44f23ebc54b1fb11b4e36980b916451b4e05f828f052a1f5c09f810313ea05c421a838d0da62c323ebcb8d0fae02fc3328b0d165a2ca45c047d7817e1f5c5868b2d008620940bf8b60904b0c1404a86e10dc61d3c3b39047236e2dc23ebc0a1058602fc1c682c7051e3ad40478b2d07763dbc0a588a503a21f5c075882501ce1b4c5814081858a0ae414991dc80fb020403e8034a3bb0a3c11c8206a3b71d9c2d251d984b6475e01c85bd03993ffe3b38fff0ec947563b288eea3a7095c8a551d184ae1f6a838c03f20e13ad6149829507223ad28e7c045028e27d28e6c25b17194536132809ea27b127c08c5073808641ca007c04104ae026c37e86e1001e38748584ee384ae3b8a006c00d2035400e020809b0dd2208c89e44fd89fa14727b1c3e921d501de03b914c8f2b400c3b246fb8df644f40008f630f29383e70790b91cba082a8e5c63b0cd5472601c82a9009a014c2eb8071045e049442ac855211940462d8855e9e1b1d0c7864bcfa0222f3a8e3c43520d5471676491be87a70f4c22d881ea38700e40388d011f1d47063b387690dc61d1436e8e4d212603a476951bf80a63a527a3c0d31e8d46f612c86faa3770fa41f38cb09ab305cc6ac485d8bba21728dcc623090d115e22b8179030a33fa869c5b71e75194632890d2a13b111c06a810484a30aa41284a07940e2b2c562852d1409234e37786f11c3e1d1436e876511a60e6a128c04d2139055e0ab815b001e0f2c12851b78a4619e28dac9c10a62264a5e2c19d178946ce7c090c4a363458c3708f358e863cd229bc5370919459e1048e9922cd46be2e08d7ca35b06f41859138a13b0e6c1cc8503086a42728d5c143035146a624f87f0a34f0edc367422787ca104a111c223044e0b528d2c2571af9468e12b8d72a28b01443a1874d1c3e1b7c8a251a181d20e628cfc06107760224439848ca2c70fec8b1519d8a9238c2714c2e700a223dc05482151c51466e069818702d93f167d780d51f8946661e183c51261465e24c883c9c8b01040c28e4511a146561f28f8ca2fb45f4243514b8a8e452a14dc3f9053538a608783591c51464e0699191830e040a7e2cfb91f89463e0a38ed08fd31fa41cd51459e620fac0548125228946362dc90969ceb018473a518b86c616a24fac29513e9452e020914aa3130a3c1498206a30f2c1c8c2c1af1ef5460e711857f0cf145fe1fc917ea30305b406d85ee91f70134800802500c623ea8bfc3b7084145f622983a6a2f71d3c7fc4d69830a05e46b446fb8a7e141c2d886fa9dc70a140c28ee29d1b061c746517989de10428bbc1bf1cfd3e6e7cd8562a2eb0fd4395461185ae0832178c61105e145ce72184ba876701841d951718cea162a75bceb71dcd45be29f85b10ab53afe0288ebea2db187c1ad516b892212d28b4ceed0f7945961549164a2cf0cd40b6401d805e00740854e8d81a63a328b2d1052119458e24c900a978b127c857819d009a023c24f8ea901a62f128b0c4351d39457e3b3871d2299457630e861f0d7d456e1f581cca2b3096c45a4f9b80823e6a8abcf43056945561818ea0a2a701048a8c3eb20e9453e20184490886245c2d485a70cf614542f7514d8a7e16cc2af514b87ee1ede13787b7012d4526573816e9fef3fdc20a5147828621525aac18516a945160d781e48e330c0c0bc87191dc5450e37187451e690c6622483189da30aa4768514182e6025289fc3030e311c1e10f881680eb1c1c03a8d9d04b601d46ce86c70e0d44f629f85b11c8d44ee0209056a273063475c472388761c8a89bc38703160792899c35d06661e1a897c18d093e3a2288ec0d108d944460a1844b2239222e0c0888a9f3f0cfc0f240e381c601c2527c39503d600d24fac28f0211274629989d093bf051c0d448a1828e112c24647b584b643ba03ac707017239e403a83e307d20f941f38db12266364a03acc151f3e364c89780410b6e17046d88db3222236ac3da807507361d1c3b488cb1b4a19741e6c2571af101d612a912f0b8236cc281853104ae35e403a86dd0ed2232c32e8da480eb0e1c1c68075024a0f3421a90910da61d0c3a381711c3a) (ReplayFast.packedGroup 6 0x1bc2078eda9d17024c68a819d018602dc05f8da119ae30641f380511c3602a470f8765082a16f4730cf2f1b65386e0498d15035e06d470d45f5a036475214bc2971902024c68a85f50922125c6d48d55124f112c49345f5852e32040618e610ece1d443778da11d16306414b85f49d170a5c64083ed1ff2104c26680b70cee335a730c0931a2a0a5c640804907da0e3c38587451b16066405b8cd700b21cbc05f8c19007a424c0a184351d3a04146aa80c9036a057c124c2490d85386e5838d5495b301d46c5472585ae12322c1cec921210a5e0498d151b161c946d48143052e1b847f98ff5030a35547688d7c852f0a5c6d080931a2a050c3928da91c3e1d3c3dc858313cb02f466b45838a7a0fb426280931a2a3dec71181af036a09a46aa86cd1d520f444b880c51832423c28785830b5a36d2392c2971b42031460c80931a2a112c56c8d551b1601040a180bd19ae299437786e3012e06a48d24297873e13140498d150286362c14b8c19008a1c946d48771089606747c2909d08da3dd2392c0410126345446587670dc61d147fa839922c2355214bc0910e4a362c05c8c1900a6103c1f68075213202e460c8039012634542758da90ee21e2c33282971aaa0cc46be40938126362a418cfa7208d20b678b8e1b14c9202e25291768f1f060483844f5830213ac1f3907087471e3c2d2435d80a60532123d00b03670f6c39a409381263684418891c812720c464082471b52024c6aa81b30433471c82141b3906232041238da9012635540cb849f13ca30641d18cd700a20fac3a1874d1c3e1b7c0549063035e049489c81e506660d74416409393ca30641d18cd700a20fac1238043071a2e6c5cb80cb0126424c40587430e8e049c0948e1f0d821da453280a920be40fc0d9821909e9024e4f28c190746335c06583eb106232041238da9008610d49058daf036a299475f86ef01d21c2c049483193ca30641d18cd700a2091c6d488311aaa032c0b98ff30dc2387c70e88b921be36bc0d784991cfe365c8d88e0b1b4120c61238da9106224ee21a8fb69063091c6d48ef10f9a05fc6be86651275202e8218e8b20c50e8e05e83a30aef02dc64043a39b42091c6d489e518320e8c6d783e7071a202c1e8840b080a450c6da8d970ea21d9c85e90971ff2104c2bb84c70ec61cac3758f34901736844f28c19048e36a41d18daf07ce01d4021838d173201545ce89791aaa05cc24b914120e20c1440586e10dc645ec28181af10621d9c6cb88e70a7a105413485af0ae6199412a87191af925e624f910b1f6e00c406d84491e950e8e03a8da100aa12642048e7b016e207c2298c811b2e450c02983e50ea20e8a40fc3911e5a11841f0854f103d1f864bc80e90fc125e64bc80eb136527964f280b919ad27961238da9017e32040628da113ca355402191511b6619947db8d7d086a40c2705c3eb0086290e04a8a41a40638424f2c0bf190203146d0804302e602e466b80950dc21b8c45c87671b5e3dbc82392031b2d254689d8db2848f25441238daf087630644f28da107ce13ac87f909293cb2ca448ec0c31901091e48e824713c7030c6d04247898a25441238c1892a302fc48ecb29190117d605f8c80848f3b9c3a686df0e86387470f8043071a2e6c5cb80b719ae40dc0288f3107d6417c054812705ce0d6410a86f90e2a06dc24a8177123a091c75b427784ee382a132c2650be924ee12d8db2925702dc66b42e18c1e11442f58e58842f186417082171cc10dfe14782ef05a90dee3568726855f0dfc157837a906b0ffc210482d83b607843c3816a905320a44a8892b09a620b2414c8291276133441a49e193c229044f184d31499278652189e109962792521c4cd099e290a8d7c659235d48760d08f2ea3f7019c89050f184ae43c28a0c03f22811dee200877aa06b16f481a4f0b871e3c2a7b2c50923f517f60698f64854317f415051238392448a794c05d1e512f2e3698bcaa147100485143a9880e0ea23c9c19b0f253d5e0478f5684230a2410844d787e6135a7b3c3db1ecd3de62a38f79237d486e36e87471d560e6a90cc63d07c1485e05e8d72a42b03146b952138dc23fca908c0c31ae5483e1fa8d76a41b0144137905ea41712647f45099a132104a904c14300923a72903c1af02d13ea61f580511f52104a902c0590cfa101c780c5a90b4609a42878f00a2f70fb424b914110161b84266917aa4071b84372874f0e8e19e4291839aa40301047cb51ff87361e0425c51fd8a563a8a8fdc1eb0a2a4782364c4150d923cc20a6c3e5029947e61318572a3ef1fd413c51f58b461fd44b851f3877a172421051f18de21d4c74a4e4b8b2a392a3dbc25b0f6d47be3998d76a3db0fac83a80011fb947ae6c385bb1b1547a641990508eab43143aa85b10a2614fc1f78588a3cf351c6c281b519914036806820aa3cb0bd488450cd80a201cc7bece291e6137d637887530dba1bbc3a29051212237d479844fd80d613f256cc49f0326130a405c03f10151c8e0c1872281c700ec0714aa580ea031a54fc041071a125439586e11261276e3898762936f1264762845b2199072e0e584e4936b050c36749b18942128c1ed84070cfa170c2b985a30ca63df24d7c17b1c9906560ca90b489ff089427f851e85430b7407582a0933b276c4ec869713950c964ce8325136a)) (q (ReplayFast.packedGroup 6 0x387c36e8d770d6635c41f885d716523df240fc6e50e8e331c40f8d750dca1b743708e1f00722d8c5af8b291e6240dc6828e290e66483a40fcfb7086a4242359c3f908c240246a283b7056a00847b78c09198e10840618c710d6635e456d881f093235bc6ba8ff502f61b9436e8d8a8d673dbc604803908c240246a28eb3056a08ac5b28b610aaa1acc84184e309be35d40eb848f126205ec36786e7086a45ca359c5910b961a0435990c69b1700e47788f31086a04943674b9d9c3e1cac054848f203120c602c8e950b6e20c2595cff304960c124f1c44b1ae926be1f89051240a114c1ed8ec48aaf12648d8414d9ae60f9460489af0f5e104c0a6855918e235cc1f2803d00a60e3c4f18d7709de35f42ab87430e9a1d3c36f8b9c8aaf0e641cd843520d619646a28d7900ea155c5a38cc6935f30246b983e5007a014c1cf87670eca1da43a2874f0dba0e647fc8071086a114c09283bf090915660a689af029a35cc1f2803d00a61ebc2ac8d0516561b6c3a88b9d973a01ca595c6e30e8a4504848893b1a8915666b983e50f5e16bc0a6803d16ca2d8459586db0db21b8c3a2874f012e42441cd8ff904aa10d4281855908a635e432f8fc49657014c01e80731ae60f943d78b2b07361d0c3a78b9d8a56423a595c053007a01cc29887ae935f00f402987670ed2470437187450dba341404b839b00e606740a1844b04aa140c1178ef4829b35cc6ba814d18e22cac5948d0507ca35dc3998d45135e05ec5ce414d9ae60f9401e8d7500a60e3c5958d77025a053436d87510ece12be039908f049314ac3d7414d8e161d141cc8ee7086a12bc2598d0503321ccc0a18049020a35140648ecd04921cba096c3e5007a014c113814d0ece1d943b487450e9e1b741cc8ff900e610dc08882e7025a11524f1cd731ee634144f19043086a482a4f1c49907ca014c1c787430e8e1da405b8cc72016101c4f14d5ba37e1d5c37b8f69017a331a132c49f04c9355601e8f1f1169345602c83f11e01335e1f587430e8e387c3a7876919033dec82884cd08251cb63968c199046156a5cdc5f30c4d18f631e8688972f10d40b88ef095b717248bf4a11871a0a12507c43b202d28362e28420941702342058e3e93cb0e3484987430e8e1da44658413082a35dc2788d7d13c627942de8d7893cb19f420390930e8e1da420a85af0e86387c2a585a904d202ac66349e3882a1d3c70f8cc7015602a40d78d7b230615ec6b8872b091e39fa495c68106d6139248ec5eb0bce12aa410c52b141d09961c882648aef15dc4108a0d0a4a2842410c5330a5a2b6a2bbc5350a5214bc505426587f20f82049c1a504c9015602a89e31b1601544958055012602fc60c40938126345402a819907d600f402a90751cc1015602a8daf01262e6c5cb8c811b1601044108da1123a36a42bb8cd713ca365a66bcc81123a36a42bb80551b5e20846d08d8b012634541f287331aaa290466b80b9183239345cec3050dc21b943a786dd1f192e663a7910094830f940208a41126127967b78c191c9a279483f8cd693cb20846d08c81123a36a42bb80551b5e3dbc60c8e4d0dc61d9c7ea877b1b69247602a8daf0126345448e919692a33dec3b78226923b024c2258d1490ef19342b2865f10ed20860498d15104236a402a8daf10cb112c8cb482180aa36bc6c58c81012634542bb88211b2e0edc0a186cf086a3bc2410c82119ae32042bb8d8b0082024c68a80950dc21b943a786dd0e8e0e6c1cc843510ca02ec60c48658a06014c44d80712206149c09282d722f9208602a8daf1b16320441086e50e8e1b841f8838d012634543998d55092a1cac29e895100aa36bc3a7805907f63a546da85c50e692086640857710c9070e0e181c91ec115de02a8daf012634540bd87331aa90eae01c8d5b0cf10a5e2d485a30452147a02ac3ab1b5224746d084eb0aee335c4108d55036a0a5c05f80549043024c68a80d300aa0664024857719ae0eac6d4891d1b4213ac1f380bf183201446c584130ece1da43a28fba852f3ea460c4055875636a414b8d97012634545cc8055173a3204410817b1c3520864f288210ecd279648e8da10756232c6d445778aee279405c8c1893cb362c48e8da1075636a427583e70126345420987670dc61d140a189af1c9a424c6aa8171030a10d40dd8d7d020e0cd4193491d93ca24740628c18923b247401c83f5052e365c1d58da901262e6c5cb8e8b1c3e29946aa8db30dca1b748664db3812634540698039173201545ce8095030a36ca745c039012634545cc8055173a1b8449880951c3735540c280d31b6735f43c9c9610f250eae1d58da1018a30646c58e8b1b6639243a180bd1c3e335c70d86769d170eac6d08e8b07ea2792745c0931a2a0a5c6cb83ab1b420fe41c88b9900aa2e747458447089e3c6c25e83e09d1715540498d15052e365c1d58da1018a30646c5838d1d16320401c819d17322e747db84c31aaa4194332849d1afa46940bc809b0dc220047b285471b690eae14b8d97012634541d58c19027e112c73a83bb15b320ec24643ab881e3a2c64080931a2a00e479a8cd70f1635541d587670dc602540bc8d7d0cca2b621d5c2971b2e3cd466b840507ce0e440498d1500aa10547ea85af0b7a36d42258771028636cc16b854b090e12341d585a30fea425279ace8b1d93) (ReplayFast.packedGroup 6 0x179415c82c504720ee469f88e2942f297c50b8a610ada149452e48e3858a0b0c1408b931646238c5b84d3f883e31c2680cd010bad34160239000914b0a3c14a88a498e302ec5bc86d30aaa173205dc0bb0b8a331a05dcb8d1a0a31c405d85af05720b1411c8b79016e2c8c1f5841518c61d9c2818e2c9a0b030c05d4c71817e02ee6388cc7179602ec5bc8b23161a0fac8948b6898e303142e28b8d161a2bcc45a86e50e8e39245b440bb8b5e31c42e28b8d0a8202ec5798e2b16d131c66388cc78aaa1b4c5bc4c7180ea2da2631c04b2001315e01c81cc9897136c4b84c1f98222f540c08bee9327270c4c985351381302612d8c72980f12947a34b6586c61a325b1c63f1c752d7e6318c8d02ee314256fcdd71a4206046474a59808e296256ec3eb1d7d2b1e0bb8c5e958310041df46c987d61b2255ec0751b0d0f761ee83d7006929fe24f849b01b9296611a89ba93b31c7c06e842b0905266e4cd817b02ee31724cdccad02e634fa403c42b08a120164028807006926661e790ca8347068c1ab4995932a266c297899893a7276429889d2931b147c7f04979931a26fa3c8c79112f129060f585ee942705fc6864a03980e2f7c0bc8c1e940305340c2817d18bd25d64ba8d7693cb35f46bb84ef1ae51c6612b871893c701ac20190e6937707a410547e387ae130a22bc7e31376115c0c08d5893771f8c4dd49d7860629fa3dbc3f70a7e1eda099c4d30265267e1818257133d2756171851c932f275c4ea89970a5226624eac53513a9275e4cd89d90a56275a4e3c56b0a19263e1d7844091430e4428f47918f222b1c2978ac49043140c45088208fc7263c3f18c4b02fa315a3f1c1750fc5263e0bf8456931b264c29989c292f32b0455e8529157d2286299852f10b5208642f896f0a62257a2bbc57714262b7c4108adc903f207c4508a050a4e2b12450cabf103f207c450852b15792286500881f8a4614c450147cb8f96207c4e384d3139d207e26784cd13911f2e4c7898d0996264207ecd890b663602078c0fd01e11cc601e83f51eaa2ca404a86e50dba1b8470f907c8d6706042cd468f8f5e3e9c828467182f629022acc49109d6283a1a5c55307c105360a68671029a48540a6868f1ae20d2c6ba8559198e3dbc6bb84eb0f9635bc1a58d750d1e35c40a68ff51ff635145748d048d1f0534359814d242a0fc46b780410d1e1b8437286e30e9e1d1c3b386790736148c20a468f9ade0d2c6ba8b291a0a01040a68ff51a8a47bc876864199ae19022acc0b9029b35bc3988c710ab235cc604868f1c9a1b8c3b380c7069635d40a68d71119635dc3bd8fd51af51a3e3988559018e31c41a58d7502e205ec0c08d451a0a06ec77b8327028612a436683128ab335bc604873118e200e41a58d75017a331c5af8d45103e3fec45a8d0504aa1a3c6b8855921e11a3e39981430d9a1a3a398d2111ade302401e834b1aea02dc66383eb00a241d44f28d790876098c68280490332027a1a5c34b1add19c605f8c7086970d2c63880bf0ce235cc52c834b18e2302401e80b7198e0144398920b20d635dc6a2883d91a62992398cc09069631c405b8cc700a20684338814d1ae200f46b98a59071a2d945b0843521261d0c3a391451c3e1da40ed905f0152104c20a82690b5e3a0c6bb84c909de1cac6be857b229e35ea338c34b018631c21a5c34b0e6219c46b7473181222d945b08d73018e02346b7814d154a29646b88731080a34144498d7712f235140b9907109de19646be46719812024405e8670869703146b780411ae629644f18d710696341441e88a093c735bc6b98f6f1aee296402080b913c6331a398c40507220e345b28b610f1635145b18d77092e356c32c8d7d0e6235ec32f8f6509391cc6033840509de19d48c685b90e623c8426b4d5b811a282c32c83e11af635f429e85b909de3e8a5b1c4050722023424c8e7b0cbe0f842338f1a94b3103c1f483e507ce0fac6bd8d711aee331c1c8808d0fae01d21a5cd6f0172331c8948d79069621946bb49e38696228683a8d7886970d2c6b883bb07d6052c05f88a118e201044f1848d086a0e643a38769235e10524f1c0411a0a19646be82d70b8213bc5378e7d01d62602450c3bb1cea228432c883a869702fc638883d1a0a028c1a5483d9ade0e7c7c88b6516c22ca46ba883d02e6351424f91430cb2197c32687671afa21d420a822709de16e46bb8f371af520f670586b2869703146b98d45069610d4778817b13c50d2e09f80451a8a0d2c6ba817b14821ace05c8cc686970e7c7c88041071a2d945b0883d033a42747da919707a20f741eb848f020e041432f865906963c3c6bb802f1afa13bc11387db0ece09543a2872f0736140c11f82410ae6140441f8a588ab31ccc6bb8559181203148768d73086a335c84845598e6635dc2ac86b307a2106c7548df5035e19da359cd5b1af617142a585730e6a3c32347cd7707f20edc8798a0d15b635ec6be868f0cea13b455d467198e219c440f8b631a8919c6638803d012e09547f98171198e1acc6bb86710db21d0c798903707320e6c092822f086a03a42818ef51a0919c61fa803d012e0e340288e1f14ca19dc0558d45035e19c4064823b0d811ace66385570d652d8e66386e11c3e29946bb91630d671acc6b84b5f8072331c5b18b5f126205ec37086e51172))) (q (q (ReplayFast.packedGroup 6 0xf8469d83fd077d13ee31a861f009a012c00d890b0e4e3f2434887610cb619648a484fb035a1dce22b89968c2b187c5b18b8915820f821bdc5390c2a18d430f81ff0a12159c304856b06f6429230ac6350a12159c30487730d0e19f429c86148ee7159c0ff85090c1215ac3b98a0712171ab414f82bb04fd1dce30f801f003217941bb8b6307c10dee31a877306f61c9c34884fb140d1dce026804b003e006433787730cb619643568a070b3a0f8425381ad08ae264a3b9c6350c2a0b2415d851f053e281a36bc2c90a3e1fd2337c019002e100c1d7842d1e5918567ed801f0032187c3458b631fad184e31186391701181672e8edd041917564bd85310a56260c22089848a3b2acc2208ab489f70b2433f851c86fb0544485852f121d0dd631a86010d5a19a21a8cdb3158e31e21a7c63b0cdd0ce6301850c8397129420481ca866f1aec43042dd85ae29d419b835106722abc302847115762ac426682dd069e0dd439e86d70eee1dcc14e434f86360cac18e89c5150a13048e5433985ae0a8453a4337821e044c4c4847915610c56567831514ea13ec3d882b3152e2aec35282e50baa0cdc51e8339142a27ba19bcabb152e2b3c18a8a7509f61ec415986a505ca0df41a7834d066d175655d8a97159e0c5453a84fb0f620acc35282ae89f72a5c55d86a505ca28645578b9b1312189c2f98ac309f607f450444fb85ca189c2f98ac30baa184c14786150a6a14b45668ac90c42392c27d8a631696080c0888a3d1562109c11e8b0d0bdd2e6e54b82e515761a9450c8aaf01fe2e6c5048e61147a14cc56185350a5a2b3456483351c962a1411e8a6297372a5c17286a503fa2e6c5614315959e2a5c55d83150d4a422c3d882b3055d0c5635282e506360cac18e89c5150a0c544f7908b0f620acc50a4e6589823992730c53304062b0a586c63b15090ce618f832d150a27140b0c16106ce0ce219bca85066e298a2e9c113099a1a9458682e50e7a1eb43bb85d29c7f416404c47cb83c2076c3e545d388aa174c3134779817e304222cc61b056e1de422c4cff805200640814c6999fe05cc63440b39e9a02ca19dd0cf04cd0bb6176833b071538b62d182290b512ad655b89ff0a562ad249fc4ff0a3e0e5401a444f832646a2223c447089e24fa3c6c3fb07f237120d1c1a30f190c262428309091538ae31191069c43071c0f2401d855200746cb4e1b8776145485d4e0b8b7201523f0c0df086a1f84303848c82e705fc0b9814c8cc7198c221865082e705cc6d980910cca354412d902e9beb188c31083ac9b6b199432e85ca9b6705cc0c08d4c9b5f0be417d848a9b53159c1f049f593ea427477e41a5834a42d26d0c2ed05ea08326cbc26123c5362e323865310e935ee327866110e935d677787429ae318341564d5b892a10ec8038ee6917b18dc45e4d598ae6140c8ff4d45946629bc1948a8e9a7f1dfc25c4d01892245d2396c38d0e59331e27584911f45238e2a091748ffb00f4381c05323fa01ca37ac4eb09221c0a378c4070e8606cc3fe45899dae1bd43cf86f1007201442a3826f07ee238c90d858898e31d3c8ca4c639ef61dbc2d24b97a04e29925c9ca65036a125c065815982b21bba3fed00b0e851c263fe870916012e362f780db22912e261fd84a107c12e0621690a496f32de44ee869f13992de634c86a5139d2d860208b6096e300f47569036876301ac28c83b08823247c2084b618e6a40825a8c2570399157e2a082590abd1efe02987bf00e52cb6278906c9647175c1248ea291bf101c2e188de92fb16f44be8e48961b0b947f2486185ee21a2158c36312e10a86150886105612bce1a3873e8c0f181c78941218242414a19cc3391ccd2bae2ba86930b6a19d43938acc957f0fac1f48c468ec7151c1f7876294c3124427587a094bf388433b4a5d9c3e299250bc67d11b517b678587508a7314e45bc86d30aaa0ae416285ed0472285c12a85bd15e63f7c5b445ed8a722de436985bd16d2011c2aa80bb0bda177c283850d1f0e256c0a88abf00fe223229cc539018a2bca29cc0bb0a7245fc5b8453980de14e45c68aeb161a297c5c08b6916522cb40268a5c94bf2da40378539171a2bac586803d017a20943328b2316a22d842ab825702f22e2484380968a73297c0268b2d0a722c345b4803d14c22e044128b5102e63d4a530ca5f009a2cb429c8b0d16522da252fc55500de0ee252ecb8116d20a3c14a8b29165a050c89e8b97021114e62aa806f00960ee616282b904723e1a060c5bf00a902ee05d825514ba0b1415c828f018208e42b58208818329742aa86d316f217142f280c1017609545b480410b5e011c1dc91891d2e297c11785030a71297606091cd0175030606080bb04aa0b1415c8b0d142e02fc11c40c1998e2c340608aea942f17b42ef828f0a1a0822471c03d1dae1bbc37887450dba29741cd48c58812071c462484d871e0fbc7bc4755909a22d205dcc71017a02ea140c0391a02025a05dc0bb11c62e4c591875515e60a0450b90c1161929762939036942f140c631428196461d54579805101762e4c1408b8d0a7e0fdc2d78a5d01563e7437747558176297405d8281164631c45c98b8d0bca0ee43aa8b70850302ec16282c3050231c42ef82b90b9217944348a5d083e285a52fcb930a262dc252ecb9304de2c8a471cc710176) (ReplayFast.packedGroup 6 0xa0c16d8c331bf60a646f342db906a10844aa83e305b62fb461691b318750b6e55a80a5087e0e741d7874308a2109c70f874f05b637bc67385ff0ced0b6e8df8ff919ea380c26686768507347c6998bf7084245fc1fe839b1a56471469e41df84ee0134023856b03be0a0c24882db1a3a2fc4210917f097a0ff41f18d1b1a4a0e3c8df85130ea22b1456485790e5d0b6e0ef8283015e09dc102804d008e07fc01b85710c1215ac28182db106a10848bf84bd07fa281c19b839b156a02943a184391c3e1d3c1d78451084e17fc25d8bf317ce43145fe44bb8cee12ea2ffc4cd099e2ac225dccb9237e32fa16dc04d006e140c1cd87430e9a387c36f82db142234da16dc04d008e2fd459f8277003e00dc00c80170ace15ac16d83e11c5a168c309898e85b72d0459e83e30816433465d428384ee01340238037002e159c2b5850305060b6c59f8bf51a6a0e6c15a83770e8634a43a791bf1a6e10f620385a285b710848bf895507fa34b45fc8d41053347141cd42839a3a255469041df815e09dc02680470096007c00c80170ace18242b581df08a210a421383e105060a6416d883512aa0ff43c68adf191e309c670829d1bc10b6e6e78c8b1846100420484070302370466e8dd3053b144c1d542998a062c043a1874f05320a7420382da853b140c58087430e9e0a748378409186a38048df8de8853b140c14e82b505b73cac651429d8a06103427181af13422ca40df8c66853320d48bf895507fa2ca464d8cb1218a310a141c5670c12077c21a8277040a07fc02580370ae215ac2818491050612f45038ab50c4a11fc19b84ed014a0a6458082d90e9617fc073897b130e14ac4c24299853231cc0c084ba85331e0c3c285ff0dd60a647fd8c830cb63252141c491086a0a0c276829d0cb635cc0c182d91916256425d42d9a00e2c0214ecdd5194e2c040c09006850727fc5378ab7157614d455c847f066e26045478d4501ce1a746b98d590cb637520efc277040a07fc2b886090ad60a0c25e8ab5075e10f425981df014b0a745398a39140a2b3454982db0d3e029214ec2d90a5628dc5388ac915220b6c14e42d993e627e44fd8a0905b20a7635380a586520d4c052829c875f2aa44fe852b15550a0e13b820503fe15c42b58709087614e44fe8aab154e2abc141852b0d362aa41d784230cb61aec30a8d72875f18740258503075e42943238f2b194d1c260ff804b0c1215ac645818103be1c221d7c0170036117421983d1075d077e19b848d03be264a384c0471846012c6458bb1175e007c00c8567113235cc32d864f214a1c2424290c3090522660238c2317622ebc0578205009a012c00f8019003614242b385710c120c6c6a28899214a191c31d8dd5064a13b40d68dcf037e452244cc31b19161c2421984a7035a260a384c453085a11741f08dc107c63fe41e487508c2b28c4536832915190dde310801f003214242b3837707c218dc2eac4a12149147625190a4850727f45558535155902be2b5828303fe02bc50386210c9a142429c831911323bca25ec42107f20ff485c437ba14a0c6457842fd88ba429216ec6150e12293434a8a4a815f0dec141864d0cb209dc026804703fe012c00f80370032006c28485670c1215ac281861d053e0ae415e82fd1de612748528319090a0f84578845d0a3e199432c864d053e0af415d84bd07fa0f8c05789c51f6e33246c28d07181604364168d46815f196414f82bd0a3a0bf4242845302e2218418280af03a631ec4f685d5021a1a6c2c08cb4821b2a5c16e89ee815f02bc0868aeb0b6a3cec64d410d9892327c0869050897b0f8c0b8840d0a3a0d6c13481d31f6e0c4c25e8d7313120c146338ca313ce31024c4ccdd1b9e279c6ae44bd897a262427783c1191d262664a8c2b0b36372a25ec39b0e86387c18286c50b82262464f437b8506007c00c856706f60f8429c84bd0a121824309849d0c3a120a1bdc56b050619340ff85090816101485c853906f60c6450ac61d140d0dee2058405217215ac141883508120f4432c81ff0096281c14f82bd098614740b8837b142a329c64f90d31969285650a8ca3193632c42e08f3a942b2bac2778ca4938b324c64a8aeb191d0dee41a804721c60f041bd8c2b1b96166c6ea43c19b9e309c2cd8dc486f72bac2778dd28507011c00f80190a12159c304853905060ffc1f0849d1d2202f41df4283803615ac30485710ace006400f804b008e081429c83c10cb2199413b8509138a0f44309849d097a0b3416890390506121c0f1814d06f601524e2c4fb07c102be5f18cb1193a311c02890510eae1bdc05781b51f6e31b24c4ccb3189241240da8fb718dd260e73483248e131a6c3508a548c2b2944529869714910dee54e837b04ae30f463f826f14b60ca452b44fb8836031a1ffc3ff080a0efa1e0c64d0a12182430e847b214a127423a843286f7294451786a5149109de29c837b0c6a187c102804d008e07fc025801f006e006400b85090ace15c4304856b0a06429430a84fb0d220f442478613094e10a41e089710fea0b241b782770e121102487c04b18e51d860258c788e13011c02583b7018d0f0632d86590d6206b422b8cf9064a35dc1208d171aae36e46418c1b105a298490b8cd88483115c1c68305190e318462783c11ab21c2475b89a1087609042668a3e8d23)) (q (ReplayFast.packedGroup 6 0xa0c5948503060a02bc29c828302ba196c026804b003605c40c28457166a2d3c799428382ba191c32d80af009a012c00d850305062d145a18d1f214a10f4182428382ba196c05280af009a011c025801f0032159c2b8828317662ed46dc817f05320ffc1f08b4f1cd206b44cf8d5e853302bc0ae865b050636e40bf8bb30c8e2ed48528047014a012c00f80190ace031c27d8b89045a375a141c503060a02bc29c815d0c8e196c026804b003605fc5d4843d214908b600c8567003e0f840ae86470cb602bc13b8205009a012c2b890a5094e10b473481ad0f960c920aec0af003e00640ae80a50836140c2b382830a720f841168305009a0a641bb8b85169d0dde0b98d0c853300642b3801f014a106c1f08503060a14e4026818102f60a645a78cf685330604598428382ba01541168283014a02bc026801f006e00642b3841b07c20ddc2478bb5087e0a621bbc01f0032159c1f083770a722d3a1bbc04d015e08b425e801f0032159c1f0848f02ba015414180371b060a663d084ed1b090a0e057804d03fe007c00c85670ad60fec1f084a5050612f414c853903bd0a66310861d2232074c4cb42838032159c00f83fb07c212940268047006e005c281853907360c141bb83af03be184c3a18173076a1d3c5768b3b237e2d32116c15d015e0134025801f0032159c2818539045a0fec0ef83e122322c6c5828b15094a06bc4d08b08845b243c0578761006e140c7c0815d04ee0134023804b0ace15ac1168bd122fe0f041e48c52845b01540258037087631ec24884ed1d95077e00f80190ace0a620aec0af009a012c01b85ff02ba077c6ea8ddd050632520efc5ff009602bc0268037045a373c6458dcd09da077a116c5ff0a7202bc2e0822d0ece12d45968dd6896b0f9c8bc422d8ad6012c0268205015e02941168277008e007c00c85670dc61dfc2cc84ef15ae12d433a8bb5184a376c7268691169e12f22cccadf1c9a309a25ac0a5015e0134023801f0032159c4688675097a06040c2843f1a4a345c348864f15c908b66288c8f191a124427790a114f21d9c3bf8d3f01da12d20aec5ff015e013402580370a060e6c3a387690b3205741168ca31942315424884ed08763b2a116cb2d19520f9c116415d9966329c62e815d195916662818037015e0e6c3a686eb0bfe01342cc86151b323fec337cd3909da34d230ac39b0e8e1da430a8f2b165a232c6a1461580aa13bc6d145ff808e029429c83bf002e10042308377076916662818539009a0c142cc81811a16140c01b839b0e8e1da402680ef165a232c68983af1a8516662818037015e36643f485798b82015225ecdb3097912ee1db84ba897b166468f44bb8782146a21fcbb503022cda21ec17108ae129c79943c9a37e316a0efcdcd1a3a077c6e743c187fa0d7671684410b450b6e08982a08507378c1418d2685332e241fd86372149077e24881810f41057621d849109d63b2a052c1df008e1554369815d075e0294026804b006e140c14c82db07361d1c3b488cb17f23cac5f042998aaa077c369815d05320ebc05280af040a013402381ff009600dc2b583c90782323c6288c89092213ac465835d14de1d9c0738d3e8783103c1e084eb07ce232c55a878f0eca143c8988d1a87832b7c1e043e38c42285214cc0190ace15ac69d903b05310f262aa86d3075e013401b850307361d0c3a687470e9e1b7c3b488cb07da0f247958d2d16920a621e4c3af00962c7c14c8c9a875f09dc2b3856b06ee10f20aec1df014a01340258037002e15ac281815d075e0f241cd87430e9a1d1c3a786df0ed2232c1f18cb1056a32741f6c7fd0f5d0f8e4658f2b1646350415a8d2e8793324c69286b30302372453082b51bc10ebe2db8fd101de425c55b876709d61b8c1d78ffb191e0ad464443af9a420ad468d42db97b22fc46138283830229820aec1df014a0134023804b006e140c0ae80ef1faa2f645f883c90ecd05765f18c291e562ff2052c1df015e0134023804b006e005c2b58503014a057415a8e2705061b146c142838b8216dc69e8ddb19563814182865b02fe36fa0aec50302ba42e414182db1be203bc6e142db85b6144c69e8ddb195647041cd84150e9a14ac36f8e3285b72b1475185b70ea23dfc6ed4283985a434c61d40a58aaa077c36980af04ee0814026804703fe012c01b801b0a12159c2b886090ad6140c052850f0c420ddc14c851f1c5a0f442058d8307361d0c3a68e1f0e9e1bac16d8ea3193234ac6f78ce71c9a19dc0b892071b65029650385a306b6189419b83e3080e100c2058269156a02941418c8d184a347c6e18cdf20ba166c47b80e701d21d6c37742838d8a0e6c3a1874d1c3e1d3c36f828305b72fb46168cd718710a0e3fe88f719cd077e0578277008e00dc2b3856b0a06077c14182db0b460d6c1f1840b07fa09a46768dcd18660e6c3e288f685b70a0c0ef80af008e00dc2b585030a1e188425e8bc91b9a30cc1bb839b1bf21d0c3a782991bce0fb484742998032159c3378d3b0c724292141c1df015e09dc102804d008e07fc00f80370032005c2b385710ad6140c141917f056a37346198dfb1bf20e341cd83f30e861d1c70f8ed70a8e33b43ac84051eb10a0e30485032172281c19b82831b9a30946ed8dc3106a25548df851319be375c3ab8ac9156a1bdc26786768507) (q (ReplayFast.packedGroup 6 0x1cee11e8033003e1cec3088819872a0ce23fbc7f70d4e1a744a9473b9d2608bc39d480d80aa0d1c306880d1005184e40786131295203e35386a512dd200e40189530d32253a401c6a50d3e25da39dc33b00aa20ec39d47f792e61a7c4a5473b90b61a9c42746b38d2e23d219dc78500661acc00f833b068e0d24107433b8d66097411e805511c20cec476869b0d4223d41ba88f0867709744728033003e0cec478883b0c210cee12e80550d2e23d419d852511d11ace11e834b872a0d2a348c78504ba08f402a8033003e1a442ec83470692081c10786090e76436433386b311d91a463c2825d047a0154019801f0fee17641a38349041e182439d86910ccd1fde3c2823d0bb20d1c1a48033003e180410787d1872a14323c2c25d047a015440187850fa22064407869f1036180431a86668fa3097440187d100a91e1612e880300aa1e1440c87d18d4a203a3c2c25d100608f402a83950726187440786a70d3e205440d80bb0ca20dd23c1c69712dd1d86019801f0fa1180e1af918a867f043c150433b872a0e443b0425d847a0e4419f825d23d60cec3018783017e1e123c1c33f04ba08f41334603872a0e4419f825d0dda147c11e91eb067625940628e551122159c4ad860310c1097619f823d0f06361c40e85d1018621c412e8c728f0b0efc4864783867e08f400f91eb03c2220404f8c731b0e097612e8d6e887b208421e433f83c2076c0f1833f047a007c04f87850f061fdc3c6cc091b0d1e0e00f809f00620f5c0b48783097b12f45af4785803e00c44244783803e0f5c1ca80330986396419e820e8daf182c228462b86de09fa2ffcd8904de332217bc6d3175d08f611e82f70bfe15bc2b5862b072a00cc00f839112d20d04105462b85ee15ac2b780bb047a0f641ca8033003e00b41e7862b0a661b5c30f863519f635ec39f820e8ec3164428d46d78176015436b86990d2e10fc4a283950722188428f8d7b0ddb0af472946d7872a0e444b5834110c510fe1ca8391087e23a2315c56b017601541ca839112ae188428d851f0b2235ec15e82c912c60e2c34c88e48c2b02e466445ff85ee00cc00f84fb8ade15ac41d820a85ef01541ec8395079e0e443b082f70b6a2da46c484fb053e0af4315851f10ea18d42d144fb80aa0bdc5b48761047a0e541c884fb0c2a35ec37685fb068220842ff88e48bf725a4297895689f7015417b85b51b121b5c3b0823d072a0e442fd82bd05ea147c27d89688daf0f641ca83cf07221b5a2fdcb690bf50bde02a8761047a0e541c889650682147c16282bd05920a7c41085ff0bf623b211ec78510de0bdc43380550f0a1d8443782f70ace143c1ec83cf047a14a45b4878d11e21fd417a85fb9af60e2a11ec0550f0a1d8443782f70ace15544ad88ed05ea243411e82c50da617ec5d7476187b20f3c81c8782847b15c444086091af621d48f2863b112e08f446745678ace1d844b742f7853e20ec17b88ed0a56210a437c78510de0b5c41d8ba711222264295857110a52266448857112b52246291852710b521be3c285ff10cf1494291896e8bff0dcc02a8867072625bc4af861516d22db42ff486780aa1a8c352894a90ab187c31a88748f0b15ac3f4883b0f0a20d620f87c48f0b1e1448247e98ade15ac019801f04151f2e0cf914c8f8b0e4404383be8f1f0e445d6851317751e361c88d890a2635fa3c2c52512211e0e1c883950a362eb45dd85130b6a2592102c033003e08123b0c52d10b51d6e15c85df10d11c264888535108d1bb61ec8395005a0f3c67d86350fb91ace31a86148d2318d430a89730d3225ba30ac6150d3a1a8c4bb461591ea1a5447846138d46253a2ffc6352149055e18181568b3300e437645678a5214ac42f44fb8a6a215a25dc52311d110fe1a08842887b256c429853512bd106e20d886f0646228a20dc31f063a219a1ffc621059a0b4430f889087933d541d5852706090f061f8804114850ebe21d904086ef05d46ad434b8c121432197c409011a128c1a5420183e6080401a4299811e127c7964283831609de0df8fec8483057479e422d809a0aa4130819b10a9081686c8fee83ff050c225819d13e9077e01e8b5882bb0a5406d90a481af0af41568af6815f06e406b40a583be07840ae81df0d7608b432d80af009a07fc025856b014a188458d8b051626060c4cb40a582ba077c35d856b0ace02bc05285390032007c141841b07c2196c13b804d03fe012c2848b4f08ae0a620efc5030ad615c42b380af014a08b429c8019003e0a0c20d83e10c26123c0ae86470cb60814026804b006e457485281df169e10a40d68e69064a09046414283814a011c025801f0032159c14183e107fe13ea141c283008e02941df853902ba191c00b83d10c260ed431090a508520dda141c5ff014a140c2b585710ace02bc116853902ba191c32d8277040a0134025803700361afc8ae847b08ea4294219848f169e115c0d68e6905060c94120c2411aed0a0e6458c8f191a320c275832f134508b600c8567003e011c052822d07fe0f84247828302ba191c32d80af040a01340258037003615c405e83bf0a7217fc74890a50c262d3c214843d035a39a43d08377064a35cc2758d7686ef1aec0f18486853312ec4cb422d85320a0c0ae865b014a011c02580c709f605340c2853916da077c1168d848533) (ReplayFast.packedGroup 6 0x13941a780550c020b9439d860b07260e44243846d057e0b2c1c586610ba1046607d87c50ec2046435e80fb02d2133404281e500ea02ec1eb839507260f3c0188339058e192c16688b303a205b419a8845116d0ce608c80fb02d2177c3e28033003e241a0b4c7c50fd104661a783d907ae0f3c08c83390aaa191c32d865302d20acc0ed84e50a72362c311862120720abc4ba8bcd103620542be881282d3007c30e837902661b4c89e8845167e2f2422b843b101104661eb8031023205b40b4863b03b60de4159433981f60d3c55284cf010e0e5428d850d10ae22442b3833910a5143607d8aa5010e02141a7851b01f60e5400f83930062216c30e860108f6143408287df08ae141c5e5864a899f021c40a87f30a3614ac40944cd87220efa20dc609072a00cc00f850d0cb615c478a43798c3a180443a4353883622fc435889e86430d4c3fd8321113d0d4e195831d0ffd0d3e30f863501f61f1418d82050ec221d21a1c56f0ba1081600f802d004e00c41c882c5017624fc102431b8c021ab434842d38f822e9a163c39507260b1c169864a85d718242ef42e58f0625dc2c089728567184c35f8054855f05844a984cd106d05860b0882f099620aa0b0c4cf09a624b2099c395072623c208bc34320ed03fe304885481f70abc05d852901f622b429482af01f6236448089110d4a1abc02a40fb817623644808395122a1a7c1a980550b0a244417280fb01fe1f64246860b06f21cf471587ad1b160bac2f9850d120903fe480891501fe23e423988fd0ba6075c41340ff85ca1a7c50c87b105663f9a07dc901122a161448882e50d3e02ec1eb8393079e0e4431880fb11f228643d48e6d01fe1aa4453831d118605842728827022e04cc47e40ff86360f5c019801f004e00c440284c306560cb419088a710e2230c306856f069d03ee18d8033003e009c01880fb01fe201419588a68c630e54019801f0726009c018848d0c1638ac2f7863b11860c7419088a70fee20122c2c69f0d720152157c9010a52236448686a700aa161435f8601122a0d4c8ae83cf08420e541c985391b16192c2f786310c76230c40c8905055e210c29888468b0b14e429488d91202243435380550d5a24442c288548a53240429481e30e12243429c88fa8e1302ec42a860b0c021232294c901122a14a435e80550d2e0cdc4884529922a2404486869b00aa1aec384890d0d36015435d852891f71ac442a80550c021a844884843863a0c7c45381f710e114a64888395072214a41a089088bbf0e544e34585872a0e442ef860910861612478c28f11c318342f7486b865221aa45bc61d23711ce631a86011db10abe6b982af1af21ce42d990e491430c0c6a5488991aa0c7c444434d86a60d3446a47f782022282309c61311c223c435088ec861b0c343fb88e0908b007c1c98031108a11423c1c7830d361a544a747838f06252a456c60110a903ee07d860b1141228e1918d7691430e4c26084508b0b0e541c9885b087a188428d86091d0d160634a86a112a5146e1ca8391109e146a2bfc5810afe25ca2c0c5810b0a259244cc2570299225616882c51b1514b64af852d12ad047e26284cb023e24ca42fc85f0a4a214a445c07519a9221603a8c7290df16cc63f45f780823d720eac5f703a9219e3a7908e90b7159c42b89650a6a25a2102c2050ace215a427c3d9003e00b401383cf00620e44716893f0b45210e1a08842909314a444245fb8bf625bc421c5fb12ca14944ad45fb8bf6148c294895e90430e54450480f80ea03f46c3480d84de3332313c3771a950b7e15f908883ab0b7c0ea908a823f0e4c1c8811f08d90bae1758626899b133449e457f8afe25aa401c57d11291f7e4ad852b12ad081610285670a6a25921e9c49b07a51e761ed8fc08f0b0e4c5c44763871e1d8a37ec04107351ace2018e1a8d470ff450643378c020cda1d8c4030761199e1b1910c8ca3019c85145e987e248121e9c5e907a515b601f888a88ff019447d443f87ca3842007c179001d0cee4128bc484bb095c37e423d872a0e441a04205872a0e442b3851f12d103b6102856d1031039e21f86a301da097411e80550066007c073830d1d262064106430d8fee23d434d88ec81cf0c34359843f0d4603b430e833b02e2097402a83d7072a0e4c26188e1115a11fc3fb832b0fbe02ec0738650861b03b430086b3067605c411e83d9079e1764333830d0f0a341a359c43f01da0cec0b8801f006243dc08546a381da1804348c75b10a910fe16b80ed887e0cec076869100a903b621f879d0d4603b4147860d10a910fe12e88f10f3a14e442a860911ca14cc292843e8d470cec0b8801f00621a8c359479d80aa097439dc8030f391a8e12e8055051e183442a86a3051e183442a88028d67042c225833b02e2007c018810b0c16097411e80550cce18d440186a38d662382076c055072a0e4c35286990d4603b430584511006252c30f863501760c62076c33b047a1cec2ec8d0701da0cec0b883d700621e140b6895d0e091e166c181771a8d1cee19d81710fc503b649480ed117519463288d168d2305c41eb801f0062200c4a7861f0c6a203c05d88750c161834261810b124a22dc25980ed1a3d0cee11e834b067600cc00f820f0d221e1411e83d709820d247f4826686771cec19d8785047a20323e0c3950f81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe520d8c3e502fa016418183930362068c24a838f0f5e1a3c01987670a221c2c39790b10a92000c7188ff6872b170c2f441a3836a068a1c9cebd1d410c5e32283168723004c79343798e261d8a1bac05309321cdc76281af08a602a44198ff886e718848b6435382ea2e4a1a7c7650ed21d3c36e8702869b0d8c3588fda86971d0c3a687470e9e1b7c3b483ec868719f41ae432787be26da190c1b709261c543bb84548637232c2758796861b126476242eb8cb20152172c05307ca0e3c3d785870d8a1d9c11785031f790ace0c284b8855f177425542918c8e3ba2146c48d040a122a145c1eb041d0a2637187671fa909260c38326847b0a2c14686c0845708842204225836a0fd40bd8f38842f10b42178f2d13a90816307893482c309bc6d641339b0a047e03a8cd08233007c1b487d70e0903ee00f8225045600d2073c6ad04fd02d600f897124321a32019c3e5023e1eba018d0230882281a016c2490cf1009e5238a450a4e27da00fc031004e039c00f86ad0d761ae405a88ed11ca146c25d401f86e600c407d802701ce1ab435c80b50a36213c00f80331771007e1b9801f004e039c01883430c3a0e541c98d8b0c9600b40fb814d20ee0c82016c031004e039c35686b90a360dcc05a802c803f02d4018802701ce18741ca83930232192c01380e700621ae41ec80b50ae61ab407d851b109e007c6f28033805a08140438706803f00c401380e70d5a1ae428d80b501f600cc00f820b010e1c1c157888110fa148c43c4119803e3a5a05ac0310c020d0c30e802701ce1f4432382890ae204cc1a94031816a00c410b8289023223a40b0828f052222c418e88cc82c3085c08c89450062009c073865307ae0f3c6c588550c4622cc4b5893309962eda08cc031004e039c44a8820816b00c401380e707221af444a80b5047a110421e40b5804e039c358821712d600c408c802707ae0f3c31188b3176e076c0b04031804e00c407d841f0b5e085c1c882b31afe36041f28fcb082a302c3b2874f0cf20e946648001016a3e5c63942b381f620d4019801f04aa0acc10542af87b20f3c2d18027040a0aba163c10b08fa040a10bc21705d60b1a10bc2c7042e0b9444081fb0acd0b9616382170ace07ec42442d380721efa10bc217058f143c07d85fb099e20d442f42b381f620d416942af84b236ea144c02701ce196c5cf8ba11b15085e12a834b05d6009c07383d9072a0e4c1e785670c12196c0fe82172072213c6c586b11cee0d4c5cf4217804e039c44a80fb0f1e362c15c8116840b15fc44b857f100622720d1c4eb12a105a61f28227023f3e9c1d2402d805a22444b2853110ad03fe01e86c881db232c5088764813b087c2d3402d8fbe214a013c02d004e03ec20f809d00630d2c1ca83910bf60d0421e402d866e0c6c0168055061a009c20f80fa805b00c430e802c80630d0c300809d004e103c1e7837500621a4c35c84210fa211ec23a84810a36053407688f511aa24f44b587ed069a0c744448289022222ec0fb821710c503b6427851b01da03fc4a08523128903fe1eb83cf09be047c15784cb01fe148c497411f9b5a15f446681a309ed03b630b894b119e256c49087e7126e259414486330bf213e408884cb0ee900c604e805506ea0c3474980ed006200cc00f820c806302742ec801f0062444430340ff823e251204ec09d063605a402a809d0c3e009c07d841f0c260d8c29c80ff1af6232421e4169813a187c08cc5391b15027604e8647023214e41bc4119804e02742e48895079e108428d81691b160ae408c41698a360f3c21082c10233216c08bc087047102760138055013a03ec20f82e4813b01540138033003e0f3c04e84fb0841027620f8204804f00cc00f834f058e009c02a873b061a3a4c0768610804f0b1c08c834f01f6009c159915d02d213341a181170aaa19643238d8b02661b4c6b98bc906a611ec8e7809d167e2ca458c4117869e0b1c01382b301f613340438601023200cc00f87d1041a045c1054343852218ec1bc4169858e009c8ae802d872a0e4c29c864a804f046407d8033003e1f14175900d01f60e441df8119069e0f5c1e7802703a61392013c0fb02d201d41a7801f072600b4013803107220d0c20d846d05960b3c49f85cd04f22662267c52d0a66149c4b4441b82320d3c0e982ae868703ec0b486b91aee03ec04282eb058e046400f8393005a009c01883910686121c23682cf127e01d41a783d9079e106c13485ad0b99106e07d87c50b5e0464019801f041605c412a809d0836328c3638dfe88370e4420d8041087e456c674441b995e47b462143438c161fdc732863b20ee0d4a163c1e10231081619b830c82330e4407d8e5f01f604643f1847b02320b1c07d834f040a0d0c02a865d01f60d3c1a18055010e1f8c3058033003e00c479f84cf0582106c6b8820c86870d0c39d44cf87b20e5401683cf19f621d43248055103a0b92102c08704090d0e34982e5017620741ec8395005a0f3c67d866506730b04166838a858f133407d4119869e03ec08c8055058e078c240873a858f03ec1c883bf01f60d3c08c82c70672079402a8033003e021c19b82e50bbe0d0c105433980aa0f5c1e780310722076c186873b017621a41bc8475077e0afc15d863b09be02e40b681d0858f0d3c08c805507ae0f3c300873b03b6) (ReplayFast.packedGroup 6 0xc823b0c07718fe1d8405c8fd10ed701dc5ea476180ee20c461e473d8036419a39dd0130ea1185e2a786168a9b1534859471580ee1c82384c0fb127d1be60e38fa08deb04c42b346bd80ee02e461e46bb8b6e31fa274c40709d20f6c2d646b98e6e0c340d7845323d23dea353c3e50dde1d443b38c808c37186c84846418a061bf430dc7430d721d32309c5030df9182627587d28b0f351c6838c0b0146360a2aec4b11e1505660ac8f7a898708bc0974247880e091a22ac13b1d010e8e06583d886eb01d4622434b82f6360a18dc5ff01550b96332814c84db1b847fd4201830a23420cbc54b11bd038e02c8e1f0e9e02ac1008f7a80ef038c30981971e5e103c03b82e50e0d01de071861300ee065c797414f89de361203bc0bf01c6184c0cb849f00ee0f940d5814f1a22361c60a80431ffa1c0c1ba8dab0c82130a0a7c0e30c26065c025809f04aa01dc1f2826d1fc61574605412d8c1233ca071c12d029e038c0c48f2f1b49053e0a780e30635053e6c180e3817e038c03b83a303123cbc6c38d111dce0d2c60a40e387ca0e8c0a780b701c611547f18cc881c716943b486dd0ece16f403b83e5071e01647ee868f0c3609b47f18c0b16ce00ec2ae807101c608ec07086c284db16f45f78ffd1a0d086e06d816e81c700ec02c83e5071e10547e980330b0e1b243b2876904da086c11981271c3e1b7437c80a90e2a06dc37a8cc7048a038a348c49109d61e5c85042e580ee0f943488fe305c9184e353861300ee0f9467b8fe31a8d1aa636c8ed28d4f184c6a8921d0259184e35d86a7025a02fc35e855507ca103c319803b0e12184c24b8133241602dc21a8cc90d523352309c555081e0e3c30991691115184e2aa838f1992362477686128e13103c35d812d0d7a155429c808b0e1204cc90580b70a22183c59387138aa20c62384c12d03561a9c0a681750d7a0f941c78f408d771aec38487131fa23622389c6a720e61af2384c6bb0d4e032c09681a10d7a15541f2804b0356027c0a6837504aa05d41ec90ef1b09198e2a886628d771a9c05f86bd07ca3f8c60546a7825a02fc35e855500ee0f9435380591f9e16f4631868f035e06d422986bb0356344c68783758116482c20383750b091af609681a1017e01dc79780b7182a34446c38cd30d7a36ac90584350696410a383cabd19a51aee5fe8e2f17f1157601d855c895f183c50b412d825a360c1d1c12d095e351c24a83a2895f04b46a3804b0d7604b406587cb017e0534605803b095e42c21d1c3e5071e0e8c6c347038b7a449a257c05307ca1c3438786dd0ea61dac25746f18a56105235dc077025a341a353c077016e32da1e7c3cf119517c62a5860f080e0f841a3866109422904107431b87ca3f8c353412d825a0f947f1812d07ca43ac03b80bf17dd0b962aa840f00ea32da096c12d1b4a04b418d86a7016e35346678263009600f406582e50b5e1af46d185f11fa2369a2f8c54b0de217c2353c0771a190c6e3bc812d80ee1a9c09686bb1a2104b605b86bb1e5e05c403b845519ee0c6c09684f100ee343c02a83951fa2344a353c6a71aa212543818ee7087605dc803470380ee02fc5fd46a780ee3cbc0cf80bf0d4d1af6065803d07b2335c0da909301d22b7235dc34b1dcd0c6e24a831a8d731d3c36f87fc88ab01dc65b43d980b211520d3d0151195063e84e911c80ef063c49380b70d72332435c8d47034e1ae403b8d85034e0f64029838f088f15045a340778a72063c7d98255081e111c07e80771b111ae60c781a707b23ecc12a90ee8d5316cc7fb41a787b2069c6a88d87031e02dc0d38cd300a60f9401e8f73107a36aa1ecc0bf016e14e45f48bff034e305402c818f071e0f642a08c17168e111c60941a7831e069c79746a797de05341bb8bfe8c331d0c773418f831e1864348c0b71991063e0c786191b05063e324861907ca0e3c6c385a518c61d9c0d785411d5e3e4c247818f1a8d186605f86490c3230447fe85bd1b491866324840f00ea18643468ffd0b7a334a346c40f0c6519e688f8f828c3319241f280591f9e19e47fe8b210b5e16f42e088cb1b6236ac30c80548cf330542adc5bd0b4a141c3b3871d0a82156a1a1c407068519260cc8f2e8c771cfc08346379e0a3a72319cbe900ea302a318d0af1d1918660cc85e90cfa0f6c2a990b50cae076c46d460f880e183a30bc4a307c1184e207880f0f5d18461308b568c1f128c2a983e08c1301d46ec45fb98be2c1c6264447880e1264459808b0a22154c0d384471f6914b62a6852c8bf309e41ad43a18c32186c1d0450d81a617f428645f3880e40ec45945df80363e2a2e4c4070a3617222e9c009216117262039039075338ec1f04201835e09a41d4401f803e0802197c01f065d163e00f8da88b0b007c45e4581803e3b02111c01f0445048600f812080fb007c03e40f1803e03c22bfc01f141515f600f8f368acf007c3eb41f5803e07d22a4c01f1d3514b600f8f0e8a53007c446451b803e18da288c01f1fb1143600f8f5689f7007c78c44f9803e38d227bc01f0b1d133e00f8ae087c3007c1f044cd803e381a01ac01f0069132e37191da89771d443a286fc892701047cb84818b720baa23ec4ff0b5911568138eea887b1e543de441f9d4a192420dc31909850f667b4876f0f790f5e4608fcc879f22e43b243958a96)) (q (ReplayFast.packedGroup 6 0x12c409680c1028204d4258812d0ce104d609a80a3003a302c06083c1030a2ca400e8bef0ba60532096c2270182124c2fd8ffc814704b46c180c101460974060859b0aba04b6060843f0f6a10fc1ba80a30182103c2ad812d030a35e22adc0c10ab63ff42d78641029a333c0bf81791a1a353477b8fb904aa3c722adc25d018110fe1ba80a30182007412e8c1086eb0dd40608ff307ca1b843a783051de210d421f801d081e050c1cf83bf224a121209ac01d1821028e06080a31b0604d40c08d070283050c1a5413581821694051c0a30aaa0074060840f00ea18cc6678b290926174c65b40a38ab6186c3388d8302e21b4c00e80c100ee0f940bd8135007205040518ddf0f1a18220a0c0c107ca098432d91c90dba1da420984f10c6e358a09ac04d17d62be4600808d03763bdc0698ed107a2258409a81410447088c05946719b0603040c08d068c37156c0b8801d0182103c020861b0ba604b413082510e9a1b7c8e48c108ba703040208171003a0f940bd85d304aa09443a686df23922ffc31bc1431da1186e2ad840f0c3604b431b8ffd0cb615e2320c641018118de00e8077183d186e060801d16522fbc7fe82270bf712cc30d422787ca2c8411345d38f9a12cc3ed455b8ab603042d2c59b0abb0074605455b81823bc421a90fb06eb00741ba8c110963166c060449381823fcc37086e50dba31c4182437581822ca47f986e10dca1b74182801d18e22fba1a5c18502f60dd2019c255115d0076019849307ca0304037801d01be0d2c0a6818502f244a42c3434b8066007406083e5092604fc76891291a8e277c1a54493803a0f9406091290b7a01dc6048e3e874b0aa40cd90328067007406080331a0e00fc060807707ca16f460481cc8067156c00ec01d0066103c418870683cf12c40f38171081e007401985750b9a011c06083e5073e144c2db8fcf0002073412a8e0f158a021c042916521e1007600e814d006603041f285b71f9e00045a8401d8926277c00e425d830a053200ec4930182079c00e8d8302f606142d28d46803b03040208171092600cc1f285b71f9e03bc7fb800b0a0610d41d2801d21da053412e8d4c892712c40f38493018213a60bf82e4892712c40198d070182199444c849289030304240843e8963079c01984b1018220c40c080b9199d12c60f38033106212c405c8cbc8963341c1d2c3e51faa1d9c2db8fcf000215747fb41e7806603047e78fd5000235b2072c19b1b2e0aa409f9104814706040bd8d230e663582019c0a31b0e028c01980c11b1202e466480e51a0e19940a68257069e03041f287af1c7e1d940bc8e1f230e351a072c0c1007e19940a6817f0f9202542d786e10dc6091c3538d84814700cc25883a501820f040728d7902fe05e405140e5971e03041e0817100b21b4c02389df1a2205cc24f91ad215e3d8407285c10cba0152072c0c100820f941c787af1fee3bfc3b380e503cd028e6a880a31a2112c6019840f0e0e0e9606086590cca053402a85c104ae4802019c4b11b0e12c41d286d3018236246c180330b8201541ca865b1b0a0534353818504ae3b92019c5d31a0e016405080c107ca1ebc3478fd300661d9422982690a1e387c7bd84e9029a061412b8e3e89d306bc794813f16da3b4411691e71ec21a1c27445d381820f940c08ffb20e21f2437084eb0b5e091c6c244b1874a12c406083c11b4a19c459481851aa234442d2d18f029912c625880c10082174c2e0920300aa418412b85a48ba703041e08171008201641f2838f0f5e3f4c90089391fee1d9c11d82570a0610d4361814d003a039468644b18ba601542e084b08ba703041e081850b4b196c0a644b181820f0402083e5071e1ebc7e992011fee1d94258823f0e550e9620787070c2a03041f280b90b4a17046678055165232dc32d814d030a0c147788ff30a4610d437090ed1c3a1d3c66085d30749169605c80c10f5e10fc3b38745199e2ca40c2814d196e04fc1cb43759a8e3b440a641698d061782060c76100ee05a41ba85a50bf631ec20384990d72030486b45fb80ee16940b48c7306ea16f403b805907ca1ebc3b28e1f1ef63bac0d78fad0bf5169603b8c7d0c6e01542e0807718fa31cc2d28ffd17a918de32c81688b4b01dc3b08169029631cc1ba805907ca1ebc347876508a6387c1908f7b189a06bc8208e2f086a31ec7db83d79dd6317a1bac077081e1be40b486bd081e01dc1ba8c731ffa0d3e2e082ea86431dc422586590cbe0a9c434848683631a0c68a41a389d645aa0b4c34f02d201dc764416982d20d3c03b83e5071e31e42de85a518c61a3c7e983210ecd05a61a780590ec201dc63e8c7917aa31cc023814b0362170402a839518f6335c27581a31dce05a462f8c4d0a4618da0d8c7610a9601dc5878b0b00b20f9420a8fd300661d9c3b282690a1e1d1470f8ee71ef631340d78397029a06c462f8ea907ae09221bac37519210d3e03b840f069e1be62aa888518790d3e03b8c7d0d7a01dc61e8c790da601dc1a78c4d0ec201dc1f28b1118e63ff459085af0b82232c02a8c7b032e04e433e82751eb60e2431686be869f01dc1f28c731ffa3b9c1a78b990e850d3e01d876100ee17041a7805511961be463d46bd8d7a1daa1cbc2a9033640cc083802f086a0e5c6cb4775892a446a190c359022615047578f93179e) (ReplayFast.packedGroup 6 0x3d9489e814319fe40cc08380d50c16146c2f74145809a051411a8237026e0b5414a8e3c826f018409b4145809a4004106802f03d2040c0a28f4487070e0c88483631f110dbe8a3820c86d70dbc1b585a88f9300bc0f48fb08f8b1f140f2409d9c2a02723e2c5550da6100c2a590391eca031c0588f890c163a1a09bc0d108ca04dc08a81228f83329c6fe8d391e5637523dfc7bf1942060c62a47bf830a05fc69942819ad20a04650439399420e4c65147b581aa111408447b3888a42923d8c0a50fba146c01582068f5f074c76347ad83c22a7455b47a9953a396c56a869915351a564e68695139d1e5e4ca89d30a6a27423cac04d05c60b547a184651c1a048a3c7c78f060a378c6ee84f51a4d1e3e6598c95195a077c5f2478381ba00d23bcc9f313f60ca44fc477788de0ed2322c6450625068e0d188ca8ed7074c2714761918243a4189472583921a1c2714715832e18bc7d046f989de13c46d146f1864a053236dc36f1fb51b0e5738f2c854b066c15246bd80ce3bea35cc03d11a51a9e02880a9035e3a0a26ec4dd0769175622e85d48d1f114c26a468d8302342233cc1b509d63ea2338cd8f22aa3522320c3bb12cd18ee0bc90871fe50e8602283a08c6711cc4b3462780aa36647228d9a85b310ec16c461b8922283a2aec1810ab918660bd90871fe918260c28bbc8bf701042bc915a8bab100c6fa82908a77143c29d45d388820d6a2d2c4eb0922247c850459b82f60f3a2aec4ed0922398a0d1c7670efe068a208c491030610422adcd8118ee352c29bc0410e3114c672880d9006914961308ba48a47146c39f44f99f723e62265c42708a112c66608ccf196e0ddc0a640e1892e12c2036c0e11e5e0684036449382861202140c17d18cd038614080e0874f3b0c31d439f8116031a190c17302f233f20c7c19d2222063c1904281803a360400e828100da02e46668059073e366c05c8ccd074e418433291a2874f1b843728e1f0e8e3bac848893b1a950e7e00e828101723334036854b080e199427c84991ae6352c805817924250a0600e8c0f1b020e7c1df806d0926342c14082550cb20e9c59986651ae50e9e01c80530dd21b9436586dd0e8e175c76990910dfa049421a8eab0a4e14da140c05320c20a043e691c30dc210d409280e90e9e121418284530a4e0e9a25dc7710286112c32c872489630c0c3d9449388961dc40a1865905ae0efc246448184c20e9401791e288ff06ec0f2443f83760922212c7331a950f060e487a4872713b4653406d803a01b46cc411381d24242051c1b5072501b6051801d1b02044c607803d00da192407083c902e206146b98261087d01b600e8d810782342c036804b1e5e1f2c0c486271ae5044e00e8d8116ee2dec051805907e2109405f80e1008211fc6b981851e723fcc77883050dc210d42828e1f0e9e414408990ed1a963bac8ce8a9e88ff010400e8261033604fc1288ed10e9a352c3758ff4884b0f0405f806c8147028c00e847f1ae606142128539073e2df46c08ccd00823fcc77883050dc21b9421a85030e9e1b7405c83bf181e014c12585d71da6440c6cd8527024a0a9c09c83a71eb6114c0cb82d7091111fe21280a3003a36046668041003a098405c8c0f033610fe8e486df0e9a0942212c0a3078300741cdcd0b165236021cbc143072d0e563058ec301261142036c0a301c20f046398bd50b8a0ff42a587350db21d0c68a8c7920720164050839f007a0dd4769839b206e3aac1cc8c4d024a140c299822f086a184483486350e720aac39f88c112da0e54036411d86923e7a036c143009a0f841e6806d084a17bc25590b3149e145c08e8248884b1114216848687db196c78a43cd81aa034c25543c1818a03821d0c08f01a600d21bac7350c310d3e8fb85a6855f03044b840f78a360abc33540f183d60134046847f149e083407880f301ee19e211fc40b011a146c39f8ec30cd6176c30082270fd60d042d385a304ea312c72b8486844f083427f857682a710c406e41359476149451b40e1803a31da067c57f065e1752051c01d014633340618c3c814702f405140c1859211043fa40a3803a01de05b8c76805b2ffc0bd8a02803b00b4265801c805b03040519159003b00740518077005a361a03bc0c100a60f9409a402d80ee028c06783e5082a0d3c01640cf818222d4726803900a60f941c787670eca1da470f874f047a1b747118f7b07423fe444d8071042a043c1ac82e7047e08ec39786c1084a054c07080ce80ef0304051805307ca01dc09ac6e10dca1b8c3a786dd0ece423c378889a80ef028c0608e4d003a00b403b8cc9029a05e40bf8d470f16341a03bc0a3018222d400e802d00ee19943c6401d81820f9489481350142007438a41358146089c05180c11ffa04d43719061079a03043a286fd0a061b8c83082550b5e00b47dc9142844f1b6c3a8876707d904d60168665081e1c1a096c42f08d9028e2ae80c1014600741f291291829028e051801d005a030433283c1029a05fc0bc8bef089e2ffa051c01d0d1a03040168665003a028c5f4814d182e12040bf817917de1e2c5ff40a3805a1964332801d081e0e7c5f4814d00aa02342bf8567093e0efc6098bff1cd213bc4eb402d814604d40968d8301820f947fe8b21005a175c5b886d90a46219a016c0c1005a14c425d412d826a))) (q (q (ReplayFast.packedGroup 6 0x4220e0c7eb05ea027206ec0f50a16031c046806703820cac13a82f70c0e0ab417881f5057e1c7c06e842b090d0bde0e080f5018e0cac13a854b0806023481c850b1eca0bdc0f1858f0b920cdc28d87af01ed0bde0e080f50436031c19582750a96100c26e86f084eb0234201854b2072142c7b28ae70b1d07062a580c70b22086c2019039009a44f40e08143057e0a9c8c98103020e156c26e80d5040e0bd419287c51ae5086e2b880f482cb023c36141538da60bdc58c8d5515fd051640b89e308ea0ec208ac56f0a46082207ac14501ea052c05d80c7022a075c748815281eb05140a5854b080640e407a8145018e045419581d702a7239c13a813c828b03d4201854b02a605c40d681e1011e086c187856f0afa34ec28d848f02ca2bcc2d7814d028a01541c984191b3236047318d0a883310643b3877f0972226463c4145870605143eb4383944e287c18e8a2c861f03d40a981ad011e074c2a58383008e018405c84d308ca08dc7dc8d71041e00bc187446b95122a6c18e8a788707100c2a59039043603d40a981d3035a031c35e80670b2209d43c3838305be0dfc23284f900364202232c08f0a961a1426643838806023c29180f50656100c2a590391eca1cf48a4816f0afa1774305860123ea121c232901e843703d40a981ad011e074c0f08f650b86457432986470706011c030821b010e3ad43e4421b9eca100c2a58d0515ce17bc3b0821a870707842e1915d03a606b47b2854b018e16443c38b8d0657155436982f716322cfc5948bc882a703d420186f902a6170c2b78e930656011c11b80871ae2083c015851b1d861232195c5c30806031c72a808d0afe07940e381bb01ed054e37c840308d6054c11b808706560e0c1c5432b81ea08dc6b8847f029a0cac3df452f9b060614639447f907614ba0a9c6f908d603d4201854b0aaa031c3f582df1caa019c3c3847f02a60dc404e82ef0de111fe72a847e8a93189c63b432b8af229cc1958a928a5f27044df852f138511ae37c8f650806152c32986470fa6018404382352176259c23585490e720cdc2d4862f03c91526023806112ce3d941be8eb50ba911ae11b8403207215242c885ef08d638523e9c4030a961be407a8f650aaa031c3f582df00ce1e1c3e9815306e2027417782f50de1054e046815309991f4e3e981bb052a059a37cc4030df2170c2b782090e7e39cc28d46f989a61be23e9c54b2072194c3238ae70ec246023e4c5d512cd1be606384030a961be439c83370b5202c40f246f9811a100c28d854b1a7603d47b290390b221e1c37c87af0ef603da3d7c5550ca60dc42f78777885a10a424346f983763a240b384a70c720a54470873c867f29a44f58a99067e25fa342c1631a7519be27884ef195233c42fd8dd6861f100c171816f11821d842d4830f04f1134e023806109a51646201836b1df1137646090e91ccd134e1dd808882a7054c2bf43938df236046cc8393165219ba1b8c6d305ee2d6c59f8d7306ee2f2208ac0c703ae3be207ac0f5022a100c2e1873f21f2146a0e2ca8b13d2134c54341458df2015208ac4dd038a05140268115027e464c07a8403010e07840e990bb0b2a164473483708cf71be46cc84ed1b3513760268115027e03d4819802f0fc9071673a8114828b04542a580f901ea02ec0a28e751ec2034409f80610f5d045608a80f50806031c0ee80671dbe16542b781c486df100c2c884dc838b1ddc68c4115809a04543f5836e822b04542a5804d01f203d42e180bb0f92083472a80c70176239c13a8e0d03c9045608a81c5018d045608a854b009a03e407a80bb0fca156e017909a851f013404780d305c63a320eac6231c4903e62018e9107fd03d607c854b0fa603e4030855b010e259c3ec842708e20a3c07a854b080619ec1b5818705760e0c81c82c301be3d947b785d5089a17bc34285a904d20d941be87e3099a07544f68a7311462a0a0eaca2114a20b740ea47d981f2156c043867b027e0b0c3ec47e38af22a743f68d728fb301844b38f650baa2b620a7c14f00a91f5e1c986278c4e360233dc04d0806152c81c80f900c2156c11a8237010e259c23282d51d6a473c238837c8ab739d407cc4030a961f5c3ef828f0806152c81c87e30ab60a9c07980f91e86100c2a59039018e1fcc76f455b8fbe100c2a5804d02861fdc2ad88170fb241a22adc04d0fbe0a3c0c38e6702861f8c33d80f50ab51fde15e81e9013a08323fac0691d8d156e201854b2072031c0f0808d00ce3b7c01a82690eee167c3fa81ed0ab51fd603382ff0fe73b1c7ad455b8ab61afc0a687f30af21f9c535832314f91fce2bc8a2114520c74517477780ce1ddc8ee467b809a0a3c3ef8143021241a401180d101aa152c2018f65018e3b7c243867b0b46407c45586ce8cf7100c2a590391eca19ec2cf90a91fb51fb66b58dd50a6e329a3efc2c50fbd1fa671682790b511f9e194831f14cd1f8e0e9828e8cf719ec77447df857208e458147d9902e3d2480747d1829a05e40c28d5e8ab7156c6b9428f8fa2152c3e9828f0a96100c3ebc36b1df2031a147c7d10a960a3c3e9c5191ce90a061408d728f2b253429789468a3307dc2b9428f8fa20a9c14780c70383100c2a590390382034416a8f5b0a32169a0e0c08d009a0b8c0e08794813b0b7c04e82388fa3100c2a59039009a) (ReplayFast.packedGroup 6 0x42bc4b0816d05aa0cd457b441985ee0e7a191c3e300620af420c80d683bf02042b582af03be1fac1158fdb10f60d6a0efc54b010201b42b5829303be0abe2a5840b0afe0abc1ae41df877e15ac28181df1fb60b2401841df877e031c79781a1062a077c3d68a9d0d3e2a4a149c29f08460af415d8fdb052505160fd8779028a14ac540832314e111f63698bbe82d3101c11a822b03b205a42d68687024511a65d68bc3162e2ca459d4123824617ba232c0f3035910c66f68ceb1b9617ec64f442f8a96022c2e44123846e08d47b081c31ca204ec23480d9024510b67a484298e7a083438481e9069d109e5278f5e883304fc812435f85920d8c1af85d2879f115c1cf43cd808e08dc0f885311ec10f0664d8c97193230fc1e78c64873f31d41828d7e8737035478a43938c0e0bcc06a8e5103e90dde6c684ef1b210dc60a5848a86df339445c8d64865731d412e8d8e864b0154190c2db063f363463a8d7f1fe21f6a18bc73d20650c3e16282f786a2342216dc66f13ca325c6f48dc11c8a379a162cd8d18ea35fc7f8804117790b0e2a5820f03b211f215cc29902990a8e01a81ff100e122214cc25718e90a4e1ae835b081609e213acdf3193e372c7958d3083ff10bc0a941df9bda37cc6188dcb03be37da067cb17175a2f045e180cf178d07166b98dbd1aee36dc0ef8c1c82a7048423641499ae632146de8d771b6e033e0208b58810314e420180cf00c20754040865f1eca19340a48659008e39bc18c919e8293033c201806103aa02042a58f6519f503e66d091230715037630187e8819f033c0a482630102196433282990aaa03e415c82c501761b4c58c87df0eb608e46b9832101ba12fc3cb40dd84c6037207cc081019e0524131865f01f23d940e241498102152c07c8f65080615cc05d8cfb011a0e7a07cc2cd0291033e285850301023d942a58555019e0954131815301f2071624e80dd8afe031a067c0cf01ba02041668f650a160b0c24e8f2d0056006415d81ff0fd63c5206ec0dd0293100c2a582d11d2209e482740dd810214e42858f65093a3bcc2bf81a1018d033e33280818102037413080cf008e100c03081d502923a5c7b2808712ce19843278baa82930204023813780c20eec74240cf81ba196c040850b0806033c434806103aa011c7b283bb0296467c09b8967033622943278204819f011c11b8a23016308dc151838502920bfa040c08101ba09847b2854b016215cc05d86610c9e033c07c85ee819f100c23384a109c234ec26f802106dd02c606e91b701ba02042a580b104ea033c07c821707820712067c4030a9640e406742758582033e06780c6842f128428e41c588063d0c23084e106de137a0b2c403076237d407b408181ba46dc04080dd04c2196c201854b01620594327833d16ca042c104416581ba02c404082610cb63d94201854b0a16218432780a50ad60cf45b290390c0607041038e2d0b4617bc3f4802b042e15fc214813d090d042e17a81c4810309d406e82610cb6100c2a580810ae602ec330864f05220a4c25585e3085a278c3bb8e570a4a08244918347076a3cbc2ca9135018d020606e82610cb609d404085030526193c05284ab08621f2c0b282a90336042a149c54b1a7615fc1cf427581ba3d942a5808f032a3cb407c80b10cc22b9a058c26105260ae4162832b04724232040c0dd04c2196c201854b010215cc330864f052202c479684ab085a278c3bb8e570412248c1a383b51e5e165406381d711cd02c600c802b0daa082c3f58fda81030374130865b0806152c32780a50ad6020481c8131214a3cb4218842d08520b8c16d80670b2207d45d185a90162383413a40b184c202043e5813d016219ec14a857905e331dc1cd8d9885b702943e580c6852b2b4c4c589f114f20b6c568429185ae21cc10441c58fd60b7c11c8e15043e16b20b2c165097a266c6348c6f1e56340a07bcf431eee0b5206ec0dd017e03dc2b5854b01ba022c7968f2f031203dc0cc80f90aaa0dc40ee84030a3642942168429038a181c24341c58a960374131808b1e5a3cbc0c48317016e100c2aa819901ee0dc428580f90a364294214842d1eca17240ee81d303c205c424387390b5209a40a681c51a9640ac68583771b3107161348171052a40ac14884b1038a13ac6a68c11058f0f9c02886b914c907160e28323063e29a214ac9e1052340ac6a78da306ee343a0a2c7e7152503de06e808b1e5a012c1318f2f0806152c2b9851b0b860454761873f028a083c0f48e5703122c7407b421b8d2e2a520fdca2b143a0c74512413780c20eec2468967084e3aea07ac0db0521037606e814b026e0374030804701ea142c7b283bb12ce117475d85390baa467a09bc0dd01ea086c07a856b03f6100c06e806103aa152c30181e303c204dc8198e75052a3d820fdc1fb01ba03d410dc1fd1ce907ee07a856b03f603d4201821b0f621f7486c851b0dfe015210dc0dd027e100c03081d501ea191c10d82ad8a72429210dc0470f6907ee06e80f503f639d2085c04d02160b1c81983b11cae081c012863281bb03d42b580dc82cb1e3c3e040dd81ea100c7b2854b2072086c195850b01ba05940d6421b818e019c04680dd01ea086c07981f48437031c06e821b009a020404681dd01ea09d602684030a9640e42858f650b1e172428d83cd0f66)) (q (ReplayFast.packedGroup 6 0x11f4326854b0a1215ac81c837a80ff009c332864d00fa2d9407d86ed00fe15bc063810b05ea0e2c166811701021554036847d0ade031c08580470c9a0cdc2a581150b2642cc09ac14b0632123208ac081058612ec336410b84123a6433681e11e7d01fe04080270cca01f407d864d16ca0cdc2a585732266042c02380dd07aa04540ec81f703da23241ad82cb06c20d0489c85eb08da0dc403f87710f05045602383370296089c0c7866c82171bb41df8e55006103ee04080270c9a01f45b286650ad60d7c376818a81630f8c0188a07214a0af40f4839b01f5009e01380b90aaa01b4040847d004e023408580b100fa102c19b854b077e048c2b781150afe0cbc11c82df0fd604d425082208217009c05c80810aaa01b423e802701ca01f4205808d066e152c1df81230afe0ac408581158ade082419e81148247070481140e58ad60aba013c07d0aaa01b4040847d004e101c063804701ca05b411a81490ade070c19e82c30c3e048a0e1c56f23ca1adc2f0873f0585048e02386610c9e0cf41c0828b024505b60728047080e05b42b7823e82db011c2a586031c6e0bb40f7816980560832072c047080e152c284850b0ae215ac1ae80b120721a0c01587dd067a05a410340b18a961424285856b0b91009e036808100fa031c02380b1004e08d40a4856f010e015407282b905b628ca072c06d0102155423e807d018e02c40138047046a05242b786610c9e0cf41c080e5041e00bc0f5846903b601e411a82f508aa44b47b0414985ea052413091e511920d8c149835a8293152c0fd8ed5067a180c1c54027816201b4040807d018e011c02a81490ade082c10484ff067a0ae416d80268293011c19b8e3704c21bb42bb82270a3e179c39f40b180da02042aa847d00fa031c281856b06be033c05882f5066a193c1c540b180da02042b5807d06be3f6c0f1856b0ae2140c0638337016201540a4829905b901f60e180bf0386012c03e816d0116159c04084070c2e3cbc579854b07c212841ca8263041e07a4104883b077e395c24641c382da01b404081c30cca159c15c808d026210c20e1c1df0172070a10dc577044e13fc10582610a45070e0ef804702da01f42aa806d010211f410d856f047e021c2aa806d010211f403e816d03be011c10d856f047e20ec02a82a30262070a151c4070a960ffa0e1c55500da020423e80470ade08fc20386170ade011c2aa806d010211f404181c30da212342f88ec2847f101c2a58209041618341ff802b03d6185c1d4421b83be05b420380810a96086c11a823f04c20d3c149c34104d7176c2f3866a847f01f40ef821b02da152c7dc8407207201b4040855508fa101c0e1826b0f4a3d8210dc06d010201f40b6840703be011c71b8255086204bc0f7c2610a96148c21641df82da101c03e855500da020423e854b077e031c04681df03de15bc30b83e10942086c16f87eb0472088409ac56f0bb619841a082b9026a28d211cc2c105a208e2110c5ef2166145c41f837f1fd6448210dc3bf1fc2248c41f912083df020403e816d03be101c2a5903920461e4416f87eb04420d041bf85db0bce19ac1308fb91fd644842cf8ece83bf0a7c41d86010a4a0cbc335416d82da3cbc0d0854b00fa05b48fc85af1e5e05c4036808105ed05b6036808102da199415c805500da020418f416d80da02040ef807d0a9605b412a82610ade07e4192857f017208fa0b6c16d0172020402a81df10761fac7ed83bf0cf60d1a0b6c06d010205b4040821b03be07bc1548661018e011c41d8055029604c403c80870545086e14980c7008e01f410781eb0056193c33081df107601541878597010e0c5410d834795722a3c34c8314861f1554036808108fa152c1ff83e10bde052c3bb429380fa38da0fdced50a96083c27f834e83bf020403e81fb0ade082416b81df009626ec74c89230116293c14942f79b1a36443488d8e852702fc1df898c83bf077c03e806d010207ec2b7820905ae0a4c15c805501720efc5198a3b0d4a28aa149c40b00da02042b7820905ae248c3328611068e02e41df8fe112f220fc77d82f683bf01b404082930572077a149c08100fa07ec2b780c700aa08241a38047041613fc52c85af0da218bc36d86650cf608241a386110a961994040806d0b5a0f448b3830e83f701f42a591f903f509d61df902283f701f4040806d1c6e09540efc31f00a901f62aa806d010211f42a585090a1615ac03e84070b9202340ef822b0b4e087c1a741df8aaa01b4040847d014a15c42a5856b0a12142c03e85c90056081c16b808d085e140c0ef82b90dfe10c20efc02b0cca4234098827480fb0204149822b03fa1554036847d03be15ac1578571017e01f40b6864d16ea0cd40fd808702b907ee382836506b5057615c81fb029901f603680810aaa11f42b581df017e0a4c0f885030a96199432780cf066a03041ea815d00fa25841d2841882bb155423e8503019e42940ae80d508310b166c6857905890cd62b5854b1fb60c841ea835c86430f34852431f86ee0c7a149c54b01021554036847d0ad60a4c0ef82af0a06052c05880bf02da0c841668ef302e20e7a190c56b055e3f6c0a5856b014a15c4285818f01ae062e22085f882db015415c8320816315c428585090a06155423e86650c9e02fc058822d019e10640c58ae702ba) (ReplayFast.packedGroup 6 0x11f400f86b10a96170c205835d066e00aa018c0810032170c32c801f066e00c42a591f9018e011c3588653006e03740ec83d5080e3b541ad81ed068217ac0a9808710b100de03680810a9600642e191f9003e0cdc32d865903c20cac3cb4031803201b4040801f0d620cdc323865b0b86152c1af835d07aa00c401b855508fa2dd4190403780da020400c85c30cb6191c00f83370a961ac41ae83d5006202fc03680810032170c32c865b0c8e007c19b854b06861ac41ae83d500620f4405285710a06194c06781e30aaa11f485280b100f60784041808504821dca018c0a50ae2155423e80c7077e02bc058401f806e00642e1915d003e08dc2aa806d010211f402786bf0cfe39447b08031046a011c09d808706fa122c3c8811b0e11013e00f8037046a011c2aa806d010211f400c86530cb2170c2a5861d0d5a013c046840b0f4e016c2d18f6102761c2427f80d90242034422880870909013e2aa806d010211f400c865b006200dc00f86ad0c3a08d4023854b0b8647e432c805d080e065c38a87e90b4609a423c8471125613fc4d884a503ee013c083817100be00040a68c750e323522027c71f08ae0f74027805e80bb01b404080190b86196c0188037003e08d42a591f90ca6011c32c814d1b22363c04e81fb00ba051c8c9814700fe10d4043807c80ff068c64b8dc105023bc202ec14b008e021c03c805d1cd201fa02ec1ed011e0174266409d8a96146203ec48515f604b4084405d811e07fc06d8451090900de00f855500da020423e80190b8600dc7ca8081077e007c2a587eb0aaa01b423e80190b860174205809d05f20bbc32d803123f2191c3b080370ca619640ae81f903da15fc1df808d0f220d042f5891d02a60efc8c9912a806f1fac16f86ad05f6205c70a821f06b5007e00f80b9010200642e18031006e09d200fc01f0032170c01b8f94803f01b404080190b8600c402e8e37008e152c8fc80370cb619640a690230aee364411384ff00f61afc2ce8d8f003e060c0c2817d18a60e84632401f8f2e01f404783e102c6007a03ec25508ca0f0400f809902a21b843ca84eb06dd01762a580190b8600c48fc80c6806f00c404080190cb6170c2a5861d0d5a00dc023805d08161e9c71685a309fe147c10680f10c0d01760188037008e01b404080190d5a152c2e191f90cb60174203857d032e38b42d182690e2a13fc23a847908e208342ef80890c0e013c082817100bf0ae40a6805f00fa1b8404c8c7480fb387c82f913f1985017e64b8dc10a6e359202ec06d0102006432c854b0b8600c48fc865b006e017402f807b065646d44df405f8a9600642e1803123f200dc02e855500da020423e8653029607940d786590cb6011c15c814d1c6e191c044847b08ea017c39e86071d3a0cac1e080990dc23874338405f8c3a041406b860702d1017600c85c30102196c0ee81d301ca01f402f805d00f63d2440f86070202147c24285eb08d901f603680810aaa11f400c854b0b86011c71b86ad0c3a191c329808908f611d403e80d681cb1cf4079860681af007c21383d1085101f64148d90806f01b404080190d5a18742a585c3006247e432d8659018e102c3d38e2d0b461e1c27f851f029a03c4303873d041a00dc2bf83bf00fa072c03fc1ad08ae26e44d9831d137901f648e81bb02ce05c403e8c971b82379c5948d2880fb363c03e8dc519362ca4696407d94c231d2018c06d01020064323803100fe01f405f80af9e5e14242aa847d077e08e40ee828c80fb020403f80190aaa01b423e861d00f901fe018854b010200642e1834300da191c32d8659017e01fa042c0d5088a07d408440838a12188428f8709214a035406b407f9e5e022c05285710a06155423e83bf0c9202c40c486071cd2081c27f8145038900c62a580810032170c2aa806d08fa15c4323865b006207f403f808d08161e9c81c878706420efc0ae407f810200c4115854b0032170c1a1855500da11f428186470cb2033c03e80c7046a01fc1ea83210cfe1afa03fc54b069d01f632390a5045607c42a585c306860294356835d06b60f5410f8817010601e404384cf03fe10ac242403180fa152c04080190b860d0c2aa806d08fa140c323865b0cb2033c852803100fe03d433f80f907a216842ce8787010a01ec73580e505aa117c0578487088a0f3a072c03100fa01b4040855508fa006432c854b0b860d0c281865b0c8e033c852807f01f201ec04283d50a120bfc15380e503e903e62b882b9010a1ddc2c7888310fe14d441c40f58032170c35f40e581ea0f3a03fc0a50ae2170c2a586ad08f611d4316835d07a210cc783802f07d900c603680810aaa11f400c85c30cb601f405285710ca601fc01882c9064501fe03680810aaa11f400c86590a96170c1a185030cb6191c06790a500fa15c4356835d07aa01fc1648441057228e44f9852b146d01fe2b8855508fa0e4c3c3815c80fb152c04080190b861554036847d014a15c4323865b077e031c046840b01621ab41ae4027830a1e8200cc07d00320784797401980da020403e8337004e199400c808d0ace0ae4072807f0ade02e41df8e55147628d429989f280ff02042aa806d08fa0064013808d0ace039403e840b066e152c05c802b877e048a00cc0270cca01f403f8567003200ac07c85670052101c2aa806d0102)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc63f853f0cba31cc1c68bcf18f1048e06b8055022e046c08a801d18e9045632e81148243463c6a441158a7204841c383e70776457407885bd225236246c1849109d60452090c01d07ce44a46bf411b82362a946c0411b822e015406b8c770cba360403a8ccd1b3204846c68d8100ea33345be8539077603c408d412187ea010402c82251a96052c89b81af1e7206048c78d0a822f035c08b81211b020f9c63991d91815048605c8c731b0204840a68cc90216351c0c68c7304b601bc256814d0b0e05fc2de88dc82433604639814d01b2360a08cc5b116a9045e08b80d7024201d408c8c3d07ce16f483a841500021d940918e1f07ad048e00e8c7516223f8c19d8c4c824339e463b411ba3be367a08bc0d7022e16f408d40d984b6124427580d882370e3408c8c790a822f3a08cc3e72251045e03a838d029a366463b8ccd09220614020825b07ea1fbc04d4115929217d2085d07b0dc2231a082c03d216d00ae0d0804b013e022c201802b083e17ac2ed81eb0aa214542808919069e080c16782e30ee229fa07dc235031a127c8578f61071206f436840f982863b446bc40f5a1421d9c1f38491221d03ce39187811dcd03c603089670d66039622e864a800f001c75740db8bfa18c206cc185214e0aca00dc02f0035035e6cd8dab0b7a3614099850707d6035c0688c1281af36148a980bf18f5035612b815681a300f4362408785123fca041c63d0d1218fc1f04077880a019c33a83e709de1d9406884d70eba09a428788e709b20ed2012c0771b3601dc0128083016e31ea041c0770032020c6bb8d851b5a0fa42dc80d88107199403b8d9b004a035403b8d85010602dc00c8cb10b7232a427891bb01ae123c77b8fc718b1020e03b8d85010e35dc0418da281b3095c23140838082020c2dc83e900f1021e03b8da3010e0fa406a85c109e201dc2c686371a1d035603b8d9b00ee009400c80b701aa32a463591bb191e32c427884950b72035e1c685471f4503560438547010e0fa403b8da31b0a2a7c6a7408780ee020e00c8dac80ef021c0128077010e00643498025010619d406a8d8101ae01041c6866501b235ca06bc66501ad0356043802500ee021c6c0838d1b32020c02080d51dc635ca06ac0871b3219ec04184911b022844370874301a903666c683f3011a151c12b80d9031a442c0dd878b225e00bc00d8d0b06d205fc04d89c9132223cc37040d984ae151c6a588a1092e05e41bc40d7880a35cc1c683f3011a151c12b90610dc21cac400848f1a960f84897854f06260d9435e40d580823fcc04b8a0f02e209541288d0a81a3101403385b909de0fcc33a876d0eca135c3cf875d0a1e2d741da83cb0d1d033e00e8d7e81630cb43554087810616e427786750d26006404340af8b1a341a041c0191b3e009404183e709de00646c480af23a20532057c0b718fd020e3328025016e13bc00c80af18fe02c402083e70d8a140c04140b18d2615e2041c493010502be00c8d88804b1a4c29c8024814b014418d40878e4e2b5a042c01d1b4e365457486191aa5020e6d3861b1a2501fe52f88b480f313c4304405d87ee387c57e9174804b015401291b71e5e06247348019034221740e981dd0332078413187270102187430086071f5e3aec33d814d067e11ac1c1869d065229ea012c055018e009403c805d010e12ea02ec02500f206740638047027e427432f86650c9a006402e86ed06723c6c85285ef2166011c09b852080bb0094041865f10e60b5c02e4079804a199432680c700321c9c03f8085010e01e4040913303c2076c19c88c91d72084c1658047026a27645274085804a197c332864d018e011c00c808503c21bb419c866d0c0a013c24e841a810b009403f808380321c9c040ca9d0f520204352869f15c502063d48a9d15461a5c550407d8af201f203fc6650c0e20ec02ec0c70c3a197c0238019053e0af409881370c0a1034027849d19f6163c2b48290804b031c00c802503c2078c040833700ba01fc04383a722661c9c31c80830af2021203fc0190e4e0cdc10980191cea103403f8523062d01760f181e10cc2193c1548481045a0e940838509010e035402e8858810300940f180c7014a217419b8081010e1b5c2464081866e00643938213008e04dc04040a5804a078c0638661070a0a7c0528087091a132c1b840a584c200943368209018e193c33d80a48103103410d807f8a361f72012c025018e0064393867b0f5220ec040807e804b031c012867b00321c9c3d4807f8c0219ac31c8047003220ec09b8131081a01fc2c782550521009633d80190e4e00943d440a5808e006428480a5015e04dc1dd8e090766188c17e40af9b1e0b143468c74814b0074178409d9a1636645948c76804b1874327866104c219ec063804700320a7c41d82d70522052c15f82bb21aa140c8528131026e009420680890b1e11ec23a84a70832074400e807d052902165658acd0d2e2ada041c1db03c205ac140899d0d2a1a8434d89dc8103050c116407f829a152400e8d8f1afe31d47228d9080fb16d46cf407b8c8a399c04783e080bf116c02f402d812200b2036c5bd23d9017e20488408037006c0ff405d8c46081202dc7ab0231013e284854c806f02ec43b4031871a3ada015c2d1059a09e41b9401f8b02074200cc0310172020400c855500da) (ReplayFast.packedGroup 6 0x35fc6c180d91ede3612030c06100f2000c32d806e80f30184057800300de16bc2e6807901ca096c38340e5803a454c0158d92815f000c037865b0082000c2d78d9d0a82096c3cd406180c2053402080030b5e02bc00c825701c7456c0e680d787d23352057d0f100f301048ad86c70e0d0186666814d000616bc12b914b20c2367c37480191046158c6ce402b80c2100c0ea80bb0d660394015406f8ba200642e7400380f201bc0018f6f0049025e10b858e80f301bc00c8003012e02fc05c801d1afe332c6ca8c7507d616e402080791b1e026633291d3029901e600e84f10b1a01e45de8d09029a05ec09040979b1a01bc05c80191b3e2034666805907e247c4055406f817e02bc001806f003a364c3498f6f077636ac2778579156d01be06b80af000616fc3498615029631cc03783eb003a35fc7b78d85029e105c3b387650dc6387c60480971f1e02640008d0706963bac2c340d7815e01d406b8c3d000616fc06fc3eb003a41d47f1841518ea000462687651ede2ba470f83d718f5035e057800322a601d402085bf20ae1d1c3b484b5023e3dbc00e8cca815f02fc0018d9d0b76367463b825b1f363602001c0bf0006015201acffb1b05000e001801d015e006401a8f6f18ea36546bf8fd50cb21d9c3718ff30cb60caa057c003006a02bc00e8f6f1b2502be01a8003003a02e47b78c751996454c6bf409d870a0e0416a4003817e000a022c38f07e23c9a007c50705b1000e01a804500aa19646c08c771b3202bc00c8d9f017233347b78d8d001e0e1c0018d0b218a10ec2c1400f9b0231dc6cc8d73013a00646cf8733001e352a057c18102f610946854003817233343998d4b092a0fc402c813f033607940d7815900063ce2042c5070bed011601a8f6f008a367463b8d9f1b1a360412d86fa808b00d405c84070be6011402a85390cfa366489183270fd1011601a85f31ede02e402280550cfa02141c38f950c5214e405780d71ff61b846c68ccd07e2038a06bcc410bd2325a057c3db011342ac48b4085806a0154577804501be12b40d684ad006a176405c84070cfa02141ed865707be12b40ed84ae810b1fa406e836b0da1011668580350e66367463b8d4b1b0205ec1834035817e015401a83bb000e0064022808518f61aec55b84eb0cb231e2042c007006a196432d804500320534042909f0a5e36146c48d830b6e13ac4e580af01722ba40e991e713e102160a680450032021404480d71b46343c0c2843b1de1035e1dd85b71faa2adc3b384eb0dc62ccc68640899a2636b42ac8da6810b01041dd814b1cea02e4117808507d216dc7ea80ef039a3fdc3b6850304aa10d43658ed5091a42ec312853a810b33540428dac808b360432d80191b3619646b98c7700820e346cf8ee31b3100d602a8007006a196c06786590aaa01140f38c74808b053400c8741011201146c88d091b1e36542db84eb08761042044c01500820e340a5801900de037c0228d9116e6363c6ca832b0b6e13ac2488bcf1316401409585430a8a10e421b8700808b15540f34035800e015432c82f11b3600d405c80190cb636041408d73008a31046768cc5001e33ba022cc771fe61b8445c8d4a806b2df48c8814b0d9a43b406980452326023c00c80d703b606e477082f308f6394416a8089043a00d206bc6cd01a6061c0b38e8f226e1912003c0d700aa001c07881251b3a14e43838d87017e30540d08b8f083e19740a6812d1a2204d41a98d50826b176c2f5801d1b2600f41c6805101160f9c5c7849f20d6246421a8db121263fdc3a187471c3e01743b480a90992104a096c0bf182a20441638d50824b369405f80f3982a367427583e70e0e361c33c8413007a35443b3907900961d140928ee72126458468840f1800e015406b80f11b3a31f43838d87154a361c00e8d930cba0534079863b1aa103ce1dd814b15d20634688814d0fc240c2078c0d7000e36743838d87154a36946c38c7d092213ac5078d11003a364c574859b1aa101b612c8390805701843204007826a035c02a80f1025a0514003806d1b0602dc29c8c0b199240d401585fe80db0514096853900ea0f9c8758be9182200ac60b826f00d9001e06b805501e204d409680f3028e302c24883e711961d9c3b287691c3e1b7405b8cc90cee06bc8f39137024a001c7984147825a0e3488a40f3829a03cc09dc4eb0922232c0d18767086a1dfc3ba84b91a8e05c40c18d070092235a079c14d01e613ac1f388cb03461d9c21a877f0eea25f409d4145825a0f9c067801d21d6303209dcbef24122ffa09ac0bf01e104b609680bf1b0201d46668c0f026a06ac6cc4135807a0e3424888e30db21d0c1cc8ee7086a097c685412d829a360403a8ccd017e303c01e8539025a04d401591bd1b3d04d605f8d8100ea33340a68c0f00a20fd401e838d1b32124409a8d0b0332012470b86d90e861df447583990192034c6a5877509662e5a09ac49107ea0e347b88722825b303c1fa8d81071a363487e811b9c3e1d3c7bd905109a2385a08bce170e8504562de9129015d03c607880d702360f9c08b80550cba045463c84eb18e625f45ea411580aa03c408b838701ae046c08a80c700ea360c091c4f51a0d04560cd814303ca2a9406381bb1816360c6a3803902f62982078c0d70236045c02a8123022a14e458883bb01e2)) (q (ReplayFast.packedGroup 6 0x2dc324807700a201ec090812b071a354c6a78cf700f20eba03dc051025619e46d68d0f1dce10ec82080310e8615ec3e1407799a2069c65b402b804e0044207801d00f601d403b80af1b2600ac87540af803a131401e838d081e14e423089e30e4a02bc1f5805101be015403784f10be6104c83c8fa90ece1d943b4810f0e8a387c11e86dd0732417c81b8435042a0d6417382a108b204f424382d714ed037e02883eb01be3e82057c40f007a1c1c83a8e490a0e16f41e28c190e9501de2078075003a02bc6c98ccb00ee3652057c40f00ea035c01e880b015e03fc3818ff7087603f468840ff88c2103c03a80d7007a06640a18703082a3fdc3b284351c3e041c2438e1305ae06bc27186b503c902be2078075071a1c1c445843d198101ee00e8027011600442078019016e035c03d8d950802202c6a986491a260276773843b02ee00c43a4853d1c8613ea03dc40f0032004401380b701ae0074262803d00f6332c5b98b6f00a219246848ee708761d0c3a68ff71c3e1b7c709905f1e6209cc138857b0252049c15b8717006206da03dc027016e02bc4058027002219248db84b0804f0044207807b004e2a9402a840f013902ce20783eb07ce04ca04ec019010f173c012402780f6004401e802718f20154278840f003a31d4230880b18be12dc626814300de15e44c58ad31cfa044421a82a1090e0b5c53c402780f60154008840f003a009c6c780871b4e00643bd8da522a6333a043c01d1b1e202c6a68b8316fe0fa48c685b90ece1db43b286e30f3e387c8a08651199e03fc7148104804f01ec02a8011081e2a942078019018e0044594801d007a009c6848d131016021a013c011007a071c013814d2232102400e85390e66050c09c819b1c4202741c08385016608a404390a91b29021e278801d07d246342dc806d0eda05ec3cf86511a91009e278801d004e0614247806d1cfe365203dc1150cb6004408a8125081e006403d8c7918fe03b463d407b829a004408a8721024a103c00c801d025a363c6d3808702f23534509840502863bdc21f86cd07b601ea096c12b030a3fcc3718767119610542db8dac82570fa41f38dac824b045432d8721038e102400e840f022a006409681250256363a096c1c708120074207801918ea04ae033846123f6138c1da8681111d0496008814d030a3fcc37187671de210d408a8721003a103c00c8539024a3f546ca4125838e4464204806708c247ec27183b50d0208a409e8739090d048e1958730822b00442078aa481fb32dc03b8d1281e3151c5a34089a416182c24c808b080e144445980890b09037e0d786b91c25033e35c86a680ef0fac03b40798922232c02e876480ef00f42d990448023302c067840f00ee00646c380111b0601e466483eb0b7a10543b381ab0e3a157c0a640d9811614442a884030342482c7b3858508ce0c32067c0b700f300446c1840f019e31cc03b80191b0e01e4664808d00ce1e348eb83e7078e361203cc40f0032361c63983eb0b7a1e3462b4077819e00446c18d8901be16dc7ea80d91b0e01e46c2807705d503666c48fd50b6e037c06780111b06103c2aa85cd112603646c240df9b1202bc66440d980ee001a006c0af1b4d002e13785b30a7e0fac3de8fdd0ece1d94005871b1c3e00341298155015902fe12680aa80f3101404684990c2e0f8423086590f3901b61f485b9177901260df91388023302c0678011016e103c02480191b0e004463980390b7a01b43bd8d8480db0f9c2758bbd02820452024c011016e36241f48011009236147ea85b70eda1e7c3284049802213ac63980391b120fa402480bf1a8d01266398123080a019c77d81bb16da14e40a1843f01a61fd41b2828e802300446648049081e00646c383eb00f2202c6a3806d029a067c85a40799992012420780191b0e01441f58d8501f642843b28e1f0152479c09d81950299012620780191b0e2dac5b380df18e500466c48cc900a20fac00881af00f202a2008cd890e4201242308cc900a2103c27186730022361c07e853f0bfe162a008cd890e42012440591b71a8e36246648011029901266c28cc90092341c07880d91a8d03c627583eb0242361c07888ee8243062479740499b0a13ac0cc8049013e09543248d8722be23ba08fc2891261042e256835121e903ee20785af0b7e001a05fc17b017d035e1f580d6802705ec24a8012803f0dac00f40138a8e095c181801313b503c63b280ef9c3e09bc86d828481cb0c4c321807a81bf00e402883eb120616f438886c90ece1d943718e1f1ff638a2008c49507d2151c90686ef0e161cbc00890b081b305dc5c940bf8b6e2ef2057ced700f31dbc7ea40619c2e1b8472740478dee4612001c0b9000500ae1f2903c8007000c01580bf18e5000e001806f00c2196405f8061000601bc32d80470056018400c8abf18f230f400185af003a105463a87670eca1d147738c4d15d23dbc62f8a01117231ea030c047000600ac2d780bf187a037c63e4047805602fc63b402b800601bc03080470cb6360400e8d7f000601bc01585cc808f01846c08cc9000601bc0a680470cb200746bf80910b5e360c2978f6f19920fac6c284eb214216942c68fff086a341c87691e6808f05346c0801d1afe000c03780bb1b0e01e40238b6d1ede04dc6c280fb0216351a03cc14d003a) (ReplayFast.packedGroup 6 0x90c0af40878236021c058411b8252101c24c900b21f902be77387430e9e414422983f100a20e342a08b9c810f021c09f8089015d03ee0d08851023607e407d41278e6a1aa208dc1a110a203ec06181a1023631e407ec49107ea0e340ec40fb82360e340d0812701fa03ec1fa849103b3045c724412782360764094411b823621440d0411b8342046c0fc80c30a722c4472481f50e86297462f411b823614e41c681a100f20364093809d0806078c02881c48237068408d81f703f3030c63d41f781860fc429c838d162239243a181f51ea2317a0fac3fd011e3edc0cc851b0e25046e0d080d9071a01440e283f1007a0e347db84350732046c3a141a182a2302c0a881a11829078e0cc906b0aa61c4a0d0ce7903c5022e1fe900a811306840448663011507c62a0825b034d07be2a082590ac107b61db82b5004245fc864849909ed07a606281bc83cf030c5ec41e3837a077e06280c317a907662a0838d0a0e2c043a18d0101b107562f38635052d07461358296839b0d3406e408b811614420e2c447019d070e00b8023054a3d0a0e0c3f1071e1cac29e8734837b000c03d41bb8a82096c2dd8886836f302445a41b19262351a0d6cf11211d06ae6a48d091e2e3642022cc7918ea317c022814c808f171c1fe867d008d069e2dd856c83470e345a341938dfa09540c94199811e127c1f041958692059a060c01907fa05742a5835d01823f6a0c9c50302cd002e1fe800a8323023c13240478bd226bc1ed8757008e139205fc553036100166c3800187ee09bc3db825b000a000405f418f894e12a48528fb88317034c0478c0d15ea1e4c0a64183800604520b6ca110e8505a654f8bfe81df0fdc07740d582f2035202fc4a100bd006e014801a82cf38e400c41638d4600620aec5c50031036e0c380da82b3351c7d5893082af09bc3aa4155a2861d420a8c0c50005053e0a580aa803b0074270408391fe020c55d4007800e22820a5c0071019052600384f2828f001c6b94145800e2c620a0c007194904fe0038bbe8277001c59f4139800e2f7209bc00718cd04d60038c368267001c6ce412d800e3602095c0071b3d04a60038d98824f001c5be4125800e2f2208fc007186904560038c228223001c6e8410f800e3702083c0071b9904160038dd481ff001c5d740fd800e34d207dc0071a6503de0038bf481eb001c62a40f3800e342a076c0071ba5038e0038e0081bf001c6fd40d9800e366a06bc0071ab903460038c04819f001c6a540b3800e37aa058c007192d02be0038de6813b001c6c64087800e2f0203ec007186501ee0038c0e80f3001c63b4077800e333201bc507006d01b602c8f02806f39243a5882322dd00ae200849907c1009e047849f006d007631584de8023478c856908c800f001c2078002801b0ad40358017004610046fa8c0703220c2c3fc80f68017127c0c9850c800f003401381ab000e00340058bff016e2fa41f58027002200ac60a801d01f610543b388110e8a08645f7401d8056001c0058bff0e6600745f7400b8016009c0d5800c8017001c00680b717d20fac0a6800b17de05d40158c15003a304c07d905a803b001c60a800d016e2fa41f5801d181a009c57a80110a72482c06c8435182e16cc820402b801a4874013400b800e003405b8be907d600441c6802b182a002c60980fb092e444a005c007001a02dc00e8c0d005630545f4802715ea14e406c800b182d009e0038c110022103c0138075182a01b460980fb01ea0042036c00717d20074606806d10162ffa036c3eb0022125428385bd0a821cb2013c007182201b46098007081e00640138c1680db001c6088007003a3034200840f0032305c1f4800d011600444058bff005602745f7402b8c9200360038bd5001a001c60a8011081e01d48a98be8801b00340038bd5000e103c00c8c1707d20044020802b1826196402a918d09de16e433a806d0eda1f6c3af80b105c900ae24c8076801b001c2078019182e003460980071822009e0768010801b001c008840f0032305c6088bd500820074606880b023e2ffa003c011004e00ac059800700aa003401e807b20ea068401e840f0e0e36ac277903f1f521d9c0da87451aa20a1c1cc402b801a126429c802b080e22cc03d808b2416183c38983e08057003424c80070022009c0158e7f0c564322003c693081e00440138075001a00f429c807b034201f405980070b5e3fdc20a80d1086a1d94281906b1fd23ed470f8655010e127403c80af0a2a42ca057c01d20ea364a043cb27171629945a9407d881e01d401e85392416197421a808901ae1c0c7fb407b881e00440138aa480f3103c2e6402b803a364c7b18d94804f103c00c8027001a19640438054804f00340088027081e006401e920b016e196421a80d700aa01f47fb4027801a103c00c801d004e365432c864d21923efc7414027801a126400e8011004e00ac63a80778cb2450c02a8767231900ae1f48665029a00f40158051019d00ae2078019187a196412b80550b72038a013c3e9001a19940a6801d0022103c462802718ea0a6432c8e0b08c5009e204801923f60db413d8229215100360158027002200f405b8ccf07d6003483a8da4801b00ac01380b7199e103c00c800c805700ac0138011007a01dc0599075081e03cc6d540778056009c008840f0032))) (q (q (ReplayFast.packedGroup 6 0xbc432873301860114030800f005e031406183fd17aa31cc0a183a5019243ec21a9055071a00f463a8b3907321d0c3a7905108a60fc470f8e23048a2e72023c00f009a00bc03080c50186050c2f98047076e118436783b11d66058c15a8725091611343ea83b90386455c17d8912808f00bc03085f3001e031406183fd00e202245ea8047007a31ca023c0c3018a2f5463a85f310ca43841fe8143011602fc02386d9206e08bc1568ec30e7e41a2044c04d03360aa4249913d10da025a038c00f00c200bc0618c7310ca1ccc0618071008b011463e4071818a030c87d843517aa31d401e8071073100be03080c318e6003c0178061018a030c1fe80af02ba45fc06d8088810f05742a59039009a061c06986cd010e464c79280e5031e080c573824903e6478428b81b91d1902260ae854b009a050c0508c7b17aa053463a803d0e6a34543a180eb18f202241cc916118bd03ae0ae854b0286067432c81cd0db6079206dc4930cb60302017c061018631cc06d855500c2003c06180a1001631e40ef801f81fa31ea005c04d07fa050c0ce87710896002c88882ab1f6a437428d8669005e171c0e6801f03c9036e03080c318e6003c03080c50186050c87d81a9086a31e41c68bd5007a31ec1fa8491022e0e62044c49107ea05f418181b502b61c3438787530de606b48244087a072036c8cd88c11c59018603c812d003204cc04381470006018403d4087834a003a039c0031db5018601e806080e3022c3a140618a0e07ba01dc38d1d4d003e01d8d07001e0064038815d22fe00ec0448071001e00640ae807322fe018401d854b1afe14441fe804705a608bc097805480e3003c00c80c300e101ce01d800f00320574061917f00e2021c68380610076003c00c83fd0a9620b40398199011335fc01d800f00320ff40ae854b0e6a1b8401a408780763612039c03b1a8d01c601d8c7280c3003c030803b003205744aa83bd1815018601d800f003201840628bf080c300ec007801907fa05742a58061018a45fc61080710e6a09b46124071833245fc0438c0102e630841d18c2680c300ec0078019018a079a01dc00f00c200ec00c83fd02ba152c8bf808900e21cd468440718dc21d0c0c988b48077003c01d806100e615f40b98ff30dca1b742a5801907fa05743708735007a01448bf8b291de201c40758d8f003205748bf857d0cca196437a8d7d0662359a039c00f0076018400c815d22fe030c08780190186152c288801902ba45fc01e805118ea091c02386d900aa130c039403b81f600ec030800f003205748bf8d0f0216152c0ae801907fa40e400a803d00a214e46868b2f044a1cc467b8185011e05341f08261031d042e00c83fd0a9606643328cf71a1205340bc83c881f700ec00780898112006201dc0610216003c00c815d007645fc5948d8f00320ff40ae854b0e6a03ec3a18113079100ee00c83fd02ba152c0cc917f007605cc7f986e11c3a06aa085c061001e00640ae80c322fe042c087cc7500320ff40ae854b0e6a1d0c7738c78821731ec00c83fd0a96066462f835305c903ee00c83fd02ba152c093406180c2003c07d801907fa05742a580c522fe2fcc082cb610e6a09543a1861302cd03ee0078019018a030c5e84087877a1082030c00f00320ff40ae854b00c215f44aa80c5010e05cc5948ff30dc21cd407d83b7185903ee00c815d07fa152c7f986e10e6a031432c801902ba45fc37a8c30810f077c00c4061801e01840438019018a035e5948c10810f00641fe815d0a9610840cc80c502e63fcc3708735076e30bc45c8c0280c3003c00c83fd02ba152c030801907fa05742a580c5018645fc5ef837517b501860cc80c501862f4c5f080cb22fe2f6c1ec81750cca2f5a01dc01907fa05742a5819902e61cd4909400f801e361c0078d07034203ec043800f0076018406b854104b635fc1db901d1b06069c02a40d7806a1b8404585af0a82096c2b68d8280c3101c24c81ed1afe024460488b520161b8201dc40700a2042c3708e1f1c3a04fc08381810076118440580d70f9e06bc7d081f1020900ee01d810f02360e3c1f8848f00c104fe70e8e1f0932046c4058e8301ae05cc0d787ce8237402c087410b807639c2045c4070366022a043c00f1a0e003c6c281a1001e021c07d83f50216024460488b50dc21b9c6c18e430302234408d8541076e1ee46bf411ba03a0152085c11b02e6042c394411b904a2db40fa410b8142479a07dc087001e02a60618c72810f04b4007c00f1a2202a4043800f015e2ca46d280af03da155c6c940af818631f2054c00f1a22021c00781a1018631f46d5882d1652369429c8b8f03ea3542043c133001f021c00781a110a202260618c4c810f03cc007c1a110a2003c07d84070342021c2568089076e118415a83b11bea1c9429c8f43027a36bc242848b05c20bcc7a44089818639243a1874f080e31d482884532012317c0858d5a810f021c0f680c318f1021e0618e490e861d3c70f874b104614e401e838d00a231d463c8b1120a207d4229804718be38bc02a80cb035e15042dd86c1209208ec723400f81f6068404380891016033c24a8177001d02260d080fb010e027420380ae810f021c094880b080e00f41c6805109323a0c45981af1c9214e43a180891c3e387409b80cb0d820144054904d0786) (ReplayFast.packedGroup 6 0x5e401f802b07ee36147f986e11c3e250a038c03f00ba2994377871b0e1606d406a814c80bb00fc0158fab00ba00fc01c893100a200ac6c18da3071a03c202ec005235601743328d1080bb00fc028802b000a14fc68781a31a0d00fe002805d01ee047c0158071036a034408a91d3007d01c600081350a8e09bc1fb80ad0dee045401d91d300fa19940a3405d982601746068081182a0fe41db807f084212ec05d807f181601041c6805d005630440388ee303150206000802a80ff00145f740618116305202ec059005647c47b4802b801e00ac6d3800f1b5a0184007805d089e020403f81b51aa5020612b825b05ca36c2015c00f005601760028d12807f18dc0a3402b801e00ac6a98061001e362431b803f04ba3fca01fc0d3030e013402886e50dba1d1c475402b80c2003c01c8051044a36b2010c03912621b9436e86e11c3e00141f88ed31c52175a00ec2b500420072002c02b000a003c137812a805700fc000803f07ee00ac00280870132044201fc005006b003c095402b800a021c0288019005600d437086e51c3e1d1c0538e231e1206bc05980e31d06037c77380ec806b001400c8ffb01be19940a38b3301d900ae002808707ee23dc37786e31ff60264083808707ee23dc37786e3000a00fc3328a1b028d007675982b509fa00aa002c035000a003c05085ff003900d60078d89000b00142c48086800b001400780ae803b001404383f711ee1bbc3718034800b020405183fb12aa0174002800f0142029413e85ff093212b42608db5017e1abc05a8473003902fe27284df037e076c791847102e626a44d389ad13562de41ab904b029102d635786670c560792052c9a503a60774868890b0919028e02e80051b090176040800f014645fc1fc8df500ba00140438dad07ee030202ec0bb1d063acc864805d03921e8c8ab40a3800a003c04380a30b123652051c3f10aae058404c405d9d06432423081d70621001602e80a31f6e110c2248825001e36245b680051e360644052405d81463edc21a805d0cba40c40a6405d816a028c7db8443086a127c0c690af098a003c04080870e4e015433a805d0b96159420e819880bb1084842838d00a242445588acd15761d0c263805c816b028c7db8435001e02fc2748ef0814705cc043882d001e354c0518fab1fe5028e08680868103031c0438081001e0edc05a8d888103028c0b8817302fe3edc24f814d001e46b432e8db504fe015423d808103b60ccc0b540a3818e028c0078d888147031c0518087053a0edc0008dc6818f028c043800f0b1202fe73c8db08147021c05183f7017e03061378098817f028c1db80a587ee003c04380a11afe43143ab86f7014902d66bf8d830a2606041d540a3801e028c6c480af9652369a051c3b7001e362400780871b2a13a41e44099807e23dc2cc86ef0dc61d148d08ff2812f16d48b84087837a03146058151010e035a047c73b1d29021e0478099010d023e0a88c1523be021a045cf6b2275021e0f48061801e305a022c49501361bac3b1402f811a088a014c3f502fa028a001c0910006031a00ac6f70075003e00780150806050c01490e108c20114043402980523614030802f011600e402880a1001e021c00a83b702c6002c0148d83044a351a030c00f010e018400a408b810e03140148c0a810f00a40178091014211dc0c14029801e050c00a8403010e43842308029008b0edc0228df5136a3acc24584a3089a145480e875b0bdd02267b7804d077211840a189b51d660ad42459157089a1f540e1862d04ce0a42043c02f002a003c01483b702c6021c0308089011601440208d51044a36aa045c0a1076e058c0058da4811300bc4288087801e00bc00a802900c20edc050816300160314038cc1317fe1864608406182861b341db84031bea14e40b282bf051d00a600c802f0122000c5524015805e00540308029018a171c0ae8d871816015401c81ba80c304b4014c01502ba018200ac539002a35fc00a809700e2152c00c83fd005e003c39a86e1005215f44328c0b007206c46c1402980e200641fe854b005e025c00a87350dc234540078143207202fc60580390052196c04a80870fa100a601c8029011e1f4404a40298182059c36d811c802b14e404580710a9600641fe9039005e024400780a10286058c00a90e110ca013404482b90f9a10d40ea80290ca617bc0cb867d009e145c06e862f0d7e11d47d0402983aa09ac39f866b052e04243008029090e136c1f0401580e200641fe800f0286022c0178015012e152c81c80bf016a196c05740b5802a003c01980ae811f00641fe854b011e1b3405a81d0815f02446c88b731b1e048c6064033818202bc0198166817f050c0ce87710896196417487f105ae33ec24d848703d601340a940af8182059c0ca8344811701c4045802e812f01c406280188117152c00c83fd020901c6050800f005e02440308151018e002c1fe8d871b0635fc60580711b0a022c37081b680e300bc24881c10dc24562030c02f001e05440308e791b26028460a83c9001636940bd818501f23542005c14310ca06a40054061805e011e0488eda808b0edc15a80170046050c230848b05363b140e987c6805f00bc030800f0286011c0ae85c7008a0edc23086cf1d660ad42458309089a1f5416b8f48808b0184023815d001e)) (q (ReplayFast.packedGroup 6 0x26d48df8014800b005c01180c30056005c01f8003003e0014016825b02f6021401f40058006005c01f801f0e6600bc01a802b0876010c00280571d3d001600b802f00d1000e00b8031008a000c00b80230092197400f800500520c3480e804f08de2692002c041029a002400281790059012600b8049007d013e022800303a61cda024c0450cb2000a022c0170079000e00b803d002e000c018c02b005f005c02840038006005c006c25b000302440004003802e00fc00183fb093222cc0068665005e04c46be402f805e000c33280310092005c0148055005a1eec0b1815d03a6078471784750dfd00362b3800c80630fec02d80e506ce4342017c0030aea0fec24c88b321f2003632f853907f612641f0800d0a59000e00b80028047001c00bc0bd016e01e403b812b017200bc03d8039009e02740968017123603cc39980cf02f6011200bc02f00ee013c04e83ef071e04b400b807300460da412b81470a8e0a0c067849500621d640798747072d013e03b8023002e071c027402f805e02dc03c402f8046005c03b81c7005e013e03381cf0d16128c73f402f825206f403b84991cf6114c095809d025a05545c3402380ee23140e384e308c2072c05c807b0252114c0274017817a01cc32c80b9005e019c011801708a601dc02e807b009e04a202ec1c7094a072c0b7895d1181013e067812b013a12542f68b86805f04b403a8659005e01fc092402f802e01dc096807508c2017c89081c72232023402e804f0a4200ba027c229005f013c7744017838e446403b80b90812138c340807d0a72005c89080bd04f608a41da83bf01ce120a00bc023002e0194031802f027a212a03fc08d016e14a40a2804d01fe2ca409d407d838e3e9405e80b900f602dc21a840909c2123c80480790252033c01c817b012a45cc3734077817a0064039c075025901c605e803a80db1e2426a406b818600aa034c25b0055018612b805100550176204861680b302dc028c0c3000d012e72485ab0e850006000902c808f0004592403f8002334a01ec001199d00ee0008be8806f00045934035800232da016c001198100ae0008c3c8053000466a40218002338a00fc001199100760008cd0802b0004665400f8002336a003c00100ed001612d9002800300040028007037a00dc09640078186001a000c00f000231fc00780c3025500262838fb7086a0e743cc8008800f003c0008c7f000231cc0a8800117aa00dc002c007026601cc90e8005025100361e98784800f030c0008c7d000a000463c80c5001a003c0008c7f000e09bc2a38051000231ec03680970029001e0078007000201b463a4007876e0072002c0050186001a002c007018a0014010800117aa007c0008c728043000463e800f000200840028c7a8043131401580070002008400a8c750d2619d427683f9076e020a010c491007e00aa00ac05515b631d2003c001000e01e2004c50722dd001e01080350142052c0168133000a024c06c8147002a033c003817d005200248144015806a151c050814b002a0082016c0350a8e02840a58021005a005601a83f70e6606f406c8051025a0054055402d837a00b402880d900760712010c021028e03cc01680d9007a03643be8723025900f6077803480770e340964021833e00d41fb80a11e5e04cc096853f005a06f406c805100761bdc0a74005805a00840008005001e050401e81370e6603d44058f6d016100f60008021005a001402381391ede02c402c803c808f0084016800500a200f6007800102820fdc1c6826f0a8e3e4c758402d804200141c6804707ee00b432480f30242033c24a80cb02ee0d548db8146805b00840238005014204cc29f804b005a033c399818904ee03cc1808ee70e96027c720814b007900b60108133000a054403d80470a7e0e341fb802c808f008401a403d84aa093a010c0c3004100b624a8f4f0eb100860108005005a0004028804718be125401e40478e66202c626808f18e900f60028021007a00b41fb838d008e35d41cc4047800a0004010802d086a10ec6268001028621348d38c74805b003c015c00118fd0086062800d80022f52002c12d01520006006800502a200ac00088651b0500060a8802b000a1ccc0068001007205640104005801a0014683400d800216240104001800a05445f7800102a200ac00680210aea00b41db846115b60ad475989b50286008c00b844d09160b5c43481031152074c273402d8042011c02e802d086a01842c190c4805b011c02081510056008439990fb005a226404d86e10e9e4314030c1511819011e0a88c0a801b05440234001800200340a8802b000a2194688400d801a008400085891b0d00360a8800517de06f40a8802b00420fdc6058539182a3044020853f00c20464606814d076e00340b4400180020086007802102a2305a010cd89004200146898151005600d41db82b5002e008c7598461028626d4245844d00d22b6c16b886902061e8c3b5406982a200ac01a83b7056a01ac75984610286122c76e83fb1bea02442f2881708c2050c24589b5056a01a403580891e920724080911705ad00860028d1302a200ac02e8d950e662e446d38b950042354a02ec15110ca00aa01fcf0b1f8500ae02e803f0b1200aa02ec05d1a8e00fc01583f702ae001444c86371a0d017602e80711aee) (q (ReplayFast.packedGroup 4 0x1c006806a80130004003803d018a030c002802b00221554005802904b6456470c80088023004401e80010ee20b5c32c803e802300f400080070286000c2258487091a0edc00d804d2221002629f90108003007c0008051001200aa000c0010079003e062800e8003007c003806b002200fc0008007007e030c0344011800600d40a88005003a005c3328010802f00dc00380510056005c00a83f922fe009c016866501c2053200bc0531f1e470c3e680e9049617da008c0610299003e00b80050052003c00f838d0095003e0028029007e005c003800f15b60082007c00500520144015803f002e001c00783f30922098401083f9076e42fc02a84ed0cea007c2a3838d0aba01b401a845300220eb2010c491109a0052007c051005600fc003801700520014248884d00720534771838d030a095c04d86e71c8608040108adb001d005e001801c800b01c403d4003802e01440158003003e0014004cb290069001600b80050046031401d801f00a200ac0018733028600b424a817b00120edc00a8ef1087210dc016804700a200ac7f983050dd21b8437285030a0a390470e874f0dba12042eb8ed3029a08cc1188527019a01841089199211d002600b800500a200ac0018733005a05ec00f8023018a00ec0b180291fe63bc437084350e9e) (ReplayFast.packedGroup 3 0x5001204a4001805900f2000459480f280070014096400180060004096400380b201e400580090032050c00181290256036400383f3009a196c74e81470026033a005c019086a000c004805900f204a409580d9025a05b48484007825a001c0004009825a000432c80010006001e037802500a9000603a8000800b02f4000c0070012003c000800b007d00060ae800722fe000c00f805100560034000800702c60ef400281430065003600f80070012003c006800b007e001c1fe8adb23e600160028051005600240018015003a05340c28b2a801b002c32d803e8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31762 : (runProg 6 (evenMask 217) (s31762,get4 s31762 0) p31762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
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
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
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
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h72 h80 h82 h85 h88 h98 h102 h108 h112 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4146,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z926 82),(R Z5376 u36 36),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u101 Z1995 101),(R Z6769 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u126 (R u121 Z2973 121) 126),Z7810,(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩⟩,⟨⟨Z181,Z4356,Z181,Z181⟩,⟨(R Z1199 u88 88),(R Z5667 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2269 108),(R (R Z6981 u24 24) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3247⟩,⟨⟨Z504,(R (R Z4564 u36 36) u112 112),Z504,Z504⟩,⟨Z1447,Z6009,Z1447,Z1447⟩,⟨Z2537,Z7183,Z2537,Z2537⟩,Z3433⟩,⟨⟨Z689,(R (R Z5014 u36 36) u112 112),Z689,Z689⟩,⟨(R u80 Z1635 80),(R (R Z6470 u24 24) u88 88),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2815,(R (R (R Z7644 u24 24) u88 88) u98 98),Z2815,Z2815⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4198,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z5439,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2058 u102 102) u112 112),(R Z6839 u98 98),(R (R Z2058 u102 102) u112 112),(R (R Z2058 u102 102) u112 112)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z300,Z4426,Z300,Z300⟩,⟨(R Z1331 u18 18),Z5747,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u101 Z2313 101),Z7010,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3281⟩,⟨⟨(R u91 Z558 91),Z4608,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,(R (R Z6121 u24 24) u88 88),Z1503,Z1503⟩,⟨(R Z2645 u116 116),(R Z7252 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3563⟩,⟨⟨(R u80 Z712 80),Z5091,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1786 u36 36),(R Z6496 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2852,(R (R Z7666 u24 24) u88 88),Z2852,Z2852⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4270,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1051 21),(R Z5481 u112 112),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z2140 u44 44),Z6893,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u72 Z392 72),(R Z4474 u36 36),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1382 91),(R Z5776 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u126 Z2374 126),(R (R Z7056 u24 24) u88 88),(R u126 Z2374 126),(R u126 Z2374 126)⟩,Z3317⟩,⟨⟨(R u80 Z603 80),(R Z4652 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u126 Z1542 126),Z6203,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7285,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3620⟩,⟨⟨(R u80 Z755 80),(R Z5153 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u37 Z1878 37),Z6572,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u52 Z2876 52),(R Z7733 u98 98),(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3887⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4310,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1139 82),(R Z5548 u36 36),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 Z2201 108),Z6921,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u126 Z3202 126)⟩,⟨⟨Z460,(R Z4528 u112 112),Z460,Z460⟩,⟨(R u27 Z1399 27),Z5863,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2430 u112 112),(R Z7132 u98 98),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3372⟩,⟨⟨Z647,Z4690,Z647,Z647⟩,⟨(R u91 Z1585 91),(R (R Z6450 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2778 u38 38) u62 62),(R Z7359 u98 98),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,Z3668⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5214,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6726,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u121 Z2935 121),(R Z7761 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4156,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z931 82),(R Z5381 u36 36),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u101 Z1999 101),(R (R Z6818 u24 24) u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u126 (R u121 Z2977 121) 126)⟩,⟨⟨Z191,Z4368,Z191,Z191⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5689 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2273 108),(R Z6992 u98 98),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3258⟩,⟨⟨Z509,(R Z4572 u36 36),Z509,Z509⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨(R u82 Z2574 82),(R (R Z7229 u24 24) u88 88),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3441⟩,⟨⟨(R u80 Z699 80),(R Z5020 u36 36),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u80 Z1651 80),(R (R Z6474 u24 24) u88 88),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2829,(R (R (R Z7650 u24 24) u88 88) u98 98),Z2829,Z2829⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4222,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z5450,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),(R Z6846 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u108 Z3090 108)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4438,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z1350 82),(R Z5756 u36 36),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u101 Z2322 101),Z7022,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3285 u62 62)⟩,⟨⟨Z579,Z4620,Z579,Z579⟩,⟨Z1511,Z6169,Z1511,Z1511⟩,⟨(R u52 Z2652 52),Z7257,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3572⟩,⟨⟨Z716,Z5104,Z716,Z716⟩,⟨Z1791,Z6512,Z1791,Z1791⟩,⟨Z2856,(R (R Z7677 u24 24) u88 88),Z2856,Z2856⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4278,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1060 21),(R Z5490 u112 112),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u108 Z2155 108),Z6900,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u126 Z3187 126)⟩,⟨⟨Z406,(R Z4486 u112 112),Z406,Z406⟩,⟨(R u91 Z1387 91),(R Z5782 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2386,(R (R (R Z7108 u24 24) u88 88) u98 98),Z2386,Z2386⟩,Z3323⟩,⟨⟨(R u80 Z608 80),(R Z4659 u112 112),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u126 Z1546 126),Z6216,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7334 u24 24) u88 88),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3637⟩,⟨⟨(R u80 Z760 80),Z5171,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 Z1883 37),Z6606,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2899,(R Z7739 u98 98),Z2899,Z2899⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4322,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R Z5601 u112 112),Z1148,Z1148⟩,⟨Z2209,Z6926,Z2209,Z2209⟩,(R u126 Z3206 126)⟩,⟨⟨Z472,Z4536,Z472,Z472⟩,⟨(R u27 Z1403 27),Z5961,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,Z7140,Z2434,Z2434⟩,Z3378⟩,⟨⟨Z666,Z4700,Z666,Z666⟩,⟨(R u91 Z1592 91),(R (R (R Z6454 u24 24) u88 88) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2788 126),Z7371,(R u126 Z2788 126),(R u126 Z2788 126)⟩,Z3691⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z5251 u112 112),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 Z1961 37),(R (R Z6736 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2940 121),Z7771,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4166,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z935 82),Z5408,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6823 u24 24) u88 88),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z247,(R Z4394 u112 112),Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5712 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R Z6998 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3263⟩,⟨⟨(R u27 Z522 27),(R Z4580 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1494 u85 85),(R (R Z6056 u24 24) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2597 52),(R (R Z7235 u24 24) u88 88),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3447⟩,⟨⟨Z703,Z5072,Z703,Z703⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6485 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2837,(R (R Z7655 u24 24) u88 88),Z2837,Z2837⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4230,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z999 52),(R Z5464 u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u121 Z2109 121),Z6855,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3105⟩,⟨⟨(R u72 Z334 72),Z4452,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1365 27),(R Z5767 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2336,Z7029,Z2336,Z2336⟩,(R u126 Z3294 126)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4630,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1525 u62 62),(R (R Z6188 u24 24) u88 88),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u52 Z2660 52),Z7264,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3589⟩,⟨⟨Z735,Z5116,Z735,Z735⟩,⟨Z1814,(R Z6540 u98 98),Z1814,Z1814⟩,⟨(R u52 Z2860 52),(R (R Z7685 u24 24) u88 88),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4290,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5503,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2168 u98 98),(R Z6907 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u126 Z3194 126)⟩,⟨⟨(R u65 Z434 65),Z4502,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1391 91),(R Z5798 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2395,(R (R Z7113 u24 24) u88 88),Z2395,Z2395⟩,Z3333⟩,⟨⟨Z621,(R Z4670 u112 112),Z621,Z621⟩,⟨(R u27 Z1559 27),(R (R Z6246 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2738 101),(R (R Z7340 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3644⟩,⟨⟨Z776,Z5179,Z776,Z776⟩,⟨(R u101 Z1895 101),Z6714,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7745 u98 98),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z4058⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4332 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1167,(R Z5612 u36 36),Z1167,Z1167⟩,⟨(R u108 Z2252 108),(R (R Z6971 u24 24) u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u126 Z3210 126)⟩,⟨⟨Z488,Z4544,Z488,Z488⟩,⟨(R u91 Z1423 91),(R (R Z5981 u24 24) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z7158,Z2449,Z2449⟩,Z3385⟩,⟨⟨Z671,Z4718,Z671,Z671⟩,⟨Z1603,(R (R Z6458 u24 24) u88 88),Z1603,Z1603⟩,⟨(R u126 Z2797 126),(R (R Z7634 u24 24) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩,Z3708⟩,⟨⟨(R u82 Z913 82),(R Z5294 u112 112),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u37 Z1971 37),(R Z6754 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2946,Z7785,Z2946,Z2946⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4180,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z947 27),Z5431,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6828 u24 24) u88 88),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4410,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1326,(R Z5718 u112 112),Z1326,Z1326⟩,⟨(R u101 Z2304 101),Z7003,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3271⟩,⟨⟨(R u91 Z550 91),(R Z4594 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1499 u85 85),Z6070,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2639,Z7242,Z2639,Z2639⟩,Z3517⟩,⟨⟨(R u80 Z708 80),Z5084,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6490 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2841,(R (R Z7661 u24 24) u88 88),Z2841,Z2841⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5469 u36 36),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2134,Z6869,Z2134,Z2134⟩,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4466,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1378 91),(R (R Z5771 u36 36) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2353 u38 38) u62 62),Z7044,(R (R Z2353 u38 38) u62 62),(R (R Z2353 u38 38) u62 62)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u108 Z595 108),Z4638,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u126 Z1536 126),Z6197,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7271,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3614⟩,⟨⟨(R u80 Z751 80),(R Z5128 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1851,(R Z6562 u98 98),Z1851,Z1851⟩,⟨Z2867,(R Z7691 u98 98),Z2867,Z2867⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4298,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1104 21),(R Z5525 u112 112),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2195 u44 44),Z6912,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z447 65),(R Z4516 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1395 27),(R Z5851 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2407,(R Z7118 u98 98),Z2407,Z2407⟩,Z3351⟩,⟨⟨(R Z640 u5 5),Z4678,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1570 27),Z6261,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2766,Z7347,Z2766,Z2766⟩,Z3661⟩,⟨⟨(R u80 Z809 80),Z5187,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1899 101),(R Z6721 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),(R Z7756 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4348,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5634 u112 112),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2259 108),(R (R Z6976 u24 24) u88 88),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3234⟩,⟨⟨Z497,(R Z4556 u36 36),Z497,Z497⟩,⟨(R u91 Z1428 91),(R Z5992 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2490 57),Z7177,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3403⟩,⟨⟨Z679,(R Z4911 u36 36),Z679,Z679⟩,⟨(R Z1629 u16 16),(R (R Z6462 u24 24) u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2808,(R (R Z7640 u24 24) u88 88),Z2808,Z2808⟩,Z3722⟩,⟨⟨(R u82 Z921 82),(R Z5342 u36 36),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 Z1985 101),Z6759,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2954 57),Z7803,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4148,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z927 82),(R Z5377 u36 36),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1996 101),Z6770,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2974 121),Z7835,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z184 72),Z4358,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1200 u85 85),(R Z5668 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6982 u98 98),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3251⟩,⟨⟨Z506,(R Z4566 u36 36),Z506,Z506⟩,⟨(R u21 Z1455 21),Z6030,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2541,Z7187,Z2541,Z2541⟩,Z3434⟩,⟨⟨Z690,(R Z5015 u36 36),Z690,Z690⟩,⟨(R u80 Z1642 80),(R (R Z6471 u24 24) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2819,(R (R (R Z7646 u24 24) u88 88) u98 98),Z2819,Z2819⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z5443,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u57 Z2067 57),(R Z6840 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z317,Z4428,Z317,Z317⟩,⟨(R u82 Z1344 82),Z5749,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2316 101),Z7011,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3282⟩,⟨⟨Z560,Z4610,Z560,Z560⟩,⟨Z1505,(R (R Z6122 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u52 Z2648 52),(R Z7254 u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3564⟩,⟨⟨(R u80 Z713 80),(R Z5095 u112 112),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1787 u36 36),Z6497,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2853,(R (R Z7673 u24 24) u88 88),Z2853,Z2853⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4272,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1053 21),Z5487,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z2144 108),Z6896,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4476 u36 36),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1383 91),(R Z5778 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z7059,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3319⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4654 u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1543,Z6210,Z1543,Z1543⟩,⟨(R u37 Z2712 37),Z7286,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3632⟩,⟨⟨(R u80 Z757 80),(R Z5154 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 Z1879 37),Z6580,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2887,(R Z7735 u98 98),Z2887,Z2887⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4312,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1140 82),(R Z5550 u36 36),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u108 Z2203 108),(R Z6922 u98 98),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u126 Z3203 126)⟩,⟨⟨Z463,Z4530,Z463,Z463⟩,⟨(R u27 Z1400 27),Z5870,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2431 u112 112),(R Z7136 u98 98),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3373⟩,⟨⟨Z651,Z4692,Z651,Z651⟩,⟨(R u91 Z1586 91),(R (R Z6451 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2779 u38 38) u62 62),(R Z7361 u98 98),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,Z3670⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5215 u112 112),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1958,Z6729,Z1958,Z1958⟩,⟨(R u121 Z2937 121),(R Z7762 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4158,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z932 82),Z5403,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u101 Z2000 101),(R (R (R Z6819 u24 24) u88 88) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4378,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5692 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z6993 u98 98),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3259⟩,⟨⟨Z510,(R Z4574 u36 36),Z510,Z510⟩,⟨Z1476,(R (R Z6053 u24 24) u88 88),Z1476,Z1476⟩,⟨(R u82 Z2585 82),(R (R Z7230 u24 24) u88 88),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3443⟩,⟨⟨(R u80 Z700 80),(R Z5038 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1654 u88 88),(R (R Z6476 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2830,(R (R (R Z7651 u24 24) u88 88) u98 98),Z2830,Z2830⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),(R Z5454 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2100 121),(R Z6847 u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u108 Z3094 108)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4442 u112 112),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u82 Z1353 82),(R Z5757 u36 36),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2325,Z7025,Z2325,Z2325⟩,(R Z3288 u62 62)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4622 u112 112),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1512,(R (R Z6185 u24 24) u88 88),Z1512,Z1512⟩,⟨(R u52 Z2654 52),Z7259,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3574⟩,⟨⟨Z717,(R Z5108 u112 112),Z717,Z717⟩,⟨Z1799,Z6513,Z1799,Z1799⟩,⟨Z2857,(R (R Z7679 u24 24) u88 88),Z2857,Z2857⟩,Z3859⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4282,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5491 u112 112),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z2156 108),Z6901,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u126 Z3188 126)⟩,⟨⟨(R u1 Z411 1),Z4490,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1388 91),(R Z5783 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,(R (R Z7109 u24 24) u88 88),Z2388,Z2388⟩,Z3326⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4660 u112 112),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1547,Z6221,Z1547,Z1547⟩,⟨(R u101 Z2729 101),(R (R Z7335 u24 24) u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3639⟩,⟨⟨Z765,(R Z5174 u112 112),Z765,Z765⟩,⟨(R u37 Z1885 37),Z6618,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7740 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4324,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1160 21),Z5604,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2211,Z6927,Z2211,Z2211⟩,(R u126 Z3207 126)⟩,⟨⟨Z475,Z4538,Z475,Z475⟩,⟨(R u27 Z1404 27),Z5962,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,Z7144,Z2437,Z2437⟩,Z3380⟩,⟨⟨Z668,Z4708,Z668,Z668⟩,⟨(R u91 Z1596 91),(R (R (R Z6455 u24 24) u88 88) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u126 Z2790 126),Z7376,(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3692⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z5261 u112 112),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 Z1962 37),(R Z6738 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2942 121),Z7774,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4172,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z936,Z5409,Z936,Z936⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6824 u24 24) u88 88),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4398,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5713 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),(R Z6999 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3264⟩,⟨⟨(R u27 Z531 27),(R Z4586 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1495 u85 85),Z6060,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2600 52),(R (R Z7236 u24 24) u88 88),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3449⟩,⟨⟨Z704,(R Z5078 u36 36),Z704,Z704⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6486 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2838,(R (R Z7657 u24 24) u88 88),Z2838,Z2838⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4242,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z1009 52),(R (R Z5466 u36 36) u112 112),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2112,Z6857,Z2112,Z2112⟩,(R u57 Z3118 57)⟩,⟨⟨Z352,Z4454,Z352,Z352⟩,⟨(R u27 Z1369 27),(R (R Z5768 u36 36) u112 112),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2342,Z7030,Z2342,Z2342⟩,Z3295⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4632,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u126 Z1530 126),Z6189,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u52 Z2662 52),Z7266,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3591⟩,⟨⟨Z738,(R Z5117 u36 36),Z738,Z738⟩,⟨Z1815,(R Z6546 u98 98),Z1815,Z1815⟩,⟨Z2862,(R (R Z7686 u24 24) u88 88),Z2862,Z2862⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4292,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5505,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2170,Z6908,Z2170,Z2170⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z437 65),Z4510,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1392 91),(R Z5819 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,(R (R Z7115 u24 24) u88 88),Z2401,Z2401⟩,Z3337⟩,⟨⟨Z622,(R Z4672 u112 112),Z622,Z622⟩,⟨(R u27 Z1560 27),(R (R Z6248 u24 24) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2740 101),(R (R Z7341 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3645⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5180,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1896 101),Z6715,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2917 57),(R Z7746 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4074⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4334,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1168,(R Z5613 u36 36),Z1168,Z1168⟩,⟨(R u108 Z2253 108),(R (R (R Z6972 u24 24) u88 88) u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3211⟩,⟨⟨Z491,Z4550,Z491,Z491⟩,⟨(R u91 Z1424 91),(R (R Z5982 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7160,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3386⟩,⟨⟨Z676,Z4720,Z676,Z676⟩,⟨Z1606,(R (R Z6459 u24 24) u88 88),Z1606,Z1606⟩,⟨(R Z2802 u102 102),(R (R Z7635 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3716⟩,⟨⟨(R u82 Z914 82),(R Z5317 u36 36),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u37 Z1972 37),Z6755,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2948 57),Z7786,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z5432,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u72 Z2044 72),(R Z6829 u98 98),(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4418,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1328 u18 18),(R Z5734 u112 112),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u101 Z2307 101),Z7004,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3272⟩,⟨⟨(R u91 Z554 91),Z4598,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z6080,Z1500,Z1500⟩,⟨(R Z2641 u116 116),(R Z7248 u98 98),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3519⟩,⟨⟨(R u80 Z709 80),Z5085,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6491 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2843,(R (R Z7662 u24 24) u88 88),Z2843,Z2843⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4258,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1043 21),(R Z5470 u36 36),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2135,Z6872,Z2135,Z2135⟩,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u72 Z386 72),Z4468,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1379 91),(R (R Z5773 u36 36) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2354 u38 38) u62 62),Z7045,(R (R Z2354 u38 38) u62 62),(R (R Z2354 u38 38) u62 62)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u80 Z596 80),Z4646,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1537,Z6200,Z1537,Z1537⟩,⟨(R u52 (R Z2672 u36 36) 52),Z7278,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3615⟩,⟨⟨(R u80 Z752 80),(R Z5131 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u108 Z1853 108),(R Z6564 u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2870 52),(R Z7695 u98 98),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4300,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1105 21),Z5538,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2197 108),Z6915,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z450 65),Z4518,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),Z5853,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2420,(R Z7128 u98 98),Z2420,Z2420⟩,Z3352⟩,⟨⟨(R Z642 u5 5),Z4680,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1571 27),Z6262,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2774 u38 38) u62 62),Z7348,(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,Z3663⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5189,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1901 101),Z6722,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R Z7757 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4090⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4350,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5637 u112 112),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2263 108),(R (R Z6977 u24 24) u88 88),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3239⟩,⟨⟨Z498,(R Z4558 u36 36),Z498,Z498⟩,⟨(R u91 Z1429 91),Z5993,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),(R Z7178 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3415⟩,⟨⟨Z680,(R Z4942 u36 36),Z680,Z680⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z6463 u24 24) u88 88),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2810,(R (R Z7641 u24 24) u88 88),Z2810,Z2810⟩,Z3724⟩,⟨⟨(R u82 Z922 82),(R Z5363 u36 36),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1986 101),Z6761,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2955 57),Z7806,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4150 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z929 82),(R Z5378 u36 36),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1997 101),Z6771,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2975 121),Z7842,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z185 72),Z4360,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1254,(R Z5671 u36 36),Z1254,Z1254⟩,⟨(R (R u108 Z2271 108) u112 112),Z6983,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3252⟩,⟨⟨Z507,(R Z4568 u36 36),Z507,Z507⟩,⟨(R u21 Z1461 21),Z6036,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u52 Z2544 52),(R (R Z7227 u24 24) u88 88),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3437⟩,⟨⟨Z691,(R Z5016 u36 36),Z691,Z691⟩,⟨(R u80 Z1644 80),(R (R Z6472 u24 24) u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2824,(R (R (R Z7647 u24 24) u88 88) u98 98),Z2824,Z2824⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4214 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R Z5444 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2076 57),(R Z6842 u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3052⟩,⟨⟨Z320,(R Z4430 u36 36),Z320,Z320⟩,⟨Z1345,Z5751,Z1345,Z1345⟩,⟨(R u101 Z2317 101),Z7014,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3283⟩,⟨⟨Z565,Z4612,Z565,Z565⟩,⟨Z1506,(R (R Z6123 u24 24) u88 88),Z1506,Z1506⟩,⟨(R u52 Z2649 52),(R Z7255 u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3566⟩,⟨⟨Z714,Z5098,Z714,Z714⟩,⟨(R Z1788 u36 36),Z6501,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2854,(R (R Z7675 u24 24) u88 88),Z2854,Z2854⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4274 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1055 21),(R Z5488 u112 112),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u108 Z2147 108),Z6898,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4478,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1384 91),(R Z5779 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z7060,Z2382,Z2382⟩,Z3321⟩,⟨⟨Z605,(R Z4656 u112 112),Z605,Z605⟩,⟨(R u126 Z1544 126),Z6212,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u37 Z2714 37),(R (R Z7332 u24 24) u88 88),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3633⟩,⟨⟨(R u80 Z758 80),(R Z5156 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u37 Z1880 37),Z6581,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2888,(R Z7736 u98 98),Z2888,Z2888⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,Z5587,Z1141,Z1141⟩,⟨(R u108 Z2205 108),Z6923,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u126 Z3204 126)⟩,⟨⟨Z466,Z4532,Z466,Z466⟩,⟨(R u27 Z1401 27),Z5874,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2432 u112 112),Z7137,(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3375⟩,⟨⟨Z654,Z4696,Z654,Z654⟩,⟨(R u91 Z1590 91),(R (R Z6452 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2781 126),Z7362,(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3689⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z5221,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u37 Z1959 37),Z6730,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2938 121),(R Z7766 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4162 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z933 82),Z5404,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z2009,(R (R Z6820 u24 24) u88 88),Z2009,Z2009⟩,(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4386,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5708 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6995 u98 98),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3260⟩,⟨⟨Z511,(R Z4576 u36 36),Z511,Z511⟩,⟨Z1483,(R (R Z6054 u24 24) u88 88),Z1483,Z1483⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z7232 u24 24) u88 88),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3445⟩,⟨⟨(R u80 Z701 80),Z5065,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6482 u24 24) u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2831,(R (R Z7652 u24 24) u88 88),Z2831,Z2831⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4226 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,(R Z5457 u112 112),Z985,Z985⟩,⟨(R u121 Z2102 121),Z6850,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4444 u112 112),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1356,(R Z5758 u36 36),Z1356,Z1356⟩,⟨Z2329,Z7026,Z2329,Z2329⟩,(R u126 Z3291 126)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4624 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1514,(R (R Z6186 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u52 Z2656 52),Z7260,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3575⟩,⟨⟨Z722,Z5114,Z722,Z722⟩,⟨Z1812,(R Z6536 u98 98),Z1812,Z1812⟩,⟨Z2858,(R (R Z7680 u24 24) u88 88),Z2858,Z2858⟩,Z3860⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4286 u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5493 u112 112),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z2159 108),(R (R Z6905 u24 24) u88 88),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u126 Z3192 126)⟩,⟨⟨(R u1 Z417 1),Z4496,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1389 91),(R Z5785 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,(R (R Z7110 u24 24) u88 88),Z2389,Z2389⟩,Z3327⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4662 u112 112),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1554 27),Z6228,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2732 101),(R (R Z7337 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3641⟩,⟨⟨Z768,(R Z5175 u112 112),Z768,Z768⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6684,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7742 u98 98),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3931⟩⟩,⟨⟨⟨Z139,Z4326,Z139,Z139⟩,⟨(R u21 Z1162 21),(R Z5608 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2222,Z6930,Z2222,Z2222⟩,(R u126 Z3208 126)⟩,⟨⟨Z478,Z4540,Z478,Z478⟩,⟨(R u91 Z1421 91),Z5964,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z7146,Z2438,Z2438⟩,Z3382⟩,⟨⟨Z669,Z4710,Z669,Z669⟩,⟨(R u91 Z1597 91),(R (R (R Z6456 u24 24) u88 88) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2792,Z7383,Z2792,Z2792⟩,Z3694⟩,⟨⟨(R u82 Z910 82),(R Z5273 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 Z1969 37),Z6742,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2943 121),Z7775,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4176,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z941 27),Z5412,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6826 u24 24) u88 88),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4404,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5714 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),(R Z7000 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3269⟩,⟨⟨(R u91 Z544 91),(R Z4588 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1496,(R Z6064 u98 98),Z1496,Z1496⟩,⟨Z2632,(R (R Z7237 u24 24) u88 88),Z2632,Z2632⟩,Z3463⟩,⟨⟨Z705,Z5082,Z705,Z705⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6487 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2839,(R (R Z7658 u24 24) u88 88),Z2839,Z2839⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4250,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z1018 82),(R Z5467 u36 36),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2117,Z6858,Z2117,Z2117⟩,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u72 Z380 72),Z4458,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1372 27),(R (R Z5769 u36 36) u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2350 u38 38) u62 62),Z7036,(R (R Z2350 u38 38) u62 62),(R (R Z2350 u38 38) u62 62)⟩,Z3297⟩,⟨⟨(R u80 Z592 80),Z4634,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u126 Z1533 126),Z6192,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u52 Z2665 52),Z7267,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3602⟩,⟨⟨Z739,(R Z5120 u112 112),Z739,Z739⟩,⟨Z1817,(R Z6548 u98 98),Z1817,Z1817⟩,⟨(R u52 Z2864 52),(R (R Z7687 u24 24) u88 88),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4294,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z5507,Z1095,Z1095⟩,⟨(R Z2193 u44 44),Z6909,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u126 Z3196 126)⟩,⟨⟨(R u65 Z441 65),Z4512,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1393 91),(R Z5847 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,(R (R Z7116 u24 24) u88 88),Z2403,Z2403⟩,Z3339⟩,⟨⟨Z634,Z4674,Z634,Z634⟩,⟨(R u27 Z1565 27),Z6249,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2753,(R (R Z7342 u24 24) u88 88),Z2753,Z2753⟩,Z3649⟩,⟨⟨(R u80 Z806 80),Z5183,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 Z1897 101),(R (R Z6719 u24 24) u88 88),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2918 57),(R Z7747 u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4078⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4342 u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1193,(R Z5616 u36 36),Z1193,Z1193⟩,⟨(R u108 Z2257 108),(R (R Z6973 u24 24) u88 88),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3219⟩,⟨⟨Z492,Z4552,Z492,Z492⟩,⟨(R u91 Z1425 91),(R (R Z5984 u24 24) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7161,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3388⟩,⟨⟨Z677,Z4726,Z677,Z677⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6460 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2806,(R (R Z7637 u24 24) u88 88),Z2806,Z2806⟩,Z3718⟩,⟨⟨(R u82 Z918 82),Z5319,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 Z1973 37),Z6756,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2949 57),Z7789,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4190,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),(R Z5433 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u72 Z2047 72),Z6830,(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u72 Z287 72),Z4420,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1329 u18 18),(R Z5735 u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 Z2310 101),Z7007,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3273⟩,⟨⟨(R u91 Z555 91),Z4602,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,Z6082,Z1501,Z1501⟩,⟨(R Z2642 u116 116),(R Z7249 u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3524⟩,⟨⟨(R u80 Z710 80),Z5089,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1737 u38 38),(R (R Z6492 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2849,(R (R Z7664 u24 24) u88 88),Z2849,Z2849⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4262,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1044 21),(R Z5472 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2136,(R (R Z6889 u24 24) u88 88),Z2136,Z2136⟩,(R u121 Z3142 121)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4470,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1380 91),(R Z5774 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u126 Z2361 126),Z7047,(R u126 Z2361 126),(R u126 Z2361 126)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4648,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u126 Z1539 126),Z6201,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2700,Z7281,Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u80 Z753 80),(R Z5138 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u108 Z1862 108),Z6569,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2871 52),Z7699,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4302,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,(R Z5545 u36 36),Z1115,Z1115⟩,⟨(R u108 Z2198 108),Z6916,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u126 Z3200 126)⟩,⟨⟨Z455,Z4522,Z455,Z455⟩,⟨(R u27 Z1397 27),Z5854,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2427,(R Z7129 u98 98),Z2427,Z2427⟩,Z3353⟩,⟨⟨(R Z643 u5 5),Z4682,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1580 91),Z6273,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2776 u38 38),(R Z7354 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3665⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5191,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1902 101),Z6723,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),(R Z7758 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨Z175,Z4352,Z175,Z175⟩,⟨(R (R Z1197 u85 85) u88 88),Z5659,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2264 108),(R (R Z6979 u24 24) u88 88),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3245⟩,⟨⟨Z499,(R Z4560 u36 36),Z499,Z499⟩,⟨(R u91 Z1430 91),Z5997,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2525 121),Z7180,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3417⟩,⟨⟨Z681,(R Z4981 u36 36),Z681,Z681⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6464 u24 24) u88 88),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2811,(R (R Z7642 u24 24) u88 88),Z2811,Z2811⟩,Z3742⟩,⟨⟨(R u82 Z924 82),(R Z5373 u36 36),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1987 101),Z6762,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2956 57),Z7807,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4152 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z930 82),(R Z5379 u36 36),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u101 Z1998 101),Z6773,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u72 Z186 72),Z4366,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5680 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6986,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3257⟩,⟨⟨Z508,(R Z4570 u36 36),Z508,Z508⟩,⟨(R u21 Z1467 21),Z6038,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u52 Z2553 52),(R (R (R Z7228 u24 24) u88 88) u98 98),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3439⟩,⟨⟨(R u80 Z698 80),(R Z5017 u36 36),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u80 Z1648 80),(R (R Z6473 u24 24) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2827,(R (R (R Z7649 u24 24) u88 88) u98 98),Z2827,Z2827⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4216 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),(R Z5447 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2093 121),(R Z6843 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4432 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u82 Z1347 82),(R (R Z5754 u36 36) u112 112),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2320 101),Z7015,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3284⟩,⟨⟨Z567,Z4618,Z567,Z567⟩,⟨Z1508,(R (R Z6124 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u52 Z2651 52),(R Z7256 u98 98),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3569⟩,⟨⟨Z715,Z5103,Z715,Z715⟩,⟨(R Z1789 u36 36),Z6509,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,(R (R Z7676 u24 24) u88 88),Z2855,Z2855⟩,Z3854⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4276 u36 36),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1057 21),(R Z5489 u112 112),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2150,Z6899,Z2150,Z2150⟩,(R u126 Z3186 126)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4482,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1385 91),(R Z5780 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2383,(R (R Z7107 u24 24) u88 88),Z2383,Z2383⟩,Z3322⟩,⟨⟨(R u108 Z606 108),(R Z4658 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u126 Z1545 126),Z6213,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7333 u24 24) u88 88) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3635⟩,⟨⟨(R u80 Z759 80),(R Z5165 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u37 Z1882 37),Z6584,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2893,(R Z7738 u98 98),Z2893,Z2893⟩,Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4320,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5594,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2207,Z6924,Z2207,Z2207⟩,(R u126 Z3205 126)⟩,⟨⟨Z471,Z4534,Z471,Z471⟩,⟨(R u27 Z1402 27),(R (R Z5906 u24 24) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2433 u112 112),Z7139,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3376⟩,⟨⟨Z665,Z4698,Z665,Z665⟩,⟨(R u91 Z1591 91),(R (R (R Z6453 u24 24) u88 88) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2784 126),Z7369,(R u126 Z2784 126),(R u126 Z2784 126)⟩,Z3690⟩,⟨⟨Z830,(R Z5248 u36 36),Z830,Z830⟩,⟨(R u37 Z1960 37),Z6731,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2939 121),Z7770,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4164 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z934 82),Z5405,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z2011,(R (R Z6821 u24 24) u88 88),Z2011,Z2011⟩,(R u121 Z2980 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4390,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5710 u36 36) u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z6996 u98 98),Z2276,Z2276⟩,Z3262⟩,⟨⟨(R u27 Z518 27),(R Z4578 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1489,(R (R Z6055 u24 24) u88 88),Z1489,Z1489⟩,⟨Z2594,(R (R Z7233 u24 24) u88 88),Z2594,Z2594⟩,Z3446⟩,⟨⟨Z702,(R Z5066 u112 112),Z702,Z702⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6484 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2834,(R (R Z7654 u24 24) u88 88),Z2834,Z2834⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4228 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5460,Z989,Z989⟩,⟨(R u121 Z2106 121),Z6851,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z326 u5 5),Z4446,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1363 27),(R Z5760 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2330,Z7028,Z2330,Z2330⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z589 u44 44),Z4628,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1517,(R (R Z6187 u24 24) u88 88),Z1517,Z1517⟩,⟨(R u52 Z2658 52),Z7263,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3578⟩,⟨⟨Z724,Z5115,Z724,Z724⟩,⟨Z1813,(R Z6538 u98 98),Z1813,Z1813⟩,⟨Z2859,(R (R Z7681 u24 24) u88 88),Z2859,Z2859⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4288 u112 112),Z88,Z88⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5500,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2162,Z6906,Z2162,Z2162⟩,(R u126 Z3193 126)⟩,⟨⟨Z429,Z4500,Z429,Z429⟩,⟨(R u91 Z1390 91),(R Z5787 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R (R Z7112 u24 24) u88 88),Z2392,Z2392⟩,Z3331⟩,⟨⟨Z618,(R Z4664 u112 112),Z618,Z618⟩,⟨(R u27 Z1558 27),(R (R Z6245 u24 24) u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2734 101),(R (R Z7338 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3642⟩,⟨⟨Z770,(R Z5177 u112 112),Z770,Z770⟩,⟨(R u101 Z1894 101),Z6705,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7743 u98 98),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4050⟩⟩,⟨⟨⟨Z141,Z4328,Z141,Z141⟩,⟨(R u21 Z1164 21),(R (R Z5610 u36 36) u112 112),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2251 108),Z6931,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u126 Z3209 126)⟩,⟨⟨Z484,Z4542,Z484,Z484⟩,⟨(R u91 Z1422 91),Z5965,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,Z7150,Z2443,Z2443⟩,Z3384⟩,⟨⟨Z670,Z4712,Z670,Z670⟩,⟨(R u91 Z1598 91),(R (R Z6457 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 Z2794 126),(R (R (R Z7633 u24 24) u88 88) u98 98),(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3696⟩,⟨⟨(R u82 Z911 82),(R Z5276 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u37 Z1970 37),(R (R Z6752 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2945 121),Z7782,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4178,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R Z5421 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6827 u24 24) u88 88),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4408,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1307,(R Z5716 u36 36),Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z7001,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3270⟩,⟨⟨(R u91 Z548 91),Z4590,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1498 u85 85),Z6068,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2633,(R Z7238 u98 98),Z2633,Z2633⟩,Z3465⟩,⟨⟨Z706,Z5083,Z706,Z706⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6489 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2840,(R (R Z7659 u24 24) u88 88),Z2840,Z2840⟩,Z3811⟩⟩,⟨⟨⟨Z35,Z4252,Z35,Z35⟩,⟨(R u82 Z1029 82),(R Z5468 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2122,Z6860,Z2122,Z2122⟩,(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4460,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1377 27),(R (R Z5770 u36 36) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),(R (R Z7041 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3299⟩,⟨⟨Z593,Z4636,Z593,Z593⟩,⟨(R u126 Z1535 126),(R Z6196 u98 98),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7270,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3613⟩,⟨⟨(R Z747 u16 16),Z5127,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u108 Z1849 108),(R Z6552 u98 98),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2865 52),(R Z7688 u98 98),(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4296,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1103 21),Z5517,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2194 u44 44),Z6911,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z443 65),(R Z4514 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,(R Z5849 u112 112),Z1394,Z1394⟩,⟨Z2406,(R (R Z7117 u24 24) u88 88),Z2406,Z2406⟩,Z3341⟩,⟨⟨(R Z639 u5 5),Z4676,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1566 27),Z6257,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2754,(R Z7343 u98 98),Z2754,Z2754⟩,Z3651⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5184,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1898 101),Z6720,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2929 57),(R Z7754 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4346,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1194,(R Z5625 u112 112),Z1194,Z1194⟩,⟨(R u108 Z2258 108),(R (R Z6974 u24 24) u88 88),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3233⟩,⟨⟨Z495,(R Z4554 u36 36),Z495,Z495⟩,⟨(R u91 Z1427 91),Z5985,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7176 u24 24) u88 88),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3390⟩,⟨⟨Z678,Z4728,Z678,Z678⟩,⟨(R Z1628 u24 24),(R (R Z6461 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2807,(R (R Z7638 u24 24) u88 88),Z2807,Z2807⟩,Z3719⟩,⟨⟨(R u82 Z920 82),(R Z5320 u112 112),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 Z1974 37),Z6758,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2950 57),Z7790,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4194,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),(R Z5436 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u72 Z2056 72),Z6833,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z298 u102 102),Z4424,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1330,(R Z5737 u112 112),Z1330,Z1330⟩,⟨(R u101 Z2311 101),Z7008,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3274⟩,⟨⟨(R u91 Z557 91),Z4606,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,Z6084,Z1502,Z1502⟩,⟨(R Z2644 u116 116),(R Z7251 u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3525⟩,⟨⟨(R u80 Z711 80),Z5090,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1765,(R Z6494 u98 98),Z1765,Z1765⟩,⟨Z2850,(R (R Z7665 u24 24) u88 88),Z2850,Z2850⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4266,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1046 21),Z5473,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2137,Z6892,Z2137,Z2137⟩,(R u121 Z3143 121)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4472,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1381 91),(R Z5775 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2365 126),Z7051,(R u126 Z2365 126),(R u126 Z2365 126)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u80 Z602 80),(R Z4650 u112 112),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u126 Z1541 126),Z6202,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u37 Z2703 37),Z7282,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3619⟩,⟨⟨(R u80 Z754 80),(R Z5151 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6570,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2873,Z7721,Z2873,Z2873⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4304,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1138 82),(R Z5546 u36 36),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u108 Z2200 108),(R (R Z6920 u24 24) u88 88),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u126 Z3201 126)⟩,⟨⟨Z459,(R Z4526 u112 112),Z459,Z459⟩,⟨(R u27 Z1398 27),Z5857,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2429 u112 112),(R Z7131 u98 98),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3359⟩,⟨⟨(R Z644 u5 5),Z4684,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1584 91),(R (R Z6449 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2777 u38 38) u62 62),(R Z7356 u98 98),(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,Z3666⟩,⟨⟨(R u80 Z815 80),Z5207,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1903 101),Z6725,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),(R Z7760 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨Z177,Z4354,Z177,Z177⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z5665 u36 36) u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2265 108),(R (R Z6980 u24 24) u88 88),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3246⟩,⟨⟨Z501,(R (R Z4562 u36 36) u112 112),Z501,Z501⟩,⟨Z1446,Z5998,Z1446,Z1446⟩,⟨(R u121 Z2529 121),Z7182,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3432⟩,⟨⟨Z688,(R Z5005 u112 112),Z688,Z688⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z6469 u24 24) u88 88),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2813,(R (R (R Z7643 u24 24) u88 88) u98 98),Z2813,Z2813⟩,Z3743⟩,⟨⟨(R u82 Z925 82),(R (R Z5375 u36 36) u112 112),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 Z1988 101),(R (R Z6767 u24 24) u88 88),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2972 u62 62),Z7809,(R Z2972 u62 62),(R Z2972 u62 62)⟩,Z4144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31762 ok31762)
