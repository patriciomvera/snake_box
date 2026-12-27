import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s14299 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 108864805060676) (lf 155655) (lf 155655)) (lf 1126004373065261234) (lf 1135039063399416036) (lf 8855392002071987912728)) (node (lf 1812111379) (lf 8486466157489772093634) (lf 974935) (lf 1112510067527876678)) (node (lf 103914386186381) (lf 8855446076609906966728) (lf 3260687) (lf 107763951829060)) (node (lf 163834346553390) (lf 139103053717661) (lf 3424615) (lf 108861583835156))) (node (node (node (lf 565253) (lf 1071986468451106908) (lf 565253) (lf 565253)) (lf 4228243487) (lf 140203773255855) (lf 12617613431)) (node (lf 117110136348821) (lf 1646789) (lf 2072701) (lf 8117206978352254140424)) (node (lf 10551816850933027127318) (lf 64327135043605) (lf 3211553) (lf 14765097052)) (node (lf 131953275027624) (lf 1843361) (lf 3424633) (lf 7305793443383040573466))) (node (node (lf 11208351879) (lf 1441187619047669792) (lf 16175177905) (lf 806229005626982420)) (node (lf 18143619751945) (lf 1925339) (lf 1720444884832141374) (lf 12617580552)) (node (lf 53330676293661) (lf 14430150857) (lf 3227973) (lf 8781370833098833657870)) (node (lf 516153) (lf 1099008066820260036) (lf 13087653934) (lf 8117450185926272122912))) (node (node (lf 1155211) (lf 1630403) (lf 8389599349) (lf 12617932976)) (node (lf 10404369013426501156891) (lf 7449731143) (lf 139654084690112) (lf 129751902683150)) (node (lf 6912548903) (lf 12765696388745191374874) (lf 3359063) (lf 130851414065166)) (node (lf 2023575) (lf 131956832239784) (lf 878300893853155356) (lf 13288996934)))) (node (node (node (node (lf 1204357) (lf 1062970471492583492) (lf 1204357) (lf 1204357)) (lf 103916399665309) (lf 1135039063399366860) (lf 98415687041032)) (node (lf 10403111059) (lf 8486466157489704943750) (lf 206716307161204) (lf 135805525426256)) (node (lf 121506840682637) (lf 1080987069898670280) (lf 3195157) (lf 130853696012398)) (node (lf 61027123585039) (lf 9298167940976811278492) (lf 3285391) (lf 120956211920916))) (node (node (lf 10000375941) (lf 12953575583) (lf 9372026984762365821102) (lf 1466508)) (node (lf 7822230220957683957892) (lf 1646729) (lf 16980599021) (lf 1062930885046861832)) (node (lf 88521357582479) (lf 14832804037) (lf 3309867) (lf 130857722544238)) (node (lf 434227) (lf 15772459235) (lf 3187075) (lf 1062958374045925402))) (node (node (lf 7305658333200028598407) (lf 12953575601) (lf 16174948529) (lf 12013699092)) (node (lf 10805780631) (lf 14832771277) (lf 1148555360443678910) (lf 108860778528776)) (node (lf 106113677910173) (lf 15101239449) (lf 3162439) (lf 882808890587643918)) (node (lf 93696104730989123072213014) (lf 15504007367) (lf 13423370312) (lf 108862389141536))) (node (node (lf 918820095354028164) (lf 11953868501719538221060) (lf 8389566565) (lf 1441911)) (node (lf 8043492070650799079562) (lf 14027448463) (lf 3227907) (lf 9933258772)) (node (lf 15503515811) (lf 14698569883) (lf 3490135) (lf 87970862596116)) (node (lf 4362543145) (lf 1925227) (lf 1026927929504596020) (lf 1933488)))) (node (node (node (node (lf 1597587) (lf 120959567364166) (lf 1597587) (lf 1597587)) (lf 139100905971869) (lf 69826572574823) (lf 806229004821676040)) (node (lf 46730922074131) (lf 44535120453641) (lf 8389615675) (lf 16577839214)) (node (lf 121508719730829) (lf 5839151123) (lf 3424537) (lf 1540236)) (node (lf 131403519221903) (lf 53332555735073) (lf 3391859) (lf 1071986463619268628))) (node (node (lf 1006706695) (lf 17114325179) (lf 16175194349) (lf 15838838903)) (node (lf 10671562903) (lf 1679555) (lf 16980549869) (lf 1062934183581794312)) (node (lf 720663361889681550) (lf 14295802005) (lf 3506487) (lf 1062930885449515022)) (node (lf 1532083) (lf 7852564549) (lf 3359103) (lf 103365905481760))) (node (node (lf 9740205152082650513412) (lf 106115288670369) (lf 2023669) (lf 1071938083161489428)) (node (lf 10268876937) (lf 15906480325) (lf 17114734817) (lf 8781641045777941495816)) (node (lf 1008911880453079192) (lf 123159665344664) (lf 3162443) (lf 107761669537806)) (node (lf 1515671) (lf 15504023753) (lf 15033983072) (lf 8781641058972081029152))) (node (node (lf 1216014782356905990) (lf 7822338331541218279556) (lf 16980549861) (lf 1540275)) (node (lf 18143888236565) (lf 1071971074416623758) (lf 3383707) (lf 96767761809440)) (node (lf 3825541129) (lf 68725987057755) (lf 3195229) (lf 129754184450068)) (node (lf 8120639529) (lf 1007723) (lf 138551552344184) (lf 13289095238)))) (node (node (node (node (lf 1409359877) (lf 15839395920) (lf 1409359877) (lf 1409359877)) (lf 4362592315) (lf 69826438291503) (lf 12013600776)) (node (lf 117108525670547) (lf 110514274869385) (lf 16980599019) (lf 9396355080)) (node (lf 1302559) (lf 1744981) (lf 3277083) (lf 1071964472849842244)) (node (lf 8781505959783715618958) (lf 1843421) (lf 3309941) (lf 129754184499226))) (node (node (lf 9597689991) (lf 1581121) (lf 1974511) (lf 103366106660878)) (node (lf 14429708439) (lf 1794255) (lf 16980353213) (lf 87970057289736)) (node (lf 1318945) (lf 1540295949585891350) (lf 3522881) (lf 7231844330904412749838)) (node (lf 1098981675520925874) (lf 16443613413) (lf 13087506460) (lf 990895282852692000))) (node (node (lf 900812293645844612) (lf 7121298999747529801888) (lf 2023635) (lf 936847139521822752)) (node (lf 6789122479188201341064) (lf 15906480269) (lf 16980385985) (lf 666610819571810318)) (node (lf 827433) (lf 1794139) (lf 3211601) (lf 114358739402766)) (node (lf 1466519) (lf 16175112361) (lf 1597560) (lf 1540272))) (node (node (lf 927828394254614662) (lf 1630279) (lf 16443416757) (lf 1112497972765573188)) (node (lf 88521223397517) (lf 1513262256791076936) (lf 3326217) (lf 990879888347725856)) (node (lf 12416589993) (lf 12839366271999406669852) (lf 3318163) (lf 8117450179329202356244)) (node (lf 12416622745) (lf 16846282987) (lf 126458870415456) (lf 1071977670210601052))))) (node (node (node (node (node (lf 548883) (lf 1062958376864497732) (lf 548883) (lf 548883)) (lf 9224227824150620029082) (lf 1080994218402152652) (lf 9371900836136794882072)) (node (lf 5570207763) (lf 7896134315035445444742) (lf 2089207) (lf 13289021510)) (node (lf 121506572230797) (lf 1008921229322191048) (lf 3326223) (lf 120958091362396)) (node (lf 1433647) (lf 9298167940976811344076) (lf 3457383) (lf 1062958373643272212))) (node (node (node (lf 9463472261) (lf 15973843054) (lf 9463472261) (lf 9463472261)) (lf 8523341871) (lf 9372026984762366017742) (lf 114361222922320)) (node (lf 6641530511650192507012) (lf 13490495625) (lf 208915598884980) (lf 1062927586511929352)) (node (lf 88521357615255) (lf 12544308438262509879316) (lf 3326241) (lf 129757137174620)) (node (lf 131954281685166) (lf 6913040483) (lf 3449251) (lf 8117450182627737239578))) (node (node (lf 13355835527) (lf 175926222979104) (lf 16175177905) (lf 103366106710036)) (node (lf 31337759285257) (lf 1794187) (lf 1720444884563640382) (lf 107761266884616)) (node (lf 53330676293657) (lf 14430150809) (lf 3260741) (lf 11812323342)) (node (lf 417815) (lf 1892455) (lf 13087703092) (lf 107762877497376))) (node (node (lf 1171595) (lf 1728707) (lf 8121131109) (lf 16577429680)) (node (lf 87421711769747) (lf 5302181903) (lf 138554573062336) (lf 720657313635237908)) (node (lf 6912598055) (lf 14832853203) (lf 3408215) (lf 7231817312605183361044)) (node (lf 9076653869361316282518) (lf 1080990369708572840) (lf 954870333855924252) (lf 129755661074502)))) (node (node (node (node (lf 1597573) (lf 15839297604) (lf 1597573) (lf 1597573)) (lf 139100906021021) (lf 1957999) (lf 135799082385416)) (node (lf 7748434236364146507923) (lf 1646665) (lf 1693419988264583224) (lf 14765416540)) (node (lf 103914386137229) (lf 1080987069898653896) (lf 3277077) (lf 107764757135428)) (node (lf 97318524477583) (lf 9298154428528259072156) (lf 3441009) (lf 1062970468271357972))) (node (node (lf 13221601413) (lf 17114341567) (lf 9372026984762097385646) (lf 1146999)) (node (lf 2080579607) (lf 745551) (lf 16980599005) (lf 8781316786604770230280)) (node (lf 105014166282383) (lf 16443482325) (lf 3391797) (lf 7231790287708884205582)) (node (lf 483379) (lf 15504007331) (lf 3219847) (lf 114359544709146))) (node (node (lf 40134926082057) (lf 106115557105825) (lf 958547) (lf 129754385776660)) (node (lf 10268893321) (lf 15906513101) (lf 17114833137) (lf 114358336749576)) (node (lf 864779649745649816) (lf 14295834777) (lf 3211591) (lf 990895281644732430)) (node (lf 1515699) (lf 16040911047) (lf 14228676692) (lf 114359947362336))) (node (node (lf 112159649513604) (lf 11953940559313576148996) (lf 8389566549) (lf 15839158448)) (node (lf 8043618171440365453450) (lf 16040714439) (lf 3318163) (lf 129752305336340)) (node (lf 15503581351) (lf 16846119067) (lf 3539287) (lf 1062937482922033172)) (node (lf 4362543129) (lf 8255299691) (lf 1135014320964337722) (lf 15973351534)))) (node (node (node (node (lf 1597603) (lf 1062970471626801222) (lf 1597603) (lf 1597603)) (lf 864795044787683484) (lf 62129856897071) (lf 103366106611720)) (node (lf 46732801155093) (lf 44535120437257) (lf 8523833403) (lf 96766419599368)) (node (lf 8117414157133615939732) (lf 14430150867) (lf 3522841) (lf 15839232140)) (node (lf 131403384938639) (lf 193520556802080) (lf 3424627) (lf 7231844337501482516506))) (node (node (lf 4764803079) (lf 12819226783) (lf 16175194349) (lf 806225706689396750)) (node (lf 14429659287) (lf 1794253) (lf 16980549821) (lf 846764700002942984)) (node (lf 855771900802187414) (lf 121510330671253) (lf 3522871) (lf 846761401870663694)) (node (lf 1466531) (lf 15906676963) (lf 3383707) (lf 11812470816))) (node (node (lf 79791760605869319544422404) (lf 12953526449) (lf 2056437) (lf 12013748250)) (node (lf 10805780617) (lf 13758931085) (lf 17114734785) (lf 15838806024)) (node (lf 1008911880453062808) (lf 117661972889752) (lf 3195211) (lf 1062957273728974862)) (node (lf 2023609) (lf 15504023721) (lf 15302418532) (lf 15839002656))) (node (node (lf 1216014783430647814) (lf 8412634141899923931268) (lf 16980549845) (lf 2023612)) (node (lf 51129505521691) (lf 1712209) (lf 3178761) (lf 103364831576096)) (node (lf 1333096278779019272) (lf 68725987057749) (lf 3244381) (lf 990895282047385620)) (node (lf 8120639513) (lf 16040960235) (lf 109963242962996) (lf 13960183888)))) (node (node (node (node (lf 73733) (lf 130855843250256) (lf 73733) (lf 73733)) (lf 4362592287) (lf 140203907735727) (lf 98417029251104)) (node (lf 99516339658901) (lf 1646791) (lf 16980598971) (lf 129751768432648)) (node (lf 18144022454287) (lf 51132995625029) (lf 3326235) (lf 13288702022)) (node (lf 1071961176664227982) (lf 15101304993) (lf 3252619) (lf 1071953478673088538))) (node (node (lf 10134560903) (lf 175926223028280) (lf 16175194289) (lf 990890333842407438)) (node (lf 1253401) (lf 1925327) (lf 139104664527037) (lf 1062937482116726792)) (node (lf 18144022470681) (lf 14430134471) (lf 3547567) (lf 8117288046444081840142)) (node (lf 9002857885867424759956) (lf 15906676933) (lf 10604339230) (lf 12617777184))) (node (node (lf 7379454317793297612932) (lf 565315) (lf 2056403) (lf 12013797408)) (node (lf 1269787) (lf 5436465223) (lf 16175079617) (lf 720654015100354574)) (node (lf 6778429481) (lf 6241869907) (lf 3244369) (lf 120955809267726)) (node (lf 1564839) (lf 15369576617) (lf 16913031292) (lf 15839232176))) (node (node (lf 927837190347636870) (lf 56630687899719) (lf 991351) (lf 1112503470323793988)) (node (lf 103914654638235) (lf 1513271052884099144) (lf 3162383) (lf 10738565152)) (node (lf 11879653513) (lf 12839492374438441861148) (lf 3440993) (lf 107762072190996)) (node (lf 12953526425) (lf 139104396091627) (lf 131956697071716) (lf 1933500))))) (node (node (node (node (node (lf 1161964988953313284) (lf 114362363281476) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 106115557187741) (lf 1135039063399416012) (lf 8855193845887406506012)) (node (lf 82814444134824463330082835) (lf 8486430125394151096454) (lf 2023655) (lf 1112510068198965328)) (node (lf 88521223348365) (lf 1080978823360118984) (lf 3391763) (lf 1441932)) (node (lf 7449468943) (lf 8265136760400524181660) (lf 3506535) (lf 8117504222524730900500))) (node (node (lf 10000343173) (lf 12953575611) (lf 9372026984762366017710) (lf 135803645821008)) (node (lf 7822122132367603810436) (lf 13490495625) (lf 1711436586065756252) (lf 5903624711100845686792)) (node (lf 88521357615247) (lf 14832804051) (lf 3457321) (lf 1933452)) (node (lf 1080969475564880040) (lf 7181492323) (lf 3473785) (lf 107762474844186))) (node (node (lf 13355901063) (lf 106115691421857) (lf 1974481) (lf 936847138716516372)) (node (lf 31338296188937) (lf 1925259) (lf 17114816751) (lf 1062957273326321672)) (node (lf 10625756950164884652056) (lf 14430052505) (lf 3293509) (lf 129754184400910)) (node (lf 516135) (lf 61029808365639) (lf 13087752250) (lf 1062957274936934432))) (node (node (lf 1269899) (lf 1859779) (lf 8121131093) (lf 114361223217232)) (node (lf 102815008792731) (lf 7449731087) (lf 3162371) (lf 96766956503060)) (node (lf 11745435815) (lf 16846135515) (lf 3424599) (lf 846764700808249364)) (node (lf 4362543157) (lf 131956832010408) (lf 878300894658461736) (lf 14765391964)))) (node (node (node (node (lf 1204359) (lf 130855037943876) (lf 1204359) (lf 1204359)) (lf 106115557138589) (lf 62129856929895) (lf 806222407751811080)) (node (lf 1220629) (lf 44535120453701) (lf 206716307161144) (lf 1933491)) (node (lf 121506572181645) (lf 5839167571) (lf 3326229) (lf 108864268763206)) (node (lf 105015240155279) (lf 9298167940976408625308) (lf 3457393) (lf 15838904340))) (node (node (lf 13221666949) (lf 12819325103) (lf 1974385) (lf 2023564)) (node (lf 5838675991) (lf 1486246157188972610) (lf 16980598973) (lf 5903651732698609958920)) (node (lf 87421577519247) (lf 14832803989) (lf 3359031) (lf 8117234003248553295886)) (node (lf 417811) (lf 1876069) (lf 3391869) (lf 15838953498))) (node (node (lf 9740061028098481635332) (lf 12953559217) (lf 811091) (lf 135805524934676)) (node (lf 10805780629) (lf 14027432077) (lf 17114833121) (lf 120955406614536)) (node (lf 1008894837821505688) (lf 15101141145) (lf 3227975) (lf 12617629710)) (node (lf 1564857) (lf 15503777959) (lf 14362894422) (lf 120957017227296))) (node (node (lf 112160656171146) (lf 11953940565910645915652) (lf 7852564565) (lf 120958896988252)) (node (lf 8043618172539877081226) (lf 13893165199) (lf 3326211) (lf 96767359156250)) (node (lf 1384489) (lf 1810525) (lf 3490139) (lf 8781370836397368541204)) (node (lf 8120705081) (lf 909419) (lf 125357412778084) (lf 990899682778251332)))) (node (node (node (node (lf 7158066364012550996100) (lf 15839313990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1135012671898730652) (lf 69826572574767) (lf 1112503466297262088)) (node (lf 83417800140907063963435012) (lf 13490512069) (lf 8255135803) (lf 103363489366024)) (node (lf 8117414155484147122316) (lf 14295916691) (lf 3162395) (lf 13154484292)) (node (lf 855780697969049742) (lf 193520556703776) (lf 3473779) (lf 87971265249306))) (node (node (lf 1543626759) (lf 17114325167) (lf 132507192107217) (lf 806229005224329230)) (node (lf 10671546515) (lf 1925325) (lf 16980484317) (lf 7231844327605877866504)) (node (lf 855771900802187406) (lf 9003002017000365523092) (lf 3350935) (lf 84671925010446)) (node (lf 1466515) (lf 15369789637) (lf 3441023) (lf 129754184548384))) (node (node (lf 756688309476966532) (lf 12953526433) (lf 2007267) (lf 1071955127940530202)) (node (lf 12416458905) (lf 15906611405) (lf 17114603713) (lf 130851011411976)) (node (lf 124256760676515) (lf 123159665246360) (lf 3244363) (lf 108861181181966)) (node (lf 1564851) (lf 16175128745) (lf 15436636262) (lf 130852622024736))) (node (node (lf 1216014783430770703) (lf 8412670170696942895236) (lf 16980549813) (lf 15839232179)) (node (lf 51129237069845) (lf 62128917192777) (lf 3211529) (lf 882793497290637344)) (node (lf 11879653543) (lf 68725987057693) (lf 3277149) (lf 12617678868)) (node (lf 12953526453) (lf 15906726115) (lf 123158724870216) (lf 14765490268)))) (node (node (node (node (lf 4630585349) (lf 15839494236) (lf 4630585349) (lf 4630585349)) (lf 8523358271) (lf 140203773485231) (lf 135800424595488)) (node (lf 117108525703317) (lf 13490512009) (lf 17114816699) (lf 5460875831733246869512)) (node (lf 18144022421519) (lf 64327672045637) (lf 3440927) (lf 129755660779590)) (node (lf 105564995961000) (lf 15101304993) (lf 3375481) (lf 882808891392950298))) (node (node (lf 13355786375) (lf 1441187619047669792) (lf 1974509) (lf 129751901954062)) (node (lf 13745439023113) (lf 1794243) (lf 139104127525053) (lf 11812274184)) (node (lf 53328528793625) (lf 14430036119) (lf 3178821) (lf 87970459942926)) (node (lf 1098979476296319124) (lf 16443547845) (lf 13087522846) (lf 129754989854752))) (node (node (lf 900812294652502150) (lf 581699) (lf 9224480056518695862450) (lf 16577200160)) (node (lf 50031738707987) (lf 7449747535) (lf 139654890127584) (lf 96766553849870)) (node (lf 827445) (lf 8255152219) (lf 3342673) (lf 1062970467868704782)) (node (lf 1564823) (lf 16174882985) (lf 17047249022) (lf 13154779204))) (node (node (lf 927837191354310794) (lf 98530627489893313900199942) (lf 1040503) (lf 13154803780)) (node (lf 86322065875085) (lf 1513271053890756686) (lf 3211535) (lf 129753110642720)) (node (lf 12416524425) (lf 12839492372788973043740) (lf 3514795) (lf 1062957274131628052)) (node (lf 1531963) (lf 139104396091621) (lf 139653278580836) (lf 15973449838))))) (node (node (node (node (node (lf 1106053) (lf 120959433146436) (lf 1106053) (lf 1106053)) (lf 139101174472891) (lf 1135037413930598604) (lf 8855247889082935050268)) (node (lf 10403094675) (lf 8486466154191170060422) (lf 2023639) (lf 13960110160)) (node (lf 103914654638221) (lf 1080987069898670284) (lf 3178773) (lf 15839133836)) (node (lf 61026049777679) (lf 9298167940976811344028) (lf 3539303) (lf 114359142055956))) (node (node (lf 13221568645) (lf 12953575599) (lf 8855513644349823500462) (lf 1146931)) (node (lf 7822230218758660702340) (lf 1712329) (lf 208915598835804) (lf 81372987424776)) (node (lf 105014166282395) (lf 14295916741) (lf 3195179) (lf 15973056622)) (node (lf 131954281685160) (lf 15504023779) (lf 3539321) (lf 1062957274534281242))) (node (node (lf 13356032135) (lf 106115691323553) (lf 1974449) (lf 990890334245060628)) (node (lf 10330428900450345598996) (lf 8634058124478226382986) (lf 17114718399) (lf 8781532959386884407304)) (node (lf 10625756967207516225564) (lf 15101239497) (lf 3342661) (lf 1071953477867782158)) (node (lf 974871) (lf 13208400242012121219110) (lf 13087801408) (lf 8781532972581023940640))) (node (node (lf 85771370446980) (lf 1613893) (lf 8121131061) (lf 1466544)) (node (lf 6862900449933387776138) (lf 16040730831) (lf 3195139) (lf 103364026269716)) (node (lf 15503532199) (lf 14832853147) (lf 3473751) (lf 7231844334202947633172)) (node (lf 8120639541) (lf 131956697792680) (lf 1026927928699289640) (lf 129757137469532)))) (node (node (node (node (lf 1597575) (lf 114362497499206) (lf 1597575) (lf 1597575)) (lf 139101174472885) (lf 62129856929839) (lf 806225706286743560)) (node (lf 29138736029715) (lf 40136939708425) (lf 8523849851) (lf 15973376110)) (node (lf 121508719730837) (lf 6107619411) (lf 3375385) (lf 120958896668764)) (node (lf 131404458762415) (lf 1843297) (lf 3482023) (lf 130851816718356))) (node (node (lf 1105927) (lf 12819325087) (lf 24696987758) (lf 15838838835)) (node (lf 5838725143) (lf 1695949) (lf 139105067180253) (lf 84671522357256)) (node (lf 105014032031887) (lf 16443416773) (lf 3424567) (lf 81373390077966)) (node (lf 1482931) (lf 6778806341) (lf 3416479) (lf 130852219371546))) (node (node (lf 9740205143286557491204) (lf 12953559201) (lf 111830139851395718072385586) (lf 1071938082557026324)) (node (lf 101715094446217) (lf 14832738501) (lf 17114833089) (lf 1062970467466051592)) (node (lf 1008911880453079196) (lf 123159665344712) (lf 3342663) (lf 129754989707278)) (node (lf 1515687) (lf 9076870067985174806694) (lf 15033524320) (lf 1062970469076664352))) (node (node (lf 1171471) (lf 8412670172896167502018) (lf 112434676557187076642734132) (lf 135804451520604)) (node (lf 1286173) (lf 16040714383) (lf 3547567) (lf 103364428922906)) (node (lf 2751782921) (lf 53332555817045) (lf 3178845) (lf 11812372500)) (node (lf 3825541145) (lf 876643) (lf 1135032463510175844) (lf 13154877508)))) (node (node (node (node (lf 1089541) (lf 120960238452816) (lf 1089541) (lf 1089541)) (lf 1135011022429913244) (lf 61030076833839) (lf 990890333439754248)) (node (lf 83418980732527781374738436) (lf 13490512069) (lf 17114833147) (lf 882782501905924104)) (node (lf 8117414157133615890572) (lf 8043744303020015894674) (lf 3195163) (lf 129755526561860)) (node (lf 1071961176731410598) (lf 15101305041) (lf 3506547) (lf 11812421658))) (node (node (lf 4764852231) (lf 17114325151) (lf 132507192107185) (lf 1112477078420455438)) (node (lf 10671546503) (lf 1695939) (lf 16980484285) (lf 8117288043145546956808)) (node (lf 855771350710796430) (lf 1761367) (lf 3440961) (lf 1062934183984447502)) (node (lf 11363716797751741530132) (lf 130307497681093) (lf 13087473688) (lf 882808891795603488))) (node (node (lf 900803497552822404) (lf 12953460897) (lf 2007251) (lf 1112496870838009888)) (node (lf 12416393353) (lf 14832738445) (lf 16980517057) (lf 1071986462813962248)) (node (lf 434217) (lf 123159531028632) (lf 3178833) (lf 1062958373240619022)) (node (lf 1466535) (lf 15503794345) (lf 16107724912) (lf 1071986464424575008))) (node (node (lf 783713206178758790) (lf 8412670172895966150788) (lf 16443547829) (lf 16577822908)) (node (lf 51129505521685) (lf 12396716473473078771784) (lf 3227913) (lf 891800696545394720)) (node (lf 11342766217) (lf 12839492374438441861204) (lf 3342685) (lf 129754989756436)) (node (lf 12416622761) (lf 16846266603) (lf 123159664394326) (lf 129757137567836)))) (node (node (node (node (lf 4630683653) (lf 130856648556636) (lf 4630683653) (lf 4630683653)) (lf 8523341883) (lf 140203773452463) (lf 12617613363)) (node (lf 117110136316053) (lf 13490512009) (lf 16846250171) (lf 5682236760618164142088)) (node (lf 34636831121423) (lf 51132995510293) (lf 3178785) (lf 13959790672)) (node (lf 1080969475564880040) (lf 1843409) (lf 3408249) (lf 990895282450038810))) (node (node (lf 10134610055) (lf 175926223028256) (lf 16175177937) (lf 1071955127135223822)) (node (lf 18143619768329) (lf 1925315) (lf 14093884496544902529086) (lf 129754184351752)) (node (lf 53330676293663) (lf 1108003719927611542) (lf 3195205) (lf 1062937482519379982)) (node (lf 1098981675319574676) (lf 134706081079493) (lf 13087604776) (lf 1071960076145508384))) (node (node (lf 900812294652502148) (lf 1614019) (lf 2007157) (lf 1112519960582537248)) (node (lf 10404368998033204142098) (lf 5436465167) (lf 139654890127552) (lf 9530605582)) (node (lf 3154452519) (lf 6241869851) (lf 3391829) (lf 15838855182)) (node (lf 2023615) (lf 131956832239816) (lf 878287699444989976) (lf 129755526856772))) (node (node (lf 1204243) (lf 98531217785703672605851654) (lf 974951) (lf 16577495108)) (node (lf 103914386186389) (lf 1513271053890756680) (lf 3244303) (lf 1071944681640542240)) (node (lf 828759099802173576) (lf 139103322218709) (lf 3359079) (lf 8781532965983954173972)) (node (lf 105016045559963) (lf 9298240007368016167116) (lf 8486457120597125791768) (lf 130857722937454))))))
set_option maxRecDepth 524288 in
private def p14299 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6fa459c443096a1012458c27f03060f0c21348af90ee11741fb82c6915b097c16882c691570fb429745a387e60bac21885a290a309fc428883290bb03540a940418b320644020812b025221744138251034922a61e1827e895f0b541dc83b310ee0e241c284af107522160138884914f12c422e48a58776221a451c31f04d122861dd82a10435227e14b8272913b0e8424ec4e309c2125c264423184621274264489b896a138a44cc2af0576100a44bc02d0776225a0a4c441029205e40ba885d00f201f401f818d03c505260d381a1048e0524128818b00f200fc0f14897866209da44ac3f3086e100a449c3ad080513b612d8033051e13b42a3826891230fcc2188402911f0c54446c3f707ea0cbe193832f08b9222e0ac826a862b0b4422083bb0805022e18a808a910b0a6401e805690cf0e841ab4519810203d406f40b7816a02dc00a45018a321404038485b87960a02417c53d06be1412414c18300e52096442826a8b630b4c01580688b5f0e841aa40e186be0382136c31f04d916b6417835f01be000c28245ab832220da2d4c2eb0b470f2c213459b806201c22ccc19105de01f22cbc18500e516561ac852e8b270004038457d85360a122bcc3cb050915b6176804300f115a641880728aa3121c414407b85b601ea260c39f0b61016e012805a891711fc42d448188fe20921e3c47f078d09a612d826884db096c136426b84b609aa19cc48106710906240824088f711ec245447d88fa1302261c47d098512fe23e84be84ff097413f427d84ba09f20f2c21903c914ee0d8886682fb0bac0be45138a76144a29ac5a30aa1139e2d184e689db14d4276451b8a6a146a286c5350a19140e29a85028a5f16ac29740058b5600121b0c57d06c115562be8568810b16bc04245538b5e16b2237c57908dd13a62cd84e88a9b166c2a645058b521412272c5a909c911be2cc846e889f165c22745518b26113a298c595089d0d862b68360855b1554156452f8aa60ab2282c5510559072629881c889cf14bc0e440858a0a0212002c4e7000913b6276800489d313a400244e589ca0012444c0f900d20acc074483385c620ca443c02704e5216611188589087019442140e780ca039a075c06501d503b603280ec85130984144428184c20a0203bc06300ed132624184c881d30194074431784c60c5a036c06100d9019e030806684e3097c138408b836a022a0ddc1af037520ae242882a879f12141e7428784c20a1a141c261050509be12f826e84ef097c13b427584be09d2139c25f04e505560d9815480f3018c03c406b80c201aa034c06100d10cfe243833e80830bbc020433384be0cca41ec0611079086e12f821a910b14fc27a4883888e138243bc36510ed220628e812090ff062c0f1487d876a0ef422e405f8552017a0a6c4f509fa013c03880bb0232053243dc3c307c513e603082d70212008c03441938a6a13e203dc29105f5017e069817b00bb0174003805e8083018c020819300f521e609681e290ef0d8c22e48758552015a299c1c90a7614ca28bc5ab0a2d0e9e1f383e5074e0f3a429c25f059e0a9401388528b131bcc37780f30e1d15d62ba85890a85080e0d882028b03168c2c045098b5614222bdc5250af5145628a85a90a7921ce2bd85658b461592438c165032d08060d8820090df10e426e486d8072008c02c486b87320e22291c5350a4501f6031807c8547097c01382a304e521a605d80a490cf126c100486584ca117242ac2ab10a9218e01c88368ae316ac2b845b58b02168c2da45198b121462430c32d021e0e1a256c4ad0966117242fc1b5036600520bec3cb052e0a12067c55d0aee0be4155837880b705f4067805a866700b4167833304e12176094812b03c5216e0b0882490b3123c23e8415097d026e0d7809b03f206ea42bc3a109c513ee02784fb0b5213ca2ddc53f0ab116c6153830289ef166c27b45838b0616c2098c8570272019403181310b7516ce2d985b090af0194031879702361d0a42ac08101bd14fe2d5853e90a70ca413848518a9a166c27f484f812606a2246c47b091915860578560826b04d40d4483b864a11723c9c0cd0145168611a84268ac311ec23282410916160c2b041bd88ea06f20dbc121039220ec28e41a9835206da2afc5af0abd163e07a879283eb06bc10781f508ea06ea2c1c5b30b3905ce0f8847b02e514e629b85258b4616820dfc1af037d05ce0b9848b0a4a163c2d241dd835e07d40dd41358a56167a098c13103ba04d2277c4ef0a7114462d185108a5b163c2c1452b8b5e14aa278c4f10a5a07222bfc5b30afd16362c7858c909b06c4241849d08b906e60d781b8837b06bc0de484b81a2016a424c2a900b1211e2bf85b30a1d21162d985608a171624285484386ce03a2420c105107f018401480688493094c12481e28a83166c2a0483d85ae00a40868068843700ac10d483b8b4614ba142c261050920e6030802b05a601aa41bc06300f514a62c4857489d713ac29445278b56149a2c8c339089e158c2d785908a9316a42a44835830610b40d04833806e01ca418c5a909f520be2d485148617145c2d584fc86130c24157830a84830c3419c421b85a609ca09fc21b027e0902416c483083e20ae0b583ce90530cfc0598356904f05e40ba81e283cb079411d482587460f1a244c47b0911) (q (ReplayFast.packedGroup 6 0xb4c13847ff80620b7c24cc499009d15462a8834e864700cc147804e861b0c3419147f580860bb414147db85d6216a3dec29305f11ee6171827c8f630b3c137479f85ae0424036477388ca11ea3b2c2d7022201a23a7c0430af919de00e88250cdf0a4c00e804e8cc70b7c03944fb85be00c427d8072870f12e41c3443388661dda330c3b310ed160616f82fa8aef0bec00f83ee8acb119c421454585b60bea29cc4850906108a298c03100a1146e02282848a33164c06f45118046015a275c409051a12fe2ac853f076d0e3601b827e870f0e1c159838c832f08cc0cb44af81e22152181c02307450ba6174830288df0444036427d806e09f2236c35f0a3111ae28d857688c709a42ba8378889b0b6441f4409851a239a200c03304f90fbe2dd826887470b64035437188c612220b9c401056a1022025c04b02e50c3e11184be86030a3417c42cb80860bb441b41eb88d607ac427409b8422026a11ec53904790ab61658300838f05bc05683848387238403d40418fe623e402086c082930c5c1fa410d8732238a020c71111ba01043f8408f87d21284202404180820a2c0478033021a151c2a081930ab622ec4738773005201aa086c033003a096c13582690fea239c2ac85570ab6152427b827f04fa013c028847f017e037424588ab11a606b400240dd8b0a1554120408f8fb20104019801d04b60a2c06e85450a7a151c2a0853f0a92064c2ad827f04fa013c02882f900f611fc19b80bb015a07bc0b0838f021a24241c2831f07da0f14282835d061e0dc419c88450aaa167424684ed035a023c0ac846f089d043600e87b90fee210445b877301f20d443cf8319010213b206ec033003a096c1358269075a11b406e83b70636242408684f309ee15242ad827f04fa0be403d847f07460dbc28288ab07e210bc2c585650a6a070c120410d88da00cc027805103de05242a4810c829307bc13e80ad018e1d94287410d8aae0be403d836f0a5e22ac1f783f1085e162c2c68511018e071c0e1853081bb1ee4337866d0fee210422088b70ee6224420180f90ff20aec3cf814901021d2c002818509fa20ca020c28b00820434019801d04b6151429e85470a8213ac2a481930ab609fc13e88bb009e014403d80bf02c20e141f68413055a0c3c19c856309ca06040d680dd01090e16217858b04ef16042b283c7089a0ce2086c36d006600741358269075a11b413b85570ab6152427b810c84ef01ec21687fb096a1022086c8bb009e09f405f88cc80830a2c02086610cc61ec4084839b021a15042ad807b085a1f6c25788f6821b00741348319071a12d43ed4041803a096c1458041021a09da020c36d00660a2c29e85470a8214fc2a481930ab609f402782f900f60cdc05680bb071e10b402083ed07090106019828b06a221cc45b87bd0cee19d43ff8041029a1d3a439c10907021efc3de877787e610121c2c505061e0e4c439833884ef00cc00e825b04d20e142ac855b09ee244413b4765908a09021c2c01d04d20c6413583ad0066096c17c807b071e10b4481838504ee244427988310a9222a447f42778eca09dc3bb438584b622ac1ac8383070a042447a48ff91fe224413b87be91ff1ef433b86750ffe042402083850e9e0ae416088fe9223013c0488004920710b41d6803309ea152c028890304fd243e27b886891a700cc469490d86de09a2485c43b00812426019801d09ea152c027805104fa02b40f780c70a1e21141208339062213b244dc4410736226a483c2c1080524161d68903878605b41f049018a0a0c3c19c489b84ae226a47fc427030620ca086c029021a01a245dc019117523f6192832b11690356220802b0776035224cc8e505f109de08488b681ab01a413b83810811032606a80c903c50fd6204840309320fd247dc3bb112123e615087ee91ef12d41ce838905820ffa47ac4b50f7923ce12b815291e3095c0d348ef8722046c16f88e905f123b6281855c91d714142ab48e98aae20c42cd48e787220be2472c1930ab9238e25a838291c315342ad48df86be14ba46ec2db0fe1236e1f9842890eb034443a42038936080a455c2e11155236601482d31195235e01b82e300e1235619e828290d300741348869009d234e1ae835b003a0a3c13e804f015a234a434c31910d1234e134826b04fa09fc18e83a30b21229615288a491970a84465433385420cca1d5c331075522fe07588bf01d1228e16b810300d1210e0f3847a8bf30614419412f825e210a2fbc5430a8e142c0c980018002025a2fac29b0af10006000804e876f007c451436b8bea17dc13d85f886d30dac1b483b7077e117242ac019006222ec27a84f30a2e20c442a48d18236166a43fc32907570a54138416980560b4c19482a104e1035e0b483ab02a9032e06b80cb03c5080603c8201106d06ee0fc81ba893f14342bb4201846621fa097c12f058e03ac24f8200865f0ed419748cf87320e0a43cc12f10f1233618683390646157c2b148cb866209c2464c5330ad60ce4120835b06f1231e1af811b0a02037a462c0c50a6615aa425c0251095230e02381e290ab046c42a80709183020404b48bf845e14ea45ec031009d22ee060804e8af30bac2bc421b8776086a45cc02300d122de16c806c914b0b4445240a3814611e405245ab85de16aa45ac3f707eb0fd422e41bf88ee) (ReplayFast.packedGroup 6 0x1c8c22083bb07bd07ee15081fa8c130eec42d41fb86520e642238357069e02cc06c81cd03f61272283c7150a0e017430586090c8b0c9c34a456387762492283c05d0d35115e02e86d28893017434c432785a20eec220842b064e0fd2215c2d1054224721d3c4bd0e9e244410083b9116a0c9408643118cf60526402871f00a6025601483a31031014e3e58311074e206416c806d00d603bc00487f302021eac019828f00420b8412e80530c8a1e141f6835f088214bc282854b0a7a24b41358269066e0eb418c814908ae0fd2029c0210182020427284f30a0e14f4029809502b609aa188c3ab0fe5021618880850ac60ce2097c2d700c6228c1b38103025d0e9e02e86ca860b0a9c2248304824f0a9c09340ed857203b214fc2bb055e22ca065c64d0c96078a02ec05d02f624fa02ec72502f610ac431818d03160c0c1d38939053e032c02e43a78856218c15483a688570bb4215817b0882068444c83b31056164e15483e4819718a4065454387221bea1cec39d02a514a6196810c8a2b110c4ae43a782f611044ad842b03160e9a06fc11b0b26037a285c3b70a8614a4285831f0a2a02044a3811911ca025a1fdc26b04d20eb418c83fa92db110441a430185b60c0247fc403116a0a6c19d88ff0291237646e810c92d70eb44b4c44112cd12ee0e784ba92cf12d40b944bb839a066a1fac17309760fd23b0c2dd0ec121ee1d6887a92cb05ec4b0414991ba05224b1c9590b0924ce254845c906b093425b84e28b0300c429882df0b0201cc0b68834842b0dec0fe84a10429226622088988e9f1104499459187861d3a2c2c38d0f72235c4198163090216442c248f7855223da4b0c03d109522260da888892bf0eb40bd844710e9257612681a692b712141f249599066104c1c64957904e06824aac82707cd1116153844492a702b446649518536253e22383e6929b09340cf40b181620362109c257088e22720dec215037a084a143c03d050d23fe0068282905f20bc1db44e189061382212c44705d60f2c47f851b084a209a4a5c089104d23fe22384c69183125c11a84c887df0fbc17d483b853e23fa263c3cb07c910960c784c708490c1e15b82b1060d0cae195883a888b1114184468192721a021c3c10f070d14ee1d084e0840f081c29d457d8afa013a444c1af014d0d8614682930d91020e041808106c1107e46088888837106c20f83e088d7251c235846c92930c6443b4575876e15d44a348c1800e002409280f91181251e1af831f01ea0de20b5c04302d60b2a4a2c56b0a26031a423c48b108e031a22dc45b0991250e12d854911a614122c8c55510a90c7618e831b0b2117de00e80c1076e0c7c07b85f6889f0b743f5436186c2113a3a7c183084915f604884e4832f0bb43a7416b85da065c0b5857c90e700e4439494187221f9249fc2a910d924f6085806686a70cdc1a9484b8552212a430c4b910c124e6176893892770d7c0798378901f203c14786ca8583021c07e80a4832f15b40cb82ca8453063403e82290345080615982c1080904a6021856d0252080249cc485090e010c14443fb85aa05cc1fd840680ef06340958076926f0d7c3574515876e1454236493584a205e40d34933897a05ca498c485051122be16a88ae925f0b541ff82c1070524b61708400842f06bc0d88216925706d40d880ea925301e409682008b770a3417d4545851a151217fc2690b760bfa0a5c0c902950e2e192838a9197121c05c81e2918f133c0cf44ed803a13b233bc0f3118d102616d840888df0a4c33b427d85c609f206ac2d901a902160d6808484db007c136438d85c60e321d5c2d708dd00b601688ca841b00b41d540a1841a0282421c02b1085026e23a809a924f0e3c1c449258882216a443c88705f5244616a8910910f16ec135487585520f9a439c02510e916862d08422897f14f413543978532221a174c0330cdd0b2625f88e683ff0b6c1488872824f0b241cb82e881f703ec0ff812701cd248e1d68894918303a415c8078829b00c40a64869904e069a432c0430be914361318864825f0024005812e819f03f4043886880030e44149801d063e030407b80cf0326143400040f181e22302490c0331175247e1dd87b0923b0eec137491b804e0a64138487f859e21fa474c2df11d2239a063c3b7018d09f6147827c923300ac194884289230b7c473442b807216aa212c42b05761092210c2d900d1107620e8421058d06ee2348490813f11e404f81ba8947058c209848089231244251491783da1232249c21f092511f623e859c826f02e409b4915815a031a489c46108f522a623a81b888fb16cc23e4493892611f20eec2e31151028623c80a103b9244625e84048b9f17442e780149113049407c888900d20034157807892130c4c19f405580ae0f7402a490781fa20fa481c39105f9238e019829111c601ea47fc03d00b123e6004806891d7064416542f791d60bda01ac035023a01c247bc0d100b923d608c8239028d239605d838f02a1238e47280508247041c03340898112048c07444fb830a13ea46ec2b3120d230e08f859a91630b7417d48a9806e20c42a488b100e5037e1af80f301bd21de00e829304d11ec615083290f610fee16a82c107f60e2a439c03304fd0c261cf830890b712dc0b9410d85aa043242ac0af0481213e02288c29087))) (q (ReplayFast.packedGroup 6 0x145c41880de853f00f414283d300b1038e085883e816b12dc21940998e1e1b9c07a86ee811702d40718099011508ce41b823300f1099e16a84b5086504a617681288387070c0ff421b80860bb414242178d1a18a400088b7020e19c2106c29b098d07ee16c884083f3041c45b41d981a60aa443341d780ba1fa20dac0f9117106ce16883bb113d06c616888fa82930eec1f1410f905a0f92073c01d0855032e1c8801f05920c7c155846280930b6c2754041804601aa000c68d0c52010432d86670606012406581d701ce00040a484af0c76043c31c41498606075c060801d05b206cc0a48635006213ec23789230ca9039e07381b5084206c441e810b0cd906c607381b0836b00a40d8c647021e190a073c1b1036a07e421080290c6623a4477811901ce07620fcc1f903b223bc319810b0c7107e607e864883b30e4400e86350c8212443ff80290ab202ec29f89491111075e30682df03ae185c16484910c1e15642ab80290a2e20c421080df01fa18420ebc10f0c25032e181804905261862024c0490516086c33e40498cfa012416f82dd0c7e0fcc18a4049860618640eb81d9060600ac030825f10be012401782d9019607e443f863a83f3239c2ad84f71176083431940cb83ae0764181802b00c2097c42f80490b620b6406588d103f213dc2ad84910d16040c32941f98056018412f885f005e0b6445d820d0c91032e0eb81d90056018412f885f009200bc27f883109ee155c45d84910196083432340cb805621fa020c65b0c52199c02085ab000e07e41d181d703aa072c0ec80cb074624f433a41f98cce20e402e80410b56166400381d503b21864099867d114606ce000868a8083017403182f3036606d40fc868f0c32010434182610086005401580290cfa192400081490d1507e60ea81d902661a3c2b682f300821a0a0f0c19105de0fcc21b84268293040c0a441ab810219da0a4c3671255043e08884bd042d02a605281f9015103561dc88ae810b092424e4053810a014c01483a300821f4a042c6fb00830214029804100520e8c22b408580821122041c3b90cc10106041805311b2020c0298029074601044054083821e014c06a80530e3e020c17082910292155c2a4892d0ab613dc2ac8033011a0974455872300360d7c02784e9017e02120a4c8e70e45020e041810f80821c5206ac2d1112d020e19980528083014c0208083012b00a449e408380820fb4147805305c2097438f8083012a1c8400e828f0066097447385590aae156c29f80050a9213dc0d681ff08fe250a04ac01d021e0b5425e83fb0a7a1504282855b06b2249c3de4083812a0a3c170872311ce15642ab855b09ee14fc1f682e1010502561f682e104ba025429e85410a0a156c1ac87bd071e218204ac87706320e641c34041803a0a3c0198053011a0b84020883d00520e8c04a87f711ce15642ab855b0a9213dc496829f05d10256020809500a5010602087f307da0a3c170870f0c3e18840a488e6810718bc31889428083014c13c805d0e260b54020832d0a520e641b1855080a70b8412e805d03f6014c04180d50d761a941f682d900da20e435a828d0d660eac08086b7105e1ab206ac0830ed207ec04180d510721f0a06ac05303f6020c14882e104ba0fb406a83ab03561f3441787948357040445b87d281ab1eec041c05303f6035404181ab00ba099a0d5c2e100660a440d5801b03c2239c2ac85570ab6152427b892d009e0a7e05f825d115600141af808483c320e43bc41ab852200cc170825d003222ec27a84f70ab6239c002808110721fb43d18809020222da041c0830356017435341ab8106014c14681fb003e06ac07b8391063e118c02e81e1126e040445b86d283570354041805d0d99020e02980d501060074019828d05c21e2447385590ab614fc27b826b02b201420a4c5590aae05242ad4083803a00cc14682e10bee22ec27a84f309ee14fc2a4855b10ee07fc2dd832108fe0f1420684130a4e0974455818109ca06ac24a808284cf20e436141498a7e13dc4a140d580a607ec02e80d505220a340a440d583f603541d581e180ba1b020a4c1690d8503560fd80d507561dd206ac053006607ec1d588bb09ea13dc29f855b00f610b40a480d50ff5052601983ab0fde03041d5846f10ee0eb418c88dd0ff5036614686c280a71f2c3c381fb0622014c13383e701820a7c02e8441029212140f081d308a21164241868501b20cd418f85ff0c061044300429f83f60a7c188c83906210f9e02e861502910a7e0fd82d700da07ec029810308820b5c035800704ce0a7c1148079026607840a4405383f61a2402943518542253a0fdc1fb04ce0d44312814886a30f9c0fd872500ba1a643748033051a0b8406082c9117611bc27a84f309ee0eb429f85490ab621dc0ff892d05f20c641e18337071e0d42215c033051a15642ab855b0a7e152427b826b03fe24140284351888201741f0835102f203640ec81e107fe1c821f3c1fb0dfa10ac1f386f288571b8c14682e10df20edc2a0855b0a860be21ffc399096a0b5449788fd07fd0f9e220861d0c360e9a193c88f085507ee38a85070e3e07ec37e861d0c360c9c37943e385420f8a0fdc01b00ba0a4401982a103f622ec02886eb02da11041dd83e683f70a8414882e1081613cc27b85490ab607fc47383c303f6) (q (ReplayFast.packedGroup 6 0x1560258055057e0ac4202815b898e1c1a0a1c26504c2059a087c2050b7102c6009800b001e00442e385cf028616da02ac0550162134c2ee40b180aa176c21c810f044a0f641ea804b091e02c40b285d50ba6170414e84190b6a0c3a058c04b0161043e02a83d909a6177408785f10bde10ac2f5410f87b2015426985dd091e17642e985c5043e11f41b840b1801e0adc41b8233087221c202ac4390096003c15b8055106e08cc438405587ba172421e804b021e171c1ea85d5009610e421e83d904f6176c2ec85d30b9a0e2c0f68055016211ec0bf85bd0b3a169c0b2857f09de170414e813f0bba13442e8410f84c21f8a058c26304c20cfa02ac3d50016098c00782b701660152025c04b0bb6111c0ba85d908c212242d2858d0162043c1e985d50bae0afc132842f081613c420985c1046a1324229844c821f175c132826107be0f3c205842e8163012c2ed85d908c212242cf85530b4a163422385d707b60f5c2e9842f081613c40dd82310b89012e2ed85bf04ca098422385d70bb20fec2ce85a50b66163402580b10bba21642e0842f081620ac27840b18b7e111c2ec83fb0b4e13bc2cf852b04ca098c13084d50b8e06940f4882d0b8a0f941f0884d069a0d1c23b85b70b9607ac2e1404b8bb616fc22385d907f61184009800b001e00442e784e309ba093412980b10b6e012c2e4810f07a2174c0ad85c3037211e42e583730625043e2ed844709ba17642df810f0b82175c1fd85a50b1a1754209842e821f111c2df82bf0562099412f8261105a10141f0815709d60f02025c5d90b7e0a2c025810f02be1702058c5db088e138c12b8253049a004c008800b001e173c2df85d70bb20fec2cf855f0b3a211423082b1056e0c1419180b10b920bd43f940b186960d142e585cd06e6215418685bd011a02c21c5c26504be117c2348461078217b2191c00b001e21220f4c1e90433086411d42e7803a0c8a156c2e705590b0601482c085570aac469436386c60e2a065c0f70195043e1328261021d057624b85e702ba1792285c25f04c611e419a449782ae05642f444838906125c2864507804209aa282c8310a9225620b3c167079d13c62ea84110bb913ae23b85c2898f0ac4005806a89830e4426044a781a60aa42884325864a0e0a18bc00700120cec18b82b905050c4e2cf8553094d08be230848f0625080e37984c70e1d0396072822f0405112e0f980ad122a143c28988450b4e0ce4225847a815711fc0b180aa89d300841f744c781ee1b9a260c2df01be0bf2071c2d301c50dd621e8966866303341988374867f02e419f4281890e1214140424f849e12dc42b42c386c60b0c15c80d4895f12a4258850c894b0b64483449d85b60a444734499820216c214ec16308321202059c0b3053901c616f807111da124224ac5410ab6151c0c9853d106216021bcc17b11ed09b618f825b06f215bc2b985050a820fa4449826c811f15c4297808f06f5119e0c284628487021c07e80290485118e1498031065a13fc3314459846604ca1e2c01d104a14c211ec0310aae20c41e2403f85de00fa105c1ed028208f43b942038416080a22bc17b1075115608888b688a311141fc4309854e0c221fcc2170d0d0dd6150886684e7111c3358447087e09ca189c375094909ce10b866484e3041c2d8417d82fa001c14b87db056a0fe41388273062621f2055c221015613c2226c25f056210141e044498892163c3b3444981e603dc3b144358046019a1c9c57b07250e562bd8394885710541b84429891210562c1849282ab11540aa43b981e61cca04cc0cd01310c8637f80530ded0c4624184dc853b0d14142833e851f034c01e829d0a2107be16d801d051e00cc18083110ab2155c2ad853f0a9213dc134840100a20c6c05681ef128a0ce2171c03705c60c82111c415044611ec2c184c2855b10d41564199887a076a0b2c165033108b607a822c83b7076c45a84b1077205ca0edc403080a0ee41d98932839b042c226417f83b607340bf442785be037c248428791ae23b418042438a7e243a11fc033062107de0fb88a88383090c0e0823e826b119c09a856480b300f414c8027110a01641a183d3050d09561d08254825324e4094440d84ba22aa05ac2d901690fee0f8891287cf000432c4125824a15b21f1c25710ad0f160c28662870f20c42a48584864310a421181830786214212ac25510b906360c6871081bf156406f8556831b1fec181818c81ab0ecc06a41b3805606ca114c2a107c90636190818c807f16ac01f8191087608a44ab43218ff60b64388418d8d821f643fd86710ce60c9c3f7801d088a1fcc2208321031a1ff444883ad04d614f42a388310a92064c19987f100660b6c0ff8051078605b40f081a110521d32199c29b084906363388673064e1fbc00e844106420ccc0c685590ab614fc27b826904d60c641d68899075a05cc339867102b2057402880330fe20a6c47f84750be5063622287f305ba1ef41c7818d0596068c3f8825700a5063620584450ce619c40c6818b093a092412b80530fe20a6c19e87f4866711143f982dd06421d34018832d09fe165a196c01d09ee15044458530864311143f986730ce20a4c19387ee862b03e42d8431185b60a4424c424585ce1302116c01f0a1506f60e68245045a06f2170c4b510d50b2600c857c81bf) (ReplayFast.packedGroup 6 0x155c2ad853f09ee0b24134409d84ce002c3d9844105ae006c3e482db0522000404e8135027e0bec17c838f0faa141429e8375075a09ac32b810e827f006c01982db052209742ac85570ab614fc4188549013613dc41988d703fe10040288163044202bc23f8171039214cc2aa8587027e105c480413f8f8e122c135413580160b6c14880010e7218dc07382f9071e0dd4087c4b5021e076a04ec7b3013a11543df40c780360b6c148825d0ab2155c41885490a0a20cc46b81ff0802238c0c38417031202bc0b8815b0a5d027e00d803305b60a4412e85590aae156c418854909ee20cc46b81ff080201440b18221015e05c427385330a3a161c1e383a50a5e0d7c090407b80f622843e9407b8f921ecc04f87d3081601ec16c8895075a02ac3e140b3801600cc14885570ab6077409a84f705721074028816d118d02ae00d803305b60a44135846f0a7a151c2a4819303fe10040e38050813f1f243d9807b085a006c01982db0522097417980b3013e1f143eb80530e7e141404984f30a7a0144135826902da0eb41b783e1078607fc2a5854f0a5e140c2078832813f006c3d987c900660b6c14880ab00a213d427984f70a7e20c42a4855b027e0be40638959013e1ce2063c7c70e8209ac2c2826881571ecc216801b0f920b6c1488171028202ac17c838f0faa061423188350f6d02ae01982db052209742ac85570ab614fc4188549013613dc41988d70bf207fc200804f015e02ac3e3850f018d05063d9873d013a1f5209fc2d90f920a4404e87c700d60edc014876c81671f0417987d100a61cec148813f065a13fa03dc01b00660a440e1807b11c60f0c2ac85570ab605b40b8853f09ee013c0a0843b045210ec205829105b6152420080ad106205b41e1814301661f1416c81e108661ce441981350306231a0a1c7c10f9e221c16c8922828301ec2ab8831028605020adc4e706be22020a1c2f311421f5c02985f90e7d050614882db00f6155c2a484010066156c27b804f015a20c42ac853f038611fc471825d05e6026c09f814100a617e420682ab0e71050605987c6827f1f4402985f90e7504d601988310a92198c2c881fe821f0b0c19240e58a9213dc15540b3908e221a058c3ad04d61f0a051c26b0143141429e409f8a7e2434206409d85e6014c3e4409b835a139204cc2db0602238413f409385b6039c17c408d8ab214fc283405581760ba2025c361101d004e08084208023121c1a7400f81ce1022005c00b0096133404f85d903da177410e823b0a6e149404f89170bb1002e005804b09720632005c00b056201ac04680130022002c00785cf00aa012c04985c3035e11d42418882812701542e385d903da012c2b285a709de04fc0f285bd0b8a03942dc814103810236046826300aa1384025826508a212b40c6408d811a024c02584cb013e02641ea80a100aa012c131800f056e05fc0728151013a02cc2ec85bd0b96026c2e640a1809608440fb40998096024c04c8211009611d413981b903a612bc38340998096099412f815d08e2026204dc1ed0ac102661fe83c0811b1764378804b01260154058809d0136171c02581ed0b96170c3b984650b3e14ac0d4808d022e12dc383409380aa012c0058011013202c40a980a108e612cc23a80a30962080c2ef85e30bc2024c3b540a180aa026405881530142012c2dc865d04ca098c256815b08b90286139830707cd027e02a85c68133026422880130022002c00785cf013e01542e385b90282012c1328263095a120c2ee85d9043a082c32e85cb019a142c09a409f8966012a04cc04b057a004445f809f013216e204fc5890b710156087804b0026002c00780110b96015409c81430142027c0fa85b7011a176426b84d903e6175c2e7844b0b9a0d042e482f5072a1232050c0130022002c007804b021e172c050847300aa04d41bf85cf06da170c09c839302c9050e02a804b021e172c23981430562002c0508069041e04d425e8706826b097c005826300221e4c19a40558096043c2e58473014216e4158800b00d2050c02a820f0b86097c13184b90bb20cd40f3808d02690156132826302b6059c22e81cb00a9059e0e981df04b1050e158800b014201a4087804b057e099413182b709ae133c12b824d08a2172c2dc85d708e6056c22e84850a72050a0adc2bd0022126c25580eb0b1102860b3804b02ea0284239815b0bb202342db85c303e604d20b3c04b021e172c04ec09d02cd05fe2ee85c30b8a10540b24175821e172a0b3c47302b505962b285d882b7097c13183810669043e087804b09ae133c2eb85dd0bb207c42328223085217042e28227040d050e2788690821f0c6402585bf021e133c0a1815b0bae13c42ec8465091216742bf85b302ca174c1ed804b001e136413182b7069e02cc1ab41658286175402584cf0bba12040e284c282b7135c025410f8096135c2df831900960afc13182b704c2043c21183d709b21542087c4cf009501560ea8258809701542df804b0026002c00780110bb207c4246859d0b3e169c2d9855309de056c2e7816509a6177408784930b89043e2ed804b09a617740c6822f021d059600980110016003c2e780550b7e17640f885c7043217140c681c1028216e4104816482b7012c26d84d10b8e177410e823a80970ac415f84050096056a0b2c1570b85)))) (q (q (ReplayFast.packedGroup 6 0x247c220806f05e61c2c48882c5005d020e0418728807f017402b800f00f60db40478729007e00e434d895f0e0d023e393803912d61c12046c91f0e01020e48f871880bb015c36f805705e61c9c029870480b710c425a839906220ffc43783b301061314195810c80af003c024c3ab031900fe01c83b1051a00dc06f83010a8a1414279853d11760ba443b80bf027a016a012c28d05b613a42a28025070e155a017c4b5073210f418882f109c600bc26e822b08b6035201cc021051a028c012402f896a0c441ff402585b60a340108886802f0174382400f802e1c9441c807b103a003c012802f101500d60808434805f00dc1c8828d011a00842048287013215642ab811d0a7e20c42a4826910661ee406e84a2804b202c16d89030aae20c401a88330a9200dc1c8825d051a0234010809905fe1ee41d7809b08fe058c120831d0ace0d74296802505ed003e40e800f005e01ec1c8875f054a210c16982a3004600e4436805707a6029a017c81d001e01ec01781d700921d141bc8730805f1d4c02e87de801f01ec40e800f0da612742ab8831106615240ff816308fe0a4416d84010ab613dc2ac857111d2047408f80370722097400d8531117a026c0b8813b1191003e03d800f103a1b4c0198291093a156c27b88bb0aba148c1c882f3003601440b6802f10160b4c0388053007e16c421d81910b3203bc47a81a480e300b4398403f805a1e42017c77111b21f7a007c2db00f60a3440e8391081215642ab853f10621524007803700e220cc01a838d0f72047c0b1847f005e1b4a007c07b103a1fa4000808f001e00fc351400f8876003c03d408f85e6023c35180530dad023e20485590a7e0a34010826905b602341d7855b09ee155c2a4804907220bcc019823f03fe100402880bb017e05bc047409387e214ba047c47f0632097412085670a5a0f1c029863d0e620c7416083eb11be1cda02dc8d7119a13fc2a6827c805f097400e823f10ee026c4628854804b0fac1e34017804a016c00b807b114a0c0c38a844102f6017418182db051a01242048021055203fc017803710961b6200bc02500b6005c03d808f0002024c30586450d2d024e2208291006612742ab855b0a9213dc0ff83c3003601440b681490e29023e03d805b004a005c1c88699051a1104049401780f6023c00b408d851a0234204408f886e000401f88a1016e1b0c16c84370eee1284000803f07e601841c88291006612742ac855b0ae213dc45d801b01661cac0e684a50149005e03d84411142005c05b86c305b20e4416d825d052200cc24e85590aae156c418854909ee07fc20088bb08fe006c11f8051018a02fc0b780e500e2230c04d813b0a66023c2b5835b0671039639581cd0e9102de16c82db04ba0a3402484090ab2155c29f88310a92003c010826b04d20eb41d7840307d2237c05b8037006a0e343dc809b0a5e11fc1ae831c816f1a74252869e802f0b641c882f300a60e8c0368017005203bc07286c7016e1dfa072c39105b6097402484090d56194432785590aae156c29f80e5011d016e02d83030e4103fe2ac85570a7e1524135887b04fd016e012872100f6000416c805b112a0eb401f8131051a0b6c3ad808d0a8a1b3407f801d097d016e02d81319142201a068c0c109f5016e03d80d100b60c041c7896d031903fe41885490a0a20cc01a838d0f72058c1c240df803a00cc14682db0ab2155c2ad853f0a9213dc43b826b08020ba445d83b112a5016e14685570ab620c427b80df039a03fc01b805b117617e436840ff8d42248439640df8ff217e43a540d185e6014c40f40b7818208fa053c34906860daa012c025014e22943ee40a7804a01ec0538703016e127434940b78ab613dc380869305a200b4148803311761b92053c8a10fb9009603d80250e0a0a3416c80210fca10242ac853f04d60eb444840a587720dec1af873480b70a3401082db0ab2155c29f88310a9209ac13480350f720ec44664025804201ec3f2804902821b9403d80b70fca0a3420485590a7e09a406f81410632155c2a480d10552009436e83530f710096098828d0812156429f82690632050c01c884b02ee0aa402d80d1004a021c05380a5002a03fc0aa81b8828710242ac86ed06be10320a0c0490ede039e0e6818c81bf1c24024878f0632102416d80d105821e6c43980df0e8d02de3f286bd00f6102421e80e68017002c05b40d58016035209fc00b058d0056005801480f71bec03d802307461f4a050c31f076e02841f740e1851a15d2058c08f09f9027e28080e0813b0c0c0eb404185ae010203dc07b0d7101ae00d803304ba155c04d8557013e152423f81fe807f16ac00382ef087600fc03582b50a7101ee3e9807b016206c43d987c9013a1b6c1dd8441000204fc32f8326826b05b41a840b18f6601ec3e4813500360a440a086db092a02c41f98441003600cc148889903ba0b8c279805102da106c0d04141888200cc148819105de078446d83c303fe152c2a7853f032601440b6819f099e02c40b9413580f61ecc3e481350db61bfc220801b0522125409f83ad04d61bd209fc01b00660a440b9813f0a0a13cc028816d0342069c0c184cf0cc613fc2a681ff082205642fe413f8036238c0ac85fa826b01ec04ec7b305e60c8203dc09d02d201ea04ec07b013a1f4a087c01b0ab2) (q (ReplayFast.packedGroup 6 0x1edc03d82ed008601643fa82890f8a0f44492405985da010c19e8066801f003c0c6405385b20e8c03680290225003e1c882f300a6016416e80950892003c03282d9074620041f6839105ba15b408c85ad0aae15bc473893b05160c6418b819880cb200c3be856d07da030408c81450b5a147a007c7a100860bb4165823303161e9c28a81790105000e3e18715016a02fc16e80650ea200c43ce80ad0cee13f4001800e80cb02fc1c882dd0162073408587530f4e00c4056835f023603cc27e8065028e027c2b88239042902c605f839105ba11243a88031018a1df43b182d9015a0d7c33b84410161031601882dd03561e9205fc18d020222dc405403b81f210ec125806d034e00ec159894a816f0bac14d8281084902d622880b48163000c05840b58166203433f83328117000438d401581160052002c0050e0902ce0008800807b0b7c3b04027910a00f414c8026815f11440064059927219e2006c2970019009e013805906860e5c1578282801b0b3c006402792360abc0138299053e09d2049c29b079608341ef816d075a024a008c0010fc100361cc87b1065221fc1da83bd001a004418b845c815b0b9446840ab85361fd2052c06105aa244425e811105760d8c06a8172814724d40944083853601f4041400d86ca0032050c43d049d024e14983c48123096c417408f8ea21f0c08d87a4811b25043d94083909e23540f1408186760d5203ec487126100de01b88a709bd01ae021821b06820a22019c033016a0632023c3910d7100ce019886508620bac1f983cb0b42168c023806b0c4610c417583f300f9011e0ca80470be901f629c833280d71c1401982eb07e610dc29c82170b520f2c14d807c808b17d4022806a80fb063c28d806b904e0832033c45900f10196290851f0a2e20c428c405181ae0a22027c391023611aa002c28f000a129a019c0330e3500ee0c78247034500ce01980b500021fca01cc2d505c100ce000871e805b01940438014804b01941b4813e803f0fdc195400d8956233a002c03b0552034c00f81d88003019c1488279000204e4016800505b6097400680330c4e18ac01c80a10e4207bc012842f015602342c583af076221dc18d836f0106024c29a4039800a00e439283ad124a0632019c00d00ce006c019829104f2000409c802d000a0b6c05087150e4218b403e872700d610ec17c838f0542095c1f1853b0662128426286e9009e13d427985710a92023c20080f506be0cdc1be8319069d013e1508451009e0204028407d800a18ac313801b00660a4416d80c705f6141439284f3077601f2040c0bb02da219c197835080fb04d4028400d84f2000401680050122028404084510c5a242c220825707420f8c29d8055049e08c44608077025600340a8814f00fa033407681148143024413c8001113600b2048c0050e49020600286de80cf00b413c8001000a017c34c405780ee015612b889c807f12842b88376806f12a426f402d8e0a00160028279005a13e4000402d805a0a4414686c305162464002402d84f20004002808102060d9c16b839b071212e447c88be804320e44034005907209e40028001051600b425380d30076219c00fc9090b5d001600f8005010209e4000841f01f222dc3ae401f8042007c00282790002017c04080f9116e107c02b87530d461cc41db85470a82064c2ad82e9060202ec01f4021810209e4000841f000a019c3a2401f84f202b4000400584f2000404080f9014622dc2d88057000a007c41088090f16008404886ce804300dc16d825d021e0bec17c8505071e095c279805502a5007e04080f90b6222dc09c80db00ae0b6c00f80a1004202fc1db831f0a7a0fbc282808e81431b14048c0350319007e09c82db1016007400f80a10f19007e16d80a50f21001604080f9014622dc057800500be1b3a002c08101f2028c45b85b1015e202402b878b003e102c01b82db04ba001408782f9071e053429f8877012209aa057c40b010203e405188b70b6204e406d8057016602dc05780bf80be1aa205bc08101f216c445b805f0d8902ce205813905b6202c03582fb011a029a057c3b7011e14f2056c3150101028e04080f90b62028a047c8310a92023a051c0a300ae0b6c03387df0ee21f9c00e831f076e02341f740a7876e1e32052c06b076e023417d40a381460b643f440a3810206d403386be81230e1c04884f305cd0206024827900020264033808110150266138818c810309e40408000811f235c419838d0f7208840b180af024209dc28e408d8a7a15240ff801d0066151c0c9805102c219bc16d8401015a14141c240818102017440e4005803a1254019825d10ee09ac00280828103023400e803305b6020404783b7063e151c1f78193085a01440b688f0811f015c02e878c810713f42a5855912c61512040c08d0102019c3cc408181060c7c04084ec811b0234047805f0d99023e046808f01321abc18187ac8133095c116408f80ae023c181878c811f015c353408d831a07e43f4408380ae1dba033c279000201760fc818c80b714fc1db872e80af09e400081050052019a01fc38f11e500be1f488de805b0a4406c400f87da237a000c00f00ae00b4000805b0e4900b601f805d00ae003c03d8083005e1c5c1678853005a1a6c375829100360342017c00f00ae00fc02e8001011a) (ReplayFast.packedGroup 6 0x1b84005875c800b0014001800f000a000c02f86fc800b000c00287b4800f001c4054011800e1f72007c02308ae01ec02f80028017008c3b240078006229400340098006017c0024007907200ac01380038006001c00586d2800f001c17980330035001e00880150022002c007818d000e1b3400e81cd05ba0b6400582f30066011c220801f0026040400486a701ee09b41ac80eb0462093425b84de803f002c02382dd05b224dc35380f704d9007600586b88037002c36a4007831a003c005800305e611440038011009607e41d58107012a01b415a82af0496007400d803b087614e200ec1230012007407d8212803b02541d581f90496006a003c18d001e002c00184510022048c003801f051615e4083806d05660abc09180070012092c010812501f6022400e80e88043048c003810700da0abc00f828b05060a1403e8095049600841e68025037a068c1ea819c804b04dc0a5402184aa04a200fc123000e041c03682af00fa0acc0048095075607e4125801b024a03ec04480e90076092c00ec07d0536209c1428283033a0f3425d88ca80371ac4367822d0d51003616a800c8023002c34c400f8d7a002e007800b0fd1003e008800f002b11540c6401180161fa400587e505e600cc008800b00060a4c046844f0f7a156429f83b70ede039c00740118022002c3f2401180161fa409c800f0016000c00e829304b60bcc019844f0022039c3a18031002a1dbc1db853d0a8e20c404d81930b36198c45e853102be088406180bd0cd206da00ac031089e0a4c3f5876f076e0c7c2bb80910a7a103c2b4401185e600cc000816b0fc1003e0058704801b110c25a896907321014100831107060ea400f400b8016012400584510e4a18b4022818c801700541798001001600cc475881480170004006801500060a4c2288025001e002c03d80cb00d20e8c01487808017002c2b682cb0316010c176823312720044096802f1251004602182ed046600e42b6400b804a0a4c00580370fa5002e176804312720184014800b003624a2007c00d001e0174034400f802a1144094825103a2010c03b8939001e0084411400f802a1144094804300ee24e4008800308a2003400a80250526063404a804300ee003c2ac853f014d009600088110596062c1768043046615b4012802d103a22dc080803982660744041402d8596062c1768043046615b401280010d0200b40968879103a00be1298020805b014c40e402580022044094825103a2010c03b80010d022074010c44110d1006e1768043005203f404380a9005a035c035400b80860bb42b6806701720144005401580360054228809e80370054001800105e600cc40a843b0125005600a800d0006006c01e82930ebe008402e802500b61562010c01d052607ec252802508860082012c8e70e79008616c825b0ab214fc13583ad080600bc39a401b802a0034001801b00421f5401882930196109c24887af0ab2156c121878e8043000c1498451004a008416c80e70ed201ec00e82df05260edc2a385410326156c32e88bd0f7a0a6c0cc80bb071e0202012c03105261f4c21384910f5a15642ad853f09ee009401bc0cb0f19009601480ce804308f4248401b803a0a4c233882303f612541db878e802b1d6c0018467103d0036006800108a202dc38d400f80aa22c2006c00d000611443908725001e1c9c000871b05ba0074149893900860bb40cb829b079a0f243fa8543067a0cec3de85590a7e09ac1d684410492255403c8237006d003e006800f0e4900460e781d107420042007c00108821c6c0218056801b1c9c04586df00061c8400682dd003a0a4c2a187bd0ab2156c29f84f704d614c41d6816d12a1003639280a10319000e00687dd000600340578001123e1f8a001c00d00061f92006c00f0d86003c0128451001e000c00686cc801f000c01f802108a202dc01f80030042006c01f84510006005440383ab05da04bc00782ed0596062c0218233127204a4084825101920e7200dc03f0006006c010c0b302d200044508812803700fc001845110720084406801b02060d9c01c880a80371e7c41e808f0ea20b742cd84ff09ee006c3e1803105361dec060804d02da202c220895b014a1fba022c443074d00fe05587148057000438e401188860212001c0030056004201bc43d006d00ae01580030fb900ae00187e903661c12012c0010d91000e001802510721a62012c003008a00ac032801500060114032802b031a114404c8025052a01643fa402588a2026414a87f506760bb449c806305ba150c39282d1004a01c4137842d0632223417e88ad080e15641ac803e8133028c392407185a20fd4012c2d1077e0092032c02b015602640c68271093202b41c8829510860c6416981b300e21cdc00c80c100c902b60d9873e813302ac015803105ba02640c6849901c606cc05681b30fa502b63d681ab0f1902ae0c685630e4901a6000881480570004015883908821824386402b90721c72012c8b50049005614b821b0086018c169802b108601a406b80150ad9028e22080a2808b000c41c84510e4e0bcc0198001102a0bac14a828108760f2c0be85a10089027e00080b70ea9019649d849f01e1000e00186c2801f016405540038e2a003c0014055885a0152007c18d03f2202a001c0b50e2a114405f8003001e))) (q (ReplayFast.packedGroup 4 0x165400b401d8932002a00cc0950001005e00c80c10a4e142404b807f030207f400e80ea800f001c010803300460a9c00b402380420e7c0194021802a1c941668244803f003c08d8004803b0404000401b861601d200bc2ad0065000600087f2802b000440c40138002205a008c0010e3d003e00087ca801b0004365400b80022012004c0010f0d001e000881a800b00043d540038eb2000600180050606000c00b86df0002001c002800b00121c140738003004600143b7804f0025002600080090fc9002e008800180060014181817b001a10b42c9800100de0bcc019871b079a00540c640098012002c382400d8006001c006800f0e0a008c00287e50982004e3cb80130319003e00687050082000a006c0070016000c0028303027201bc1798033001a11040bd89610b2621d41e6800f002b09344a684b7033608d426f400f822e080c0df860702ae1812006c003000a0c0c045400b800a085c006400980060c0c00240078012001400183030df500163f480050006001c0eb818d00361b84005800f004600d41c8873701c2005200dc18d0006000400f801b0046025400e401b8036007e000818d000e000c39280230eca00d400f804f08ae1ea200fc4571025007622b87828037000c01589650dd5005622b8756801f1b8404a87308017) (q (ReplayFast.packedGroup 2 0x54005800d0bee0a2c02589390fea0fe419d81988007000c2228011002a0014009801788aa0002002c4450009001e21f8308800b0044002801503f20002002c0190012005c00f800708da0012003c007030a0b9400d40178002003c01a8019003a002400383ed030a096c17280f7063e0034018807309fa) (ReplayFast.packedGroup 1 0x445002a00444508001002e000409380028003001c00081cd03f20b640098005001d000e2228002800b000c0088009013a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14299 : (runProg 6 (evenMask 217) (s14299,get4 s14299 0) p14299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h38 h47 h52 h72 h82 h85 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u18 Z1096 18) 21) 22)
  have u30 := (R u22 (R u21 (R u18 Z1100 18) 21) 22)
  have u6 := (R u22 (R u21 (R u18 Z1101 18) 21) 22)
  have u54 := (R u22 (R u21 (R u18 Z1102 18) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s14299 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7736 u47 47) u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1495 u85 85),(R Z2801 u86 86),Z5025⟩,⟨(R u1 Z411 1),Z1812,(R u57 (R u27 Z3015 27) 57),Z6580⟩,⟨Z705,Z2058,Z3386,(R (R Z6972 u6 6) u24 24)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z2374,Z3787,(R (R Z7260 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z7840 u54 54),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u27 Z1570 27),Z2852,(R (R Z6059 u6 6) u30 30)⟩,⟨Z504,(R u116 (R u108 Z1858 108) 116),Z3158,Z6742⟩,⟨(R Z747 u47 47),Z2137,Z3470,(R (R (R Z7022 u6 6) u47 47) u111 111)⟩,⟨(R (R Z1250 u72 72) u86 86),(R u128 (R u108 Z2480 108) 128),Z3860,Z7353⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1631 u24 24) u64 64),(R u116 Z2898 116),Z6170⟩,⟨Z576,(R u101 Z1901 101),(R (R Z3234 u47 47) u64 64),(R (R (R Z6834 u30 30) u47 47) u111 111)⟩,⟨Z793,(R u108 Z2251 108),Z3635,Z7080⟩,⟨(R u27 Z1363 27),(R Z2592 u82 82),(R (R Z3996 u8 8) u72 72),Z7447⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z1698 65) 101),(R u57 Z2947 57),(R (R Z6450 u24 24) u30 30)⟩,⟨(R Z642 u5 5),(R u37 Z1970 37),(R u128 (R Z3315 u124 124) 128),(R (R Z6898 u6 6) u54 54)⟩,⟨(R u27 Z945 27),(R Z2299 u47 47),Z3716,(R (R Z7165 u47 47) u111 111)⟩,⟨(R u91 Z1392 91),(R (R u116 Z2695 116) u124 124),Z4140,(R (R (R Z7655 u24 24) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7756 u54 54),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1532,(R Z2805 u86 86),(R Z5954 u6 6)⟩,⟨(R u65 Z443 65),Z1817,(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z6620 u54 54)⟩,⟨Z712,(R Z2062 u72 72),Z3413,(R (R Z6980 u6 6) u24 24)⟩,⟨Z1168,Z2379,Z3823,(R (R Z7278 u47 47) u111 111)⟩⟩,⟨⟨(R u65 Z66 65),(R u91 Z1585 91),Z2856,(R (R (R Z6082 u6 6) u47 47) u111 111)⟩,⟨Z510,(R u116 (R u108 Z1864 108) 116),(R u128 Z3186 128),(R Z6761 u54 54)⟩,⟨Z755,(R u108 Z2154 108),Z3524,(R (R Z7034 u6 6) u54 54)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u121 Z2519 121),Z3866,(R Z7367 u54 54)⟩⟩,⟨⟨Z139,(R u128 Z1641 128),(R u116 Z2904 116),(R (R Z6214 u47 47) u111 111)⟩,⟨(R u108 Z598 108),(R u101 Z1933 101),(R Z3263 u111 111),(R (R Z6851 u47 47) u111 111)⟩,⟨Z806,(R u108 Z2262 108),Z3642,(R Z7118 u30 30)⟩,⟨(R u27 Z1377 27),(R u116 Z2623 116),(R (R Z4012 u8 8) u72 72),(R (R Z7456 u47 47) u111 111)⟩⟩,⟨⟨(R Z295 u72 72),(R Z1734 u38 38),(R u57 Z2951 57),(R (R (R Z6475 u24 24) u47 47) u111 111)⟩,⟨Z666,(R u101 Z1988 101),Z3321,(R (R (R Z6912 u6 6) u47 47) u111 111)⟩,⟨(R u91 Z977 91),(R u101 Z2320 101),Z3722,(R (R Z7197 u47 47) u111 111)⟩,⟨(R u27 Z1399 27),Z2700,Z4448,(R (R (R (R Z7679 u24 24) u47 47) u54 54) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7782 u47 47) u111 111),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1545,Z2811,Z5966⟩,⟨Z463,Z1825,(R u57 Z3112 57),(R (R Z6684 u47 47) u111 111)⟩,⟨Z717,(R u57 Z2080 57),Z3434,(R (R (R (R Z6987 u6 6) u30 30) u47 47) u111 111)⟩,⟨Z1184,Z2450,Z3835,(R Z7290 u54 54)⟩⟩,⟨⟨(R u1 Z89 1),(R u91 Z1592 91),(R u116 Z2886 116),(R (R Z6091 u6 6) u54 54)⟩,⟨(R u91 Z544 91),(R u101 Z1890 101),(R u128 Z3195 128),(R Z6776 u54 54)⟩,⟨(R Z772 u111 111),(R u108 Z2158 108),Z3578,(R Z7050 u54 54)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u18 Z2561 18),Z3880,(R (R Z7423 u24 24) u30 30)⟩⟩,⟨⟨(R Z164 u8 8),Z1649,(R u121 Z2930 121),Z6227⟩,⟨(R u108 Z606 108),(R u101 Z1937 101),(R u128 Z3298 128),Z6872⟩,⟨(R Z828 u72 72),(R (R u108 Z2272 108) u124 124),Z3661,(R (R Z7132 u47 47) u111 111)⟩,⟨(R u91 Z1381 91),(R u116 Z2676 116),(R (R Z4024 u8 8) u72 72),Z7477⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z1760,(R u121 Z2977 121),(R (R (R Z6514 u30 30) u47 47) u111 111)⟩,⟨Z672,(R Z2009 u111 111),Z3341,(R (R Z6934 u6 6) u24 24)⟩,⟨(R u18 Z1003 18),Z2332,Z3743,(R (R Z7235 u24 24) u54 54)⟩,⟨(R u27 Z1403 27),(R u37 (R u21 Z2720 21) 37),(R Z4724 u124 124),(R (R (R Z7700 u30 30) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7809 u47 47) u54 54) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z1554 27),Z2824,(R (R Z6010 u47 47) u111 111)⟩,⟨Z492,Z1848,(R u121 Z3136 121),(R (R (R Z6726 u6 6) u47 47) u111 111)⟩,⟨Z724,Z2117,Z3446,(R Z6999 u6 6)⟩,⟨Z1199,(R u128 (R u108 Z2473 108) 128),Z3848,(R (R Z7340 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z115 65),Z1606,(R u128 (R u116 Z2890 116) 128),(R Z6126 u30 30)⟩,⟨(R u91 Z557 91),(R u101 Z1895 101),(R u128 Z3200 128),(R (R Z6788 u47 47) u111 111)⟩,⟨Z777,(R (R Z2193 u44 44) u47 47),Z3619,Z7072⟩,⟨(R Z1355 u82 82),(R u116 Z2578 116),(R (R Z3980 u8 8) u72 72),(R Z7438 u30 30)⟩⟩,⟨⟨(R Z190 u72 72),Z1653,(R u121 Z2937 121),Z6318⟩,⟨Z612,(R u101 Z1941 101),(R u128 Z3306 128),(R Z6884 u6 6)⟩,⟨(R u22 (R u18 Z896 18) 22),Z2276,Z3690,(R (R Z7147 u47 47) u111 111)⟩,⟨(R u91 Z1385 91),(R u116 Z2686 116),(R (R (R Z4040 u8 8) u72 72) u124 124),(R (R (R (R Z7638 u24 24) u30 30) u47 47) u111 111)⟩⟩,⟨⟨(R Z348 u72 72),Z1765,(R u121 Z2982 121),Z6536⟩,⟨Z699,(R (R Z2033 u8 8) u38 38),Z3359,(R Z6940 u6 6)⟩,⟨(R u116 Z1033 116),(R Z2351 u38 38),Z3756,Z7251⟩,⟨(R u91 Z1423 91),(R u101 Z2740 101),(R (R Z4884 u8 8) u72 72),(R Z7721 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z7738 u54 54),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1496,(R Z2802 u86 86),Z5028⟩,⟨(R u1 Z415 1),Z1813,(R u121 (R u91 Z3038 91) 121),(R (R Z6582 u47 47) u111 111)⟩,⟨Z706,(R Z2059 u72 72),Z3390,(R (R Z6976 u6 6) u24 24)⟩,⟨Z1148,Z2376,Z3789,(R Z7262 u54 54)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7846 u47 47) u54 54) u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1571 27),Z2853,(R Z6070 u6 6)⟩,⟨Z506,(R u108 Z1859 108),(R (R (R Z3180 u30 30) u54 54) u64 64),(R Z6745 u54 54)⟩,⟨Z751,(R Z2140 u44 44),Z3475,(R (R Z7024 u6 6) u54 54)⟩,⟨(R (R Z1251 u72 72) u86 86),(R u57 Z2490 57),Z3861,Z7356⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1632 u24 24) u30 30) u64 64),(R u128 Z2900 128),(R Z6190 u30 30)⟩,⟨Z579,(R u101 Z1902 101),(R (R Z3236 u47 47) u64 64),(R (R Z6843 u47 47) u111 111)⟩,⟨Z796,(R u108 Z2253 108),Z3637,(R (R (R Z7113 u24 24) u47 47) u111 111)⟩,⟨(R u27 Z1369 27),Z2594,(R (R Z4000 u8 8) u72 72),(R (R Z7448 u47 47) u111 111)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z1703 65) 101),(R u57 Z2948 57),(R (R Z6452 u24 24) u30 30)⟩,⟨Z645,(R u37 Z1971 37),(R u128 (R Z3316 u124 124) 128),(R Z6902 u6 6)⟩,⟨(R u27 Z954 27),(R u101 Z2307 101),Z3718,Z7178⟩,⟨(R u91 Z1393 91),(R u116 Z2696 116),Z4156,(R (R Z7657 u24 24) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z7760 u47 47) u54 54) u111 111),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1536,Z2806,(R Z5956 u6 6)⟩,⟨Z455,Z1818,(R (R Z3076 u44 44) u52 52),(R (R Z6654 u47 47) u111 111)⟩,⟨Z714,(R Z2063 u72 72),Z3417,(R (R Z6982 u6 6) u30 30)⟩,⟨Z1180,Z2380,Z3828,(R Z7280 u54 54)⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z1586 91),Z2857,(R (R (R Z6083 u6 6) u47 47) u111 111)⟩,⟨(R u27 Z518 27),(R u37 Z1879 37),(R u128 Z3187 128),Z6762⟩,⟨Z758,(R u108 Z2155 108),Z3564,Z7043⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u121 Z2529 121),Z3868,(R (R Z7372 u47 47) u111 111)⟩⟩,⟨⟨Z161,Z1646,(R u57 Z2917 57),(R Z6222 u54 54)⟩,⟨(R u108 Z600 108),(R u101 Z1934 101),(R u128 Z3292 128),(R (R Z6858 u47 47) u111 111)⟩,⟨(R Z824 u72 72),(R u108 Z2264 108),Z3644,(R Z7122 u30 30)⟩,⟨(R u91 Z1378 91),(R u116 Z2626 116),(R (R Z4016 u8 8) u72 72),(R (R Z7463 u47 47) u111 111)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z1735 u38 38),(R u57 Z2952 57),(R (R Z6482 u24 24) u54 54)⟩,⟨Z669,(R u101 Z1996 101),Z3326,(R (R Z6914 u6 6) u54 54)⟩,⟨(R u91 Z980 91),(R u101 Z2322 101),Z3724,(R Z7199 u54 54)⟩,⟨(R u27 Z1400 27),(R u37 Z2714 37),Z4508,(R (R (R Z7680 u24 24) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7784 u54 54),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1547 u86 86),Z2813,(R Z5986 u30 30)⟩,⟨Z475,Z1831,(R u57 Z3118 57),(R (R Z6719 u6 6) u24 24)⟩,⟨Z720,(R u121 Z2093 121),Z3439,(R (R (R Z6989 u6 6) u30 30) u54 54)⟩,⟨Z1193,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3837,Z7297⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1596 91),(R u128 Z2887 128),Z6102⟩,⟨(R u91 Z548 91),(R u101 Z1891 101),(R u128 Z3197 128),(R Z6782 u30 30)⟩,⟨(R Z773 u111 111),Z2161,Z3579,(R Z7057 u30 30)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u116 Z2568 116),Z3881,(R (R (R Z7429 u24 24) u47 47) u111 111)⟩⟩,⟨⟨Z165,(R u128 Z1650 128),(R u121 Z2931 121),(R (R Z6274 u47 47) u111 111)⟩,⟨(R u108 Z609 108),(R u101 Z1938 101),(R u128 Z3299 128),(R (R (R Z6875 u47 47) u54 54) u111 111)⟩,⟨(R Z829 u72 72),(R (R u108 Z2273 108) u124 124),Z3663,(R Z7134 u54 54)⟩,⟨(R u91 Z1382 91),(R u116 Z2677 116),(R (R Z4028 u8 8) u72 72),(R (R (R Z7480 u47 47) u54 54) u111 111)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z1761,(R u121 Z2978 121),(R (R (R Z6516 u30 30) u47 47) u111 111)⟩,⟨Z675,Z2011,Z3351,(R (R Z6935 u6 6) u30 30)⟩,⟨(R (R Z1014 u24 24) u52 52),Z2341,Z3745,(R Z7242 u30 30)⟩,⟨(R u27 Z1404 27),(R u101 Z2729 101),(R (R Z4828 u8 8) u72 72),(R (R (R Z7707 u30 30) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z7810 u47 47) u111 111),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u27 Z1559 27),Z2841,(R Z6042 u6 6)⟩,⟨Z497,(R u116 (R u108 Z1852 108) 116),(R u121 Z3138 121),(R (R Z6728 u6 6) u54 54)⟩,⟨Z726,Z2122,Z3449,(R (R (R Z7004 u6 6) u47 47) u111 111)⟩,⟨(R Z1200 u85 85),(R u108 Z2474 108),Z3854,(R Z7341 u24 24)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1628 u24 24) u30 30) u64 64),(R u116 Z2892 116),Z6146⟩,⟨Z565,(R u101 Z1896 101),Z3202,(R Z6790 u54 54)⟩,⟨Z778,(R u108 Z2198 108),Z3620,Z7076⟩,⟨Z1356,(R u116 Z2579 116),(R (R Z3982 u8 8) u72 72),(R (R (R Z7439 u30 30) u47 47) u111 111)⟩⟩,⟨⟨Z191,(R u37 (R u1 Z1666 1) 37),(R u121 Z2940 121),(R (R Z6330 u47 47) u111 111)⟩,⟨Z618,(R u37 Z1959 37),(R u128 Z3310 128),(R Z6886 u6 6)⟩,⟨(R u18 Z898 18),(R u37 Z2281 37),Z3691,(R (R Z7158 u47 47) u111 111)⟩,⟨(R u91 Z1387 91),(R u116 Z2689 116),(R (R Z4044 u8 8) u72 72),(R (R (R Z7640 u24 24) u30 30) u54 54)⟩⟩,⟨⟨(R Z349 u72 72),Z1773,(R u57 (R u27 Z3003 27) 57),Z6540⟩,⟨Z700,(R (R Z2034 u8 8) u38 38),Z3382,(R (R (R Z6941 u6 6) u47 47) u111 111)⟩,⟨(R u116 Z1034 116),(R Z2353 u38 38),Z3760,(R (R Z7252 u47 47) u111 111)⟩,⟨(R u91 Z1426 91),Z2781,(R (R Z4890 u8 8) u72 72),(R (R (R (R Z7724 u30 30) u47 47) u54 54) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z7743 u47 47) u111 111),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1529,(R Z2803 u86 86),Z5084⟩,⟨Z429,Z1814,(R u121 (R u91 Z3040 91) 121),Z6608⟩,⟨Z708,(R Z2060 u72 72),Z3403,(R (R (R (R Z6977 u6 6) u24 24) u47 47) u111 111)⟩,⟨(R u21 Z1164 21),Z2377,Z3791,Z7266⟩⟩,⟨⟨(R u65 Z63 65),(R u91 Z1580 91),Z2854,(R Z6072 u6 6)⟩,⟨Z507,(R u116 Z1860 116),(R (R Z3181 u30 30) u64 64),Z6749⟩,⟨Z752,(R u108 Z2144 108),Z3512,(R (R (R (R Z7028 u6 6) u47 47) u54 54) u111 111)⟩,⟨(R Z1252 u72 72),(R u57 Z2499 57),Z3862,(R (R Z7357 u47 47) u111 111)⟩⟩,⟨⟨(R u65 Z129 65),Z1635,(R u128 (R u116 Z2902 116) 128),Z6202⟩,⟨Z582,(R u101 Z1903 101),(R u128 Z3239 128),(R Z6845 u54 54)⟩,⟨(R Z799 u8 8),(R u108 Z2258 108),Z3639,(R (R Z7115 u24 24) u54 54)⟩,⟨(R u27 Z1371 27),Z2606,(R (R Z4004 u8 8) u72 72),(R Z7450 u54 54)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z1704 65) 101),(R u57 Z2949 57),(R Z6462 u24 24)⟩,⟨Z647,(R u37 Z1974 37),Z3317,(R (R Z6905 u6 6) u24 24)⟩,⟨(R u91 Z967 91),(R u101 Z2310 101),Z3719,(R Z7191 u30 30)⟩,⟨(R u27 Z1395 27),(R (R u116 Z2698 116) u124 124),Z4264,(R (R (R Z7673 u24 24) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7761 u47 47) u111 111),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1538,Z2807,Z5958⟩,⟨Z459,Z1819,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z6678 u47 47) u54 54) u111 111)⟩,⟨Z715,(R u57 Z2067 57),Z3420,(R (R Z6983 u6 6) u30 30)⟩,⟨Z1182,Z2381,Z3829,(R (R (R Z7284 u47 47) u54 54) u111 111)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1590 91),Z2859,(R (R (R Z6084 u6 6) u47 47) u111 111)⟩,⟨(R u27 Z522 27),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u128 Z3188 128),Z6764⟩,⟨Z761,(R u108 Z2156 108),Z3572,Z7047⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2541,Z3874,(R (R (R Z7389 u47 47) u54 54) u111 111)⟩⟩,⟨⟨(R Z162 u8 8),(R u128 Z1647 128),(R u57 Z2926 57),(R Z6224 u54 54)⟩,⟨(R u108 Z604 108),(R u101 Z1935 101),(R u128 Z3293 128),(R (R Z6869 u47 47) u111 111)⟩,⟨(R Z825 u72 72),(R u108 Z2267 108),Z3645,(R (R (R Z7123 u30 30) u47 47) u111 111)⟩,⟨(R u91 Z1379 91),(R u116 Z2630 116),(R (R Z4020 u8 8) u72 72),(R (R Z7474 u47 47) u111 111)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z1737 u38 38),(R u57 Z2954 57),(R Z6510 u30 30)⟩,⟨Z670,(R u101 Z1997 101),Z3327,(R (R Z6920 u6 6) u24 24)⟩,⟨Z989,Z2329,Z3739,Z7200⟩,⟨(R u27 Z1401 27),(R u37 (R u21 Z2716 21) 37),(R Z4684 u124 124),(R Z7691 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z7788 u47 47) u54 54) u111 111),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1550 u86 86),Z2815,Z6000⟩,⟨Z480,(R u108 Z1846 108),(R u57 Z3124 57),(R (R Z6720 u6 6) u30 30)⟩,⟨Z722,(R u121 Z2100 121),Z3441,(R (R (R Z6996 u6 6) u47 47) u111 111)⟩,⟨(R Z1195 u85 85),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3839,(R (R Z7302 u47 47) u111 111)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1597 91),Z2888,Z6106⟩,⟨(R u91 Z550 91),(R u101 Z1892 101),(R u128 Z3198 128),Z6783⟩,⟨(R Z774 u111 111),Z2168,Z3613,(R (R Z7063 u47 47) u111 111)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u116 Z2570 116),Z3883,(R (R Z7431 u24 24) u54 54)⟩⟩,⟨⟨(R Z188 u72 72),(R u128 Z1651 128),(R u121 Z2932 121),Z6286⟩,⟨(R u108 Z610 108),(R u101 Z1939 101),(R u128 Z3300 128),(R (R Z6876 u47 47) u111 111)⟩,⟨(R (R Z878 u82 82) u85 85),(R (R u108 Z2274 108) u124 124),Z3665,(R (R Z7140 u47 47) u111 111)⟩,⟨(R u91 Z1383 91),(R u116 Z2680 116),(R (R Z4032 u8 8) u72 72),(R (R Z7481 u47 47) u111 111)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z1762,(R u121 Z2979 121),(R (R Z6522 u30 30) u54 54)⟩,⟨Z678,Z2028,Z3352,(R Z6936 u6 6)⟩,⟨(R u116 Z1022 116),Z2345,Z3746,(R (R (R Z7243 u30 30) u47 47) u111 111)⟩,⟨(R u91 Z1421 91),(R u101 Z2732 101),(R (R Z4861 u8 8) u72 72),(R (R (R Z7718 u30 30) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z7834 u47 47) u54 54) u111 111),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1560 27),Z2847,(R Z6044 u6 6)⟩,⟨Z498,(R u108 Z1853 108),(R u121 Z3144 121),Z6731⟩,⟨Z729,Z2134,Z3463,(R (R Z7006 u6 6) u54 54)⟩,⟨(R (R Z1248 u72 72) u86 86),(R u128 Z2477 128),Z3858,(R Z7343 u30 30)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1629 u30 30) u64 64),(R u128 (R u116 Z2896 116) 128),(R Z6157 u54 54)⟩,⟨Z567,(R u101 Z1898 101),Z3204,(R (R (R Z6824 u24 24) u47 47) u111 111)⟩,⟨Z784,(R u108 Z2205 108),Z3632,(R (R Z7077 u47 47) u111 111)⟩,⟨(R Z1357 u82 82),(R u116 Z2581 116),(R (R Z3984 u8 8) u72 72),(R (R Z7441 u30 30) u54 54)⟩⟩,⟨⟨(R Z192 u72 72),(R u37 (R u1 Z1672 1) 37),(R u121 Z2945 121),(R (R Z6332 u47 47) u111 111)⟩,⟨Z637,(R u37 Z1961 37),(R u128 (R Z3311 u124 124) 128),(R (R Z6889 u6 6) u24 24)⟩,⟨(R u22 (R u18 Z901 18) 22),(R u37 Z2284 37),Z3696,(R Z7160 u54 54)⟩,⟨(R u91 Z1388 91),(R u116 Z2692 116),(R (R Z4048 u8 8) u72 72),(R (R (R Z7647 u24 24) u47 47) u111 111)⟩⟩,⟨⟨(R Z350 u72 72),Z1787,(R u57 (R u27 Z3012 27) 57),(R (R Z6550 u47 47) u111 111)⟩,⟨Z702,(R (R Z2035 u8 8) u38 38),Z3384,(R (R Z6943 u6 6) u54 54)⟩,⟨(R u116 Z1035 116),(R Z2354 u38 38),Z3763,(R Z7254 u54 54)⟩,⟨Z1447,Z2790,(R (R Z4893 u8 8) u72 72),(R (R (R Z7725 u30 30) u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7754 u47 47) u111 111),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1530,(R Z2804 u86 86),Z5123⟩,⟨(R u65 Z437 65),Z1815,(R u121 (R u91 Z3041 91) 121),(R (R Z6610 u47 47) u111 111)⟩,⟨Z711,(R Z2061 u72 72),Z3412,(R (R (R Z6979 u6 6) u24 24) u54 54)⟩,⟨Z1167,Z2378,Z3792,(R (R Z7267 u47 47) u111 111)⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1584 91),Z2855,(R (R (R Z6081 u6 6) u47 47) u111 111)⟩,⟨Z509,(R u116 (R u108 Z1861 108) 116),(R (R (R Z3184 u30 30) u54 54) u64 64),(R (R Z6759 u47 47) u111 111)⟩,⟨Z753,(R u108 Z2145 108),Z3519,(R (R (R Z7029 u6 6) u47 47) u111 111)⟩,⟨(R (R Z1253 u72 72) u86 86),(R u121 Z2516 121),Z3864,(R Z7359 u54 54)⟩⟩,⟨⟨(R u65 Z130 65),Z1640,(R u128 (R u116 Z2903 116) 128),Z6210⟩,⟨(R Z588 u44 44),(R u101 Z1904 101),(R u128 Z3246 128),Z6846⟩,⟨(R Z801 u8 8),(R u108 Z2260 108),Z3641,(R Z7116 u24 24)⟩,⟨(R u27 Z1376 27),(R Z2616 u52 52),(R (R Z4008 u8 8) u72 72),Z7451⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z1712,(R u57 Z2950 57),(R (R (R Z6474 u24 24) u47 47) u111 111)⟩,⟨Z665,(R u101 Z1987 101),Z3319,(R (R Z6906 u6 6) u30 30)⟩,⟨(R u91 Z971 91),(R u101 Z2311 101),Z3721,Z7192⟩,⟨(R u27 Z1398 27),(R (R u116 Z2699 116) u124 124),Z4292,(R (R Z7675 u24 24) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7771 u47 47) u111 111),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1539,Z2810,Z5962⟩,⟨Z462,Z1822,(R u57 Z3106 57),(R (R Z6682 u47 47) u111 111)⟩,⟨Z716,(R u57 Z2076 57),Z3432,(R (R Z6986 u6 6) u30 30)⟩,⟨Z1183,Z2435,Z3830,(R (R Z7285 u47 47) u111 111)⟩⟩,⟨⟨Z88,(R u91 Z1591 91),(R (R (R (R Z2881 u24 24) u52 52) u54 54) u64 64),(R (R Z6089 u6 6) u54 54)⟩,⟨(R u27 Z531 27),(R u101 Z1889 101),Z3192,(R (R Z6774 u47 47) u111 111)⟩,⟨Z764,(R u108 Z2157 108),Z3575,(R (R Z7048 u47 47) u111 111)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u18 Z2551 18),Z3875,(R (R Z7390 u47 47) u111 111)⟩⟩,⟨⟨(R Z163 u8 8),(R u128 Z1648 128),(R u57 Z2929 57),Z6225⟩,⟨Z605,(R u101 Z1936 101),(R u128 Z3294 128),(R Z6871 u54 54)⟩,⟨(R Z827 u72 72),(R (R u108 Z2270 108) u124 124),Z3651,(R (R Z7125 u30 30) u54 54)⟩,⟨(R u91 Z1380 91),Z2646,(R (R Z4022 u8 8) u72 72),(R Z7476 u54 54)⟩⟩,⟨⟨Z300,Z1759,Z2972,(R Z6512 u30 30)⟩,⟨Z671,(R u101 Z2000 101),Z3339,(R (R Z6921 u6 6) u30 30)⟩,⟨(R u18 Z992 18),Z2330,Z3742,(R (R (R Z7233 u24 24) u47 47) u111 111)⟩,⟨(R u27 Z1402 27),(R u37 (R u21 Z2719 21) 37),Z4688,(R (R (R Z7692 u30 30) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7803 u47 47) u111 111),Z35,Z35⟩,(R Z1551 u86 86),Z2819,Z6006⟩,⟨Z481,(R u116 Z1847 116),(R u121 Z3132 121),(R Z6721 u6 6)⟩,⟨Z723,Z2112,Z3443,(R (R Z6998 u6 6) u54 54)⟩,⟨(R Z1196 u85 85),(R u108 Z2472 108),Z3840,(R (R (R Z7338 u24 24) u47 47) u111 111)⟩⟩,⟨⟨(R u1 Z101 1),(R u91 Z1598 91),Z2889,Z6112⟩,⟨(R u91 Z555 91),(R u101 Z1894 101),(R u128 Z3199 128),Z6787⟩,⟨(R Z776 u111 111),Z2170,Z3616,(R Z7065 u54 54)⟩,⟨(R Z1330 u30 30),Z2573,(R (R Z3976 u8 8) u72 72),(R Z7434 u30 30)⟩⟩,⟨⟨(R Z189 u72 72),(R u128 Z1652 128),(R u121 Z2933 121),Z6312⟩,⟨(R u108 Z611 108),(R u101 Z1940 101),(R u128 Z3305 128),(R Z6881 u54 54)⟩,⟨(R u22 (R u18 Z894 18) 22),(R (R u108 Z2275 108) u124 124),Z3689,(R Z7142 u54 54)⟩,⟨(R u91 Z1384 91),(R u116 Z2683 116),(R (R Z4036 u8 8) u72 72),(R Z7486 u54 54)⟩⟩,⟨⟨(R Z347 u72 72),Z1763,(R u121 Z2981 121),(R (R Z6524 u30 30) u54 54)⟩,⟨Z684,(R Z2032 u38 38),Z3353,(R Z6937 u6 6)⟩,⟨(R u116 Z1025 116),(R Z2350 u38 38),Z3749,(R (R Z7245 u30 30) u54 54)⟩,⟨(R u91 Z1422 91),(R u101 Z2734 101),(R (R Z4876 u8 8) u72 72),(R (R Z7720 u30 30) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7835 u47 47) u111 111),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1566 27),Z2850,(R (R Z6057 u6 6) u30 30)⟩,⟨Z501,(R u116 Z1854 116),(R u121 Z3149 121),Z6732⟩,⟨Z732,Z2135,Z3469,(R (R (R Z7011 u6 6) u47 47) u111 111)⟩,⟨(R Z1249 u86 86),(R u128 (R u108 Z2478 108) 128),Z3859,(R Z7347 u30 30)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1630 u24 24) u30 30) u64 64),(R u116 Z2897 116),Z6162⟩,⟨Z570,(R u101 Z1899 101),(R Z3233 u64 64),(R (R Z6826 u24 24) u54 54)⟩,⟨Z787,(R Z2222 u111 111),Z3633,(R Z7079 u54 54)⟩,⟨(R Z1358 u82 82),Z2584,(R (R Z3988 u8 8) u72 72),(R Z7442 u30 30)⟩⟩,⟨⟨(R Z193 u72 72),(R u101 (R u65 Z1692 65) 101),Z2946,Z6344⟩,⟨(R Z640 u5 5),(R u37 Z1962 37),(R u128 (R Z3312 u124 124) 128),(R (R (R Z6896 u6 6) u47 47) u111 111)⟩,⟨(R u27 Z941 27),(R u37 Z2285 37),Z3708,(R (R (R Z7164 u47 47) u54 54) u111 111)⟩,⟨(R u91 Z1389 91),(R (R u116 Z2694 116) u124 124),Z4052,(R (R Z7649 u24 24) u54 54)⟩⟩,⟨⟨Z406,Z1788,(R u57 (R u27 Z3014 27) 57),(R (R Z6552 u47 47) u111 111)⟩,⟨Z703,(R (R Z2037 u8 8) u38 38),Z3385,(R Z6944 u6 6)⟩,⟨(R Z1036 u82 82),Z2367,Z3784,Z7255⟩,⟨Z1476,Z2800,Z5024,(R (R Z7730 u30 30) u54 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14299 ok14299)
