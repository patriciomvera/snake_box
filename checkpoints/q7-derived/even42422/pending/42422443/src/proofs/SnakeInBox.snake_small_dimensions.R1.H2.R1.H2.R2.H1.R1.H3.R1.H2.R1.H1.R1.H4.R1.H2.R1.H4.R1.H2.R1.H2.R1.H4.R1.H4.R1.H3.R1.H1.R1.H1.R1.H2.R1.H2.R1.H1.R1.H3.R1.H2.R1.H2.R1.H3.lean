import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s18964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783709907710230552) (lf 57349) (lf 57349)) (node (lf 106114751783057) (lf 13289021510) (lf 106114751783057) (lf 106114751783057)) (lf 1859683) (lf 3391803)) (node (node (lf 918828891648401546) (lf 1116976278525575192) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9150449853405299277976) (lf 129752707989612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 13429788193594314358828) (lf 3219847)) (node (node (lf 122606218076311) (lf 9371810775139363586092) (lf 122606218076311) (lf 122606218076311)) (node (lf 98531217785703672605851654) (lf 107762475499588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712114405) (lf 107213927350316)) (node (node (lf 101716705222821) (lf 123152819290184) (lf 101716705222821) (lf 101716705222821)) (node (lf 16443416773) (lf 130856782774366) (lf 16443416773) (lf 16443416773)) (lf 70927023808577) (lf 117660831105096))) (node (node (node (lf 1597603) (lf 94567664582700) (lf 1597603) (lf 1597603)) (node (lf 1387139475112869924) (lf 9396355080) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 130307497681061) (lf 3260747)) (node (node (lf 9731956877) (lf 864777994706092062) (lf 9731956877) (lf 9731956877)) (node (lf 139100905971885) (lf 1147008) (lf 139100905971885) (lf 139100905971885)) (lf 69826438291503) (lf 864774700667502616)) (node (node (lf 6510092319) (lf 7822284274044454305838) (lf 6510092319) (lf 6510092319)) (node (lf 1925327) (lf 891809493175287856) (lf 1925327) (lf 1925327)) (lf 2023639) (lf 107214061568046)) (node (node (lf 103915728511117) (lf 1144037459111051360) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101255833) (lf 8781713136357328388164) (lf 15101255833) (lf 15101255833)) (lf 3416479) (lf 1117009268907638868))) (node (node (node (lf 1006706695) (lf 1135030261064368224) (lf 1006706695) (lf 1006706695)) (node (lf 1515687) (lf 10335879176) (lf 1515687) (lf 1515687)) (lf 16040911015) (lf 3342687)) (node (node (lf 7822230218758660702340) (lf 7822284270745919422504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819325103) (lf 1062958373106712646) (lf 12819325103) (lf 12819325103)) (lf 70926084186161) (lf 107212987826206)) (node (node (lf 99517413531813) (lf 1116991671688364084) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302181903) (lf 1540250) (lf 5302181903) (lf 5302181903)) (lf 17114816731) (lf 1116999922052169780)) (node (node (lf 97318524477583) (lf 98415418540040) (lf 97318524477583) (lf 97318524477583)) (lf 16846151899) (lf 3375385) (lf 1135030260728823904))) (node (node (node (lf 9740205143286557491204) (lf 774702706307989528) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3825639449) (lf 90169886736420) (lf 3825639449) (lf 3825639449)) (lf 7449976939) (lf 3285391)) (node (node (lf 84122774184073) (lf 9298275998224501112872) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 107761669537806) (lf 581699) (lf 581699)) (lf 2056371) (lf 1116985075893731368)) (node (node (lf 11745435815) (lf 9371900858127027437632) (lf 11745435815) (lf 11745435815)) (node (lf 123159128408208) (lf 12617908272) (lf 123159128408208) (lf 123159128408208)) (lf 115457138711704186634747966) (lf 963875882702389312)) (node (node (lf 35737416622121) (lf 98416223961102) (lf 35737416622121) (lf 35737416622121)) (lf 140202833862875) (lf 3178801) (lf 1144040758518464614)))) (node (node (node (node (lf 1204357) (lf 1116976280136253464) (lf 1204357) (lf 1204357)) (node (lf 106114751733905) (lf 1466496) (lf 106114751733905) (lf 106114751733905)) (lf 15504007331) (lf 3547567)) (node (node (lf 9961593105863866925062) (lf 9372062965723380514840) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 138001394393243) (lf 103365100011556) (lf 138001394393243) (lf 138001394393243)) (lf 139104127590573) (lf 3473791)) (node (node (lf 122606218043535) (lf 8412670155297269645356) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035941177349128326) (lf 130852219682926) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980549845) (lf 1135014320024813612)) (node (node (lf 12416524453) (lf 125351842578504) (lf 12416524453) (lf 12416524453)) (node (lf 1761367) (lf 15972958318) (lf 1761367) (lf 1761367)) (lf 70926889590897) (lf 9329049672))) (node (node (node (lf 4630814725) (lf 864786795630952494) (lf 4630814725) (lf 4630814725)) (node (lf 103916265447573) (lf 999876092217769992) (lf 103916265447573) (lf 103916265447573)) (lf 16443547813) (lf 3490133)) (node (node (lf 11879456909) (lf 86868935376926) (lf 11879456909) (lf 11879456909)) (node (lf 1135011022429913260) (lf 1062946278478807088) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 140203773485287) (lf 107212585173016)) (node (node (lf 6510092313) (lf 1008901980485648430) (lf 6510092313) (lf 6510092313)) (node (lf 1925339) (lf 999906879348654148) (lf 1925339) (lf 1925339)) (lf 1693419988264583224) (lf 1135014320159031342)) (node (node (lf 130304812884133) (lf 1117018059967430756) (lf 130304812884133) (lf 130304812884133)) (node (lf 16711852185) (lf 1062971566440939614) (lf 16711852185) (lf 16711852185)) (lf 3547567) (lf 1144030866671910996))) (node (node (node (lf 10134560903) (lf 139647641436272) (lf 10134560903) (lf 10134560903)) (node (lf 1466535) (lf 12617580552) (lf 1466535) (lf 1466535)) (lf 9076870067985174806694) (lf 3457381)) (node (node (lf 5838675991) (lf 9298023796645367906344) (lf 5838675991) (lf 5838675991)) (node (lf 17114325167) (lf 1071978766501003358) (lf 17114325167) (lf 17114325167)) (lf 958547) (lf 878296496611885096)) (node (node (lf 125905692565637) (lf 9150449853951027707962) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695943) (lf 15838953580) (lf 1695943) (lf 1695943)) (lf 9372081034554964132026) (lf 1144021519816441908)) (node (node (lf 131403519221903) (lf 98417297686564) (lf 131403519221903) (lf 131403519221903)) (lf 1126021967331868826) (lf 3277089) (lf 1144037463741677664))) (node (node (node (lf 92919001391241) (lf 9150368770466037219352) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541145) (lf 107762072780868) (lf 3825541145) (lf 3825541145)) (lf 15906726115) (lf 3441009)) (node (node (lf 12416393365) (lf 783720897994670124) (lf 12416393365) (lf 12416393365)) (node (lf 1859779) (lf 130851414065166) (lf 1859779) (lf 1859779)) (lf 9224480056518695862450) (lf 1144006673658003496)) (node (node (lf 11745419399) (lf 9298167925027583557696) (lf 11745419399) (lf 11745419399)) (node (lf 15034056848) (lf 11812208688) (lf 15034056848) (lf 15034056848)) (lf 140203773386943) (lf 1026926277485690944)) (node (node (lf 62125695672361) (lf 98415821193230) (lf 62125695672361) (lf 62125695672361)) (lf 140202699612319) (lf 3326257) (lf 138547794247792)))) (node (node (node (node (lf 1204359) (lf 86871082860574) (lf 1204359) (lf 1204359)) (node (lf 864788446778294416) (lf 130854501638254) (lf 864788446778294416) (lf 864788446778294416)) (lf 13134604257418382426180) (lf 3293509)) (node (node (lf 96217938927759) (lf 756691606333358110) (lf 96217938927759) (lf 96217938927759)) (node (lf 106115557187765) (lf 1071946880663797796) (lf 106115557187765) (lf 106115557187765)) (lf 1067481769849749676) (lf 13087408200)) (node (node (lf 999903581552459926) (lf 9371972904725949218860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12175328519692063621130) (lf 90169886638116) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16443416757) (lf 878307492130979886)) (node (node (lf 12416524425) (lf 138546787516488) (lf 12416524425) (lf 12416524425)) (node (lf 14967038163) (lf 8781713125362212110384) (lf 14967038163) (lf 14967038163)) (lf 70926889525313) (lf 138551552344136))) (node (node (node (lf 13221568645) (lf 1116998270368809024) (lf 13221568645) (lf 13221568645)) (node (lf 134702859460757) (lf 84672328564744) (lf 134702859460757) (lf 134702859460757)) (lf 9003074083391570215076) (lf 3178845)) (node (node (lf 10403094675) (lf 6420241649148895789096) (lf 10403094675) (lf 10403094675)) (node (lf 4228341807) (lf 129754989690988) (lf 4228341807) (lf 4228341807)) (lf 1144045712696983758) (lf 1135014318682636312)) (node (node (lf 1351717) (lf 1116988373153153070) (lf 1351717) (lf 1351717)) (node (lf 1679557) (lf 1071965572898340934) (lf 1679557) (lf 1679557)) (lf 2056315) (lf 107214463893556)) (node (node (lf 1062946280693858444) (lf 9372081032898448162936) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1117015867253227672) (lf 3227913) (lf 1135024763170685014))) (node (node (node (lf 11208351879) (lf 7084261376612771282968) (lf 11208351879) (lf 11208351879)) (node (lf 2023615) (lf 130851011411976) (lf 2023615) (lf 2023615)) (lf 16711983273) (lf 3457383)) (node (node (lf 10268893319) (lf 1144006672785145896) (lf 10268893319) (lf 10268893319)) (node (lf 106115691421873) (lf 130851279994990) (lf 106115691421873) (lf 106115691421873)) (lf 2007267) (lf 878307491728326696)) (node (node (lf 8412526037914533249156) (lf 1026926274868215872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972615) (lf 1062957274534608964) (lf 14966972615) (lf 14966972615)) (lf 139104664527037) (lf 1116994971498381370)) (node (node (lf 1071961176731410598) (lf 107764153155652) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 794709) (lf 3408169) (lf 1117018065000661092))) (node (node (node (lf 756688309946753158) (lf 864774698855563288) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12416622761) (lf 130851816964206) (lf 12416622761) (lf 12416622761)) (lf 1941613) (lf 3375481)) (node (node (lf 981871590588432522) (lf 9150395803058917769260) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940559313576148996) (lf 8781442890692871716878) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121131093) (lf 878300894926897196)) (node (node (lf 26940786647049) (lf 9371972915721065496640) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 1540224) (lf 14698602707) (lf 14698602707)) (lf 1148553160883421374) (lf 105562445316160)) (node (node (lf 11216124826914795126824) (lf 122057804382302) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 9371954918371161129118) (lf 3506485) (lf 1135043454868357240)))) (node (node (node (node (lf 1335435) (lf 1134999474738790440) (lf 1335435) (lf 1335435)) (node (lf 1532083) (lf 1071964475467087940) (lf 1532083) (lf 1532083)) (lf 13134604257418382180388) (lf 3227975)) (node (node (lf 7600842271574581174410) (lf 9371720695450234617886) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 139100906021037) (lf 13288702022) (lf 139100906021037) (lf 139100906021037)) (lf 69826572574823) (lf 9664815216)) (node (node (lf 253977) (lf 9372062976718496792620) (lf 253977) (lf 253977)) (node (lf 1925325) (lf 14899380318) (lf 1925325) (lf 1925325)) (lf 974935) (lf 1035923581135798318)) (node (node (lf 164933992316973) (lf 1144052852273938504) (lf 164933992316973) (lf 164933992316973)) (node (lf 14430036119) (lf 1071965575582695494) (lf 14430036119) (lf 14430036119)) (lf 70926620958785) (lf 1008922877850550356))) (node (node (node (lf 11074183301) (lf 9664593992) (lf 11074183301) (lf 11074183301)) (node (lf 516135) (lf 882786899952435208) (lf 516135) (lf 516135)) (lf 13208400242012120989734) (lf 3211615)) (node (node (lf 99516071190661) (lf 9297933724652820332584) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953575611) (lf 1062957273595084868) (lf 12953575611) (lf 12953575611)) (lf 1144045712428351662) (lf 864777999202385950)) (node (node (lf 55528894341157) (lf 864790092018352180) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931085) (lf 1071986463619268716) (lf 13758931085) (lf 13758931085)) (lf 16980599019) (lf 1026927929504596020)) (node (node (lf 26941189316623) (lf 12013600776) (lf 26941189316623) (lf 26941189316623)) (lf 1794139) (lf 3244303) (lf 1026943873429831776))) (node (node (node (lf 7305658333200028598407) (lf 6641602569237720039448) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361316282518) (lf 8781541966586139164680) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 136354878750888) (lf 3195245)) (node (node (lf 7895918115861830975622) (lf 9371954888128416448552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115624304816) (lf 90169483231246) (lf 106115624304816) (lf 106115624304816)) (lf 2023651) (lf 1008913530189774888)) (node (node (lf 3154452519) (lf 1135012667535720512) (lf 3154452519) (lf 3154452519)) (node (lf 14966972559) (lf 8191246171619522560036) (lf 14966972559) (lf 14966972559)) (lf 139105000063164) (lf 105562444988480)) (node (node (lf 1450033) (lf 130853897338990) (lf 1450033) (lf 1450033)) (lf 69825364418591) (lf 3359023) (lf 126453166243942))) (node (node (node (lf 1171595) (lf 1143997876692123672) (lf 1171595) (lf 1171595)) (node (lf 16711688377) (lf 12617728140) (lf 16711688377) (lf 16711688377)) (lf 68727060930605) (lf 3473785)) (node (node (lf 1302559) (lf 864785691287486508) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 1062927585975828494) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7852564565) (lf 954870334929666092)) (node (node (lf 10920724719606218145800) (lf 9298276011418640646208) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7852433477) (lf 13154385988) (lf 7852433477) (lf 7852433477)) (lf 70927023841377) (lf 1135012668542779456)) (node (node (lf 97318524526761) (lf 1112496871106445348) (lf 97318524526761) (lf 97318524526761)) (lf 794719) (lf 3473719) (lf 1144052853146370172))))) (node (node (node (node (node (lf 286727) (lf 810731505474502680) (lf 286727) (lf 286727)) (node (lf 106114751766697) (lf 14899634270) (lf 106114751766697) (lf 106114751766697)) (lf 6913040483) (lf 3440955)) (node (node (lf 918828891447050372) (lf 1134990677303492632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 172627486793778) (lf 130852219617390) (lf 172627486793778) (lf 172627486793778)) (lf 139104127639781) (lf 3416479)) (node (node (lf 105014032031887) (lf 1008900880974020652) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217821735768159698950) (lf 108861987127366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712114389) (lf 1116987274916986924)) (node (node (lf 97318121808009) (lf 1117015860944044104) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295802005) (lf 14899216478) (lf 14295802005) (lf 14295802005)) (lf 70927023743073) (lf 123151745351691))) (node (node (node (lf 7158066364012550996100) (lf 1116987275252531244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716797751741530148) (lf 792710509358350344) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 16443613413) (lf 3293515)) (node (node (lf 9731956873) (lf 8265006123018195828766) (lf 9731956873) (lf 9731956873)) (node (lf 864795044787683500) (lf 882802293383659568) (lf 864795044787683500) (lf 864795044787683500)) (lf 110620845065368920025317422) (lf 878307490654584856)) (node (node (lf 532505) (lf 864786793483468846) (lf 532505) (lf 532505)) (node (lf 1695883) (lf 1071953478270435376) (lf 1695883) (lf 1695883)) (lf 2039929) (lf 1116988374428614702)) (node (node (lf 130304812916909) (lf 9298276029010826690656) (lf 130304812916909) (lf 130304812916909)) (node (lf 16711868569) (lf 8707863110767084290118) (lf 16711868569) (lf 16711868569)) (lf 3449251) (lf 1135023663659057236))) (node (node (node (lf 4764803079) (lf 1144037460319125600) (lf 4764803079) (lf 4764803079)) (node (lf 1515671) (lf 103364428890120) (lf 1515671) (lf 1515671)) (lf 15503777959) (lf 3514795)) (node (node (lf 954862087049461892) (lf 8265006128515753967656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325087) (lf 1071965572361470022) (lf 12819325087) (lf 12819325087)) (lf 1657386792662171696) (lf 1116979578335592478)) (node (node (lf 125905692598437) (lf 1135006070466281524) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449862223) (lf 13154598980) (lf 7449862223) (lf 7449862223)) (lf 17114816699) (lf 1135006071473012788)) (node (node (lf 131403519221927) (lf 98415821291534) (lf 131403519221927) (lf 131403519221927)) (lf 14967070875) (lf 3473689) (lf 1135030264486920288))) (node (node (node (lf 9740205152082650513412) (lf 9371720692151699734552) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8120639541) (lf 1212556) (lf 8120639541) (lf 8120639541)) (lf 7315742819) (lf 3309935)) (node (node (lf 10268893333) (lf 9372062974519473537064) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 108861181181966) (lf 1614019) (lf 1614019)) (lf 1859795) (lf 1116999921246863400)) (node (node (lf 15503532199) (lf 963875880890449984) (lf 15503532199) (lf 15503532199)) (node (lf 13826097296) (lf 107763951239216) (lf 13826097296) (lf 13826097296)) (lf 115457138711701987074490430) (lf 963877535526600768)) (node (node (lf 62125695688745) (lf 882803942785318926) (lf 62125695688745) (lf 62125695688745)) (lf 140202833862871) (lf 3211569) (lf 1144040762276560998)))) (node (node (node (node (lf 1335429) (lf 1134990678645768216) (lf 1335429) (lf 1335429)) (node (lf 864788446912544936) (lf 882803945067020336) (lf 864788446912544936) (lf 864788446912544936)) (lf 8634112179769926238370) (lf 3178821)) (node (node (lf 9961593105864873598986) (lf 6420223629252828135454) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 855787295844221082) (lf 882795696313892900) (lf 855787295844221082) (lf 855787295844221082)) (lf 139104127393965) (lf 3211649)) (node (node (lf 122608365592719) (lf 1008900882047959084) (lf 122608365592719) (lf 122608365592719)) (node (lf 1035945575395639430) (lf 10335977600) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549813) (lf 878300895061114926)) (node (node (lf 11342749833) (lf 1144039658134208584) (lf 11342749833) (lf 11342749833)) (node (lf 12618104422856248672278) (lf 882808892869345328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889590881) (lf 13087146056))) (node (node (node (lf 9463472261) (lf 105562780532800) (lf 9463472261) (lf 9463472261)) (node (lf 134702859493557) (lf 1071933686255829000) (lf 134702859493557) (lf 134702859493557)) (lf 15369543845) (lf 3359063)) (node (node (lf 11879456905) (lf 1144001175227007006) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 1071953477733564464) (lf 1564735) (lf 1564735)) (lf 140203773485231) (lf 1116976279800709144)) (node (node (lf 1297089473536049176) (lf 1026916379263565870) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1794187) (lf 1071964473386713156) (lf 1794187) (lf 1794187)) (lf 2040053) (lf 1144009972192886830)) (node (node (lf 130303739076749) (lf 1135043453861691504) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950489) (lf 1071986462277091436) (lf 16711950489) (lf 16711950489)) (lf 3383707) (lf 117657073221718))) (node (node (node (lf 11208302727) (lf 1135043455203901560) (lf 11208302727) (lf 11208302727)) (node (lf 1466519) (lf 107761266884616) (lf 1466519) (lf 1466519)) (lf 16711999717) (lf 3539301)) (node (node (lf 5838725143) (lf 9371810772940340330536) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 122055186972766) (lf 17114325151) (lf 17114325151)) (lf 111830139851395718072385586) (lf 878297596123529256)) (node (node (lf 6641602578041397330052) (lf 1144016568389795898) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1827023) (lf 882802294323183664) (lf 1827023) (lf 1827023)) (lf 2072701) (lf 864793392365174842)) (node (node (lf 131403384938639) (lf 1466508) (lf 131403384938639) (lf 131403384938639)) (lf 6510305365) (lf 3227941) (lf 125353654616164))) (node (node (node (lf 684626317392527492) (lf 9297942723055982067736) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8120639529) (lf 108861584408646) (lf 8120639529) (lf 8120639529)) (lf 16846266603) (lf 3482023)) (node (node (lf 828746454143238280) (lf 8264925065921484406828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 9530507278) (lf 1613893) (lf 1613893)) (lf 2007157) (lf 1144021519011135528)) (node (node (lf 15503581351) (lf 9371954901322555981888) (lf 15503581351) (lf 15503581351)) (node (lf 1728595) (lf 13154877508) (lf 1728595) (lf 1728595)) (lf 1148555360443678942) (lf 1026927930309902400)) (node (node (lf 62126769446957) (lf 16577429652) (lf 62126769446957) (lf 62126769446957)) (lf 140202699579551) (lf 3375413) (lf 138551552344176)))) (node (node (node (node (lf 1335431) (lf 774711504548495400) (lf 1335431) (lf 1335431)) (node (lf 434227) (lf 135805659480174) (lf 434227) (lf 434227)) (lf 13134604257418382426148) (lf 3342661)) (node (node (lf 113810124972175) (lf 6641602572536254922782) (lf 113810124972175) (lf 113810124972175)) (node (lf 106115557187757) (lf 11812306992) (lf 106115557187757) (lf 106115557187757)) (lf 1135037413930401964) (lf 116561319952468)) (node (node (lf 999903581552459918) (lf 1116987273641852972) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1695949) (lf 11812372528) (lf 1695949) (lf 1695949)) (lf 991351) (lf 107214061240366)) (node (node (lf 6789194545579406164104) (lf 139646433361992) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430134471) (lf 891820490975920196) (lf 14430134471) (lf 14430134471)) (lf 70926889394241) (lf 139646433034251))) (node (node (node (lf 10000375941) (lf 1135012668878323776) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759972) (lf 9933225992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1892455) (lf 3195229)) (node (node (lf 14161191059) (lf 7084324435803647606824) (lf 14161191059) (lf 14161191059)) (node (lf 4228341791) (lf 130854501318766) (lf 4228341791) (lf 4228341791)) (lf 1144045712696983726) (lf 1143997877564981272)) (node (node (lf 29140078370853) (lf 1135002771931070510) (lf 29140078370853) (lf 29140078370853)) (node (lf 1941709) (lf 1062971567783116894) (lf 1941709) (lf 1941709)) (lf 8389615675) (lf 954870335466537012)) (node (node (lf 1062952877965025420) (lf 98415687041032) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 136353804877976) (lf 3326217) (lf 1135024766928781398))) (node (node (node (lf 13355835527) (lf 8264852997332330070040) (lf 13355835527) (lf 13355835527)) (node (lf 1368215) (lf 9127854088) (lf 1368215) (lf 1368215)) (lf 16644882660) (lf 3506535)) (node (node (lf 14429659287) (lf 1008898683024703528) (lf 14429659287) (lf 14429659287)) (node (lf 106115557171377) (lf 9933275150) (lf 106115557171377) (lf 106115557171377)) (lf 2007251) (lf 107213658587176)) (node (node (lf 8412526040113556504708) (lf 1035933474257174592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714439) (lf 107763145932836) (lf 16040714439) (lf 16040714439)) (lf 139105000128748) (lf 1135009370007896122)) (node (node (lf 1071953480082833550) (lf 108863664783430) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1024085) (lf 3424553) (lf 1135032463510175844))) (node (node (node (lf 756688309946753156) (lf 9150449835259330035736) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16711622837) (lf 9933258880) (lf 16711622837) (lf 16711622837)) (lf 68727060930667) (lf 3408249)) (node (node (lf 981886983952621706) (lf 9371756731943835041836) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11953940565910645915652) (lf 8781532962685419290638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8121131061) (lf 864785695783780396)) (node (node (lf 31339370061833) (lf 1116998268758130752) (lf 31339370061833) (lf 31339370061833)) (node (lf 8043744303020015894674) (lf 122058944790596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9408965512754617893054) (lf 107215269527616)) (node (node (lf 11216124835161333678124) (lf 129754385776748) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 9371950412022486253726) (lf 3522869) (lf 1135043458626453624)))) (node (node (node (node (lf 1597579) (lf 1144006673993547816) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 1071978769118249054) (lf 1466531) (lf 1466531)) (lf 15906676963) (lf 3342663)) (node (node (lf 7600842271574514024582) (lf 7084333437505344225310) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106115557138605) (lf 14899314782) (lf 106115557138605) (lf 106115557138605)) (lf 62129856897071) (lf 13087408240)) (node (node (lf 532511) (lf 9372080991117006307372) (lf 532511) (lf 532511)) (node (lf 1679499) (lf 15838904428) (lf 1679499) (lf 1679499)) (lf 2040055) (lf 1035935128356700206)) (node (node (lf 103915728511141) (lf 1008922872280514644) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798001593970114710) (lf 8191246189211708604484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926084087873) (lf 116557561593940))) (node (node (node (lf 13221666949) (lf 136349106503752) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123072213014) (lf 999880490264281096) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16040911075) (lf 3277151)) (node (node (lf 810731505810817156) (lf 9371720700947792756776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575599) (lf 1071964472849842244) (lf 12953575599) (lf 12953575599)) (lf 70926084202605) (lf 878307491057238046)) (node (node (lf 88255274378863047984037892) (lf 9150449850652492824628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906480269) (lf 129752305238124) (lf 15906480269) (lf 15906480269)) (lf 16980599003) (lf 98965375549492)) (node (node (lf 61026184060943) (lf 882803942382665736) (lf 61026184060943) (lf 61026184060943)) (lf 778331) (lf 3260687) (lf 123154631360608))) (node (node (node (lf 1122313) (lf 6862963498122637312024) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 8707863076682223829000) (lf 1515577) (lf 1515577)) (lf 16644882600) (lf 3244397)) (node (node (lf 1253401) (lf 1116985074618597416) (lf 1253401) (lf 1253401)) (node (lf 106115624272048) (lf 738668412804562958) (lf 106115624272048) (lf 106115624272048)) (lf 2023603) (lf 1026927928699289640)) (node (node (lf 6912548903) (lf 1144019866924679232) (lf 6912548903) (lf 6912548903)) (node (lf 16040714383) (lf 8707863092075386617892) (lf 16040714383) (lf 16040714383)) (lf 139104597409980) (lf 107215269199936)) (node (node (lf 26941189365801) (lf 135805659086958) (lf 26941189365801) (lf 26941189365801)) (lf 105785658228184424664186958) (lf 3408175) (lf 126456924340326))) (node (node (node (lf 1269899) (lf 1008889886931681304) (lf 1269899) (lf 1269899)) (node (lf 12416524441) (lf 107762475434052) (lf 12416524441) (lf 12416524441)) (lf 13429788193594314408036) (lf 3506553)) (node (node (lf 2080563215) (lf 864785693971841068) (lf 2080563215) (lf 2080563215)) (node (lf 8412670172895966150788) (lf 1071934785230585870) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852564533) (lf 1008900883859898412)) (node (node (lf 11342766245) (lf 9372062987713613070400) (lf 11342766245) (lf 11342766245)) (node (lf 1531287650685304900) (lf 129755660517446) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 70927023841345) (lf 1135014321366990912)) (node (node (lf 106114751783085) (lf 12013928496) (lf 106114751783085) (lf 106114751783085)) (lf 8657838175) (lf 3506487) (lf 1144052856904466556))))) (node (node (node (node (node (lf 1106053) (lf 864774701003046936) (lf 1106053) (lf 1106053)) (node (lf 97318390276241) (lf 15839158380) (lf 97318390276241) (lf 97318390276241)) (lf 15504023779) (lf 3473723)) (node (node (lf 1171471) (lf 1143997876692451352) (lf 1171471) (lf 1171471)) (node (lf 1414197357364863026) (lf 10335912064) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 139104127639725) (lf 3359103)) (node (node (lf 122606218076303) (lf 94565516771372) (lf 122606218076303) (lf 122606218076303)) (node (lf 1035945575865442498) (lf 122056126660702) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16712114357) (lf 1116999921515298860)) (node (node (lf 11879653541) (lf 1135030259721961544) (lf 11879653541) (lf 11879653541)) (node (lf 16443416725) (lf 130857722298476) (lf 16443416725) (lf 16443416725)) (lf 70927023743041) (lf 125357412614216))) (node (node (node (lf 2483101701) (lf 1135001673762045996) (lf 2483101701) (lf 2483101701)) (node (lf 1387172460663054386) (lf 882782501905924104) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 15906676933) (lf 3342667)) (node (node (lf 11879456911) (lf 864777997390446622) (lf 11879456911) (lf 11879456911)) (node (lf 1135012671898730676) (lf 891809492638416944) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 110621361578709332567638062) (lf 107212584845336)) (node (node (lf 794649) (lf 9150449847353957941294) (lf 794649) (lf 794649)) (node (lf 1794243) (lf 107764757200964) (lf 1794243) (lf 1794243)) (lf 1693423836756623476) (lf 1116999921649516590)) (node (node (lf 130304007577741) (lf 9372063005305799114848) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711950549) (lf 8781713137456840015942) (lf 16711950549) (lf 16711950549)) (lf 3482023) (lf 1135023667417153620))) (node (node (node (lf 4764852231) (lf 136349106503792) (lf 4764852231) (lf 4764852231)) (node (lf 2023609) (lf 90169080578056) (lf 2023609) (lf 2023609)) (lf 131407143526599) (lf 3375461)) (node (node (lf 954862087250813060) (lf 864783494948585512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17114325179) (lf 108861047439430) (lf 17114325179) (lf 17114325179)) (lf 1657395039200706608) (lf 1134993976845107230)) (node (node (lf 125906229469349) (lf 864793387868880954) (lf 125906229469349) (lf 125906229469349)) (node (lf 6375989263) (lf 13288816710) (lf 6375989263) (lf 6375989263)) (lf 16846250171) (lf 1135014320561684532)) (node (node (lf 105015240155279) (lf 12013699212) (lf 105015240155279) (lf 105015240155279)) (lf 14698569883) (lf 3490073) (lf 1144037459110920203))) (node (node (node (lf 9740205152083657170950) (lf 783709902878392344) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4362543145) (lf 96766956503088) (lf 4362543145) (lf 4362543145)) (lf 8255283307) (lf 3342703)) (node (node (lf 101715094446217) (lf 9372080988917983051816) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 122055320911886) (lf 1630403) (lf 1630403)) (lf 1859763) (lf 1134999474403246120)) (node (node (lf 11745419427) (lf 1008911877164236864) (lf 11745419427) (lf 11745419427)) (node (lf 123159128408208) (lf 122057602613296) (lf 123159128408208) (lf 123159128408208)) (lf 140204578824415) (lf 1008911878976176192)) (node (node (lf 62126769446959) (lf 999897533097164814) (lf 62126769446959) (lf 62126769446959)) (lf 140202833862863) (lf 3244337) (lf 136348770959472)))) (node (node (node (node (lf 1597573) (lf 1143997877900525592) (lf 1597573) (lf 1597573)) (node (lf 797232803100295312) (lf 1112496871911751728) (lf 797232803100295312) (lf 797232803100295312)) (lf 1876069) (lf 3195205)) (node (node (lf 87420906365063) (lf 7084306415907579953182) (lf 87420906365063) (lf 87420906365063)) (node (lf 1126004373065261234) (lf 999889286625738788) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1135037413930598604) (lf 3309953)) (node (node (lf 855771350710796430) (lf 9150593961442522431532) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466157489704943750) (lf 882795696850763812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16443547861) (lf 864786795295408174)) (node (node (lf 12416589993) (lf 1144040757645852744) (lf 12416589993) (lf 12416589993)) (node (lf 12618104419007622332438) (lf 8781532981377116962864) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926889590849) (lf 136348770959432))) (node (node (node (lf 10000343173) (lf 1008911879311720512) (lf 10000343173) (lf 10000343173)) (node (lf 101716973625493) (lf 76974941798408) (lf 101716973625493) (lf 101716973625493)) (lf 134706081079493) (lf 3473751)) (node (node (lf 792713258540826760) (lf 1134993975838375966) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362592315) (lf 96766419533872) (lf 4362592315) (lf 4362592315)) (lf 140203773452463) (lf 1116999920173121560)) (node (node (lf 15235063971) (lf 1035923578652524590) (lf 15235063971) (lf 15235063971)) (node (lf 1925259) (lf 107762072682564) (lf 1925259) (lf 1925259)) (lf 16712114361) (lf 1144021519413788718)) (node (node (lf 130304812884109) (lf 1144050653250650224) (lf 130304812884109) (lf 130304812884109)) (lf 136354475983060) (lf 3178761) (lf 117660831318102))) (node (node (node (lf 13355786375) (lf 1144050654458658936) (lf 13355786375) (lf 13355786375)) (node (lf 1564839) (lf 122054918258696) (lf 1564839) (lf 1564839)) (lf 15504023721) (lf 3359079)) (node (node (lf 10268893331) (lf 1008898681950765096) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 1071986463082397804) (lf 1581121) (lf 1581121)) (lf 2023669) (lf 878300894658461736)) (node (node (lf 8412526040113757855906) (lf 1116994970223247418) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1958095) (lf 130854501433454) (lf 1958095) (lf 1958095)) (lf 8658067565) (lf 102263910432826)) (node (node (lf 131404458745999) (lf 2023564) (lf 131404458745999) (lf 131404458745999)) (lf 8389353557) (lf 3309861) (lf 125357412712548))) (node (node (node (lf 756683911430455428) (lf 9371729699350954491928) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8120639513) (lf 122055723941982) (lf 8120639513) (lf 8120639513)) (lf 16040943843) (lf 3391859)) (node (node (lf 120409073901723) (lf 783720900679024684) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042054213) (lf 7231916388498450808846) (lf 55531042054213) (lf 55531042054213)) (lf 8389599349) (lf 783720897659125804)) (node (node (lf 1384489) (lf 1026926275673751616) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 14899707998) (lf 5839167571) (lf 5839167571)) (lf 1148555360443678910) (lf 1035933476740448320)) (node (node (lf 62126769446953) (lf 107764153221188) (lf 62126769446953) (lf 62126769446953)) (lf 9371954918371161194702) (lf 3391797) (lf 139647305891952)))) (node (node (node (node (lf 1597575) (lf 864783497096069160) (lf 1597575) (lf 1597575)) (node (lf 483379) (lf 891820490371940420) (lf 483379) (lf 483379)) (lf 13134568224772871192612) (lf 3162439)) (node (node (lf 7600770206283894702214) (lf 6862963501421172195358) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 139101174472891) (lf 1540236) (lf 139101174472891) (lf 139101174472891)) (lf 1135037413527748780) (lf 123154967126112)) (node (node (lf 999903581552427150) (lf 1135001672419770412) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1679555) (lf 13154549828) (lf 1679555) (lf 1679555)) (lf 1040503) (lf 954870335063883822)) (node (node (lf 1417261) (lf 1135043453861691464) (lf 1417261) (lf 1417261)) (node (lf 14967038151) (lf 1071964476071067716) (lf 14967038151) (lf 14967038151)) (lf 70926621089889) (lf 139647305891912))) (node (node (node (lf 11074117765) (lf 1144019868133081152) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759956) (lf 792714907404861448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 13208400242012121219110) (lf 3277149)) (node (node (lf 14161240211) (lf 774711502401011752) (lf 14161240211) (lf 14161240211)) (node (lf 8523341883) (lf 891820487754694724) (lf 8523341883) (lf 8523341883)) (lf 1076488969238724782) (lf 1144021517937393688)) (node (node (lf 55528357437477) (lf 1144009971320029230) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679501) (lf 1071978767037874270) (lf 1679501) (lf 1679501)) (lf 8523833403) (lf 1008905281906409524)) (node (node (lf 1062952877763625100) (lf 98416223911944) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 136354475983000) (lf 3162383) (lf 1144031962425442390))) (node (node (node (lf 13355901063) (lf 6346436649659320827928) (lf 13355901063) (lf 13355901063)) (node (lf 2023591) (lf 7305793433487435923464) (lf 2023591) (lf 2023591)) (lf 136354878750888) (lf 3539303)) (node (node (lf 10671546503) (lf 9150593959243499175976) (lf 10671546503) (lf 10671546503)) (node (lf 869299194305118384) (lf 882786900355088398) (lf 869299194305118384) (lf 869299194305118384)) (lf 2007219) (lf 954870334661230632)) (node (node (lf 8412526040113757855876) (lf 105560633049152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893165199) (lf 11006902308) (lf 13893165199) (lf 13893165199)) (lf 1139548161054703804) (lf 1135014320964337722)) (node (node (lf 1071961176731410574) (lf 122057804316766) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1567320846489043028) (lf 3457321) (lf 1144039659006836836))) (node (node (node (lf 122891) (lf 9298023787849274884120) (lf 122891) (lf 122891)) (node (lf 12953526441) (lf 90170289389604) (lf 12953526441) (lf 12953526441)) (lf 68727060930661) (lf 3424633)) (node (node (lf 981886983751221386) (lf 7822257251347178405932) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026937276964839618) (lf 882783600880680974) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8389566565) (lf 878307491996762156)) (node (node (lf 10920724719606218145828) (lf 1135012667536048192) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1744981) (lf 129755526299716) (lf 1744981) (lf 1744981)) (lf 70927023841401) (lf 1116998270033264704)) (node (node (lf 11216124835161333678120) (lf 135805524934764) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1843297) (lf 3359031) (lf 1144050654123114616)))) (node (node (node (node (lf 1335443) (lf 864785696119324716) (lf 1335443) (lf 1335443)) (node (lf 1466515) (lf 122057804218462) (lf 1466515) (lf 1466515)) (lf 15369789605) (lf 3162443)) (node (node (lf 79724190736521) (lf 783713204097630238) (lf 79724190736521) (lf 79724190736521)) (node (lf 139101174472885) (lf 15838838892) (lf 139101174472885) (lf 139101174472885)) (lf 69826572574767) (lf 136352529252472)) (node (node (lf 794655) (lf 810743595270570030) (lf 794655) (lf 794655)) (node (lf 1695939) (lf 15973122158) (lf 1695939) (lf 1695939)) (lf 2089207) (lf 95666840666158)) (node (node (lf 97318390243469) (lf 1117015860944175200) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101255893) (lf 8781541999571487998020) (lf 15101255893) (lf 15101255893)) (lf 116061638510497148122693696) (lf 116561319690324))) (node (node (node (lf 13221798021) (lf 138548129792072) (lf 13221798021) (lf 13221798021)) (node (lf 1515699) (lf 1062930885047582728) (lf 1515699) (lf 1515699)) (lf 15504007367) (lf 3293535)) (node (node (lf 954846693886673028) (lf 783718698971414568) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575583) (lf 107761535811652) (lf 12953575583) (lf 12953575583)) (lf 62129856946225) (lf 963857191004717086)) (node (node (lf 99517413499043) (lf 9371810779537410097204) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695823) (lf 103365100126244) (lf 1695823) (lf 1695823)) (lf 16980598971) (lf 107214464221236)) (node (node (lf 11142328850567662002214) (lf 1112496869227397128) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 745555) (lf 3293455) (lf 123158389456992))) (node (node (node (lf 40134926082057) (lf 7084324427007554584600) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362543157) (lf 9530605582) (lf 4362543157) (lf 4362543157)) (lf 16644866216) (lf 3260781)) (node (node (lf 1677910025) (lf 1134999473396514856) (lf 1677910025) (lf 1677910025)) (node (lf 106115490054320) (lf 96766553096206) (lf 106115490054320) (lf 106115490054320)) (lf 2056419) (lf 92368305782824)) (node (node (lf 6912598055) (lf 954868681635692608) (lf 6912598055) (lf 6912598055)) (node (lf 15101173905) (lf 8781650068370359042084) (lf 15101173905) (lf 15101173905)) (lf 2089087) (lf 954868683447631936)) (node (node (lf 35737416622125) (lf 12013633664) (lf 35737416622125) (lf 35737416622125)) (lf 105784551419033653416149022) (lf 3440943) (lf 1117019160754192486))) (node (node (node (lf 918813498284261508) (lf 9150593950447406153752) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711622825) (lf 108861987061830) (lf 16711622825) (lf 16711622825)) (lf 13429734148749317144620) (lf 3539321)) (node (node (lf 6375596047) (lf 9150449846254446313516) (lf 6375596047) (lf 6375596047)) (node (lf 56630687899719) (lf 96767359221808) (lf 56630687899719) (lf 56630687899719)) (lf 7852433461) (lf 1026927928967725100)) (node (node (lf 11879653543) (lf 9372081002112122585152) (lf 11879653543) (lf 11879653543)) (node (lf 14295916741) (lf 130855172161606) (lf 14295916741) (lf 14295916741)) (lf 70927023808625) (lf 1144019867797536832)) (node (node (lf 106114751783081) (lf 13154803780) (lf 106114751783081) (lf 106114751783081)) (lf 1056865) (lf 3522871) (lf 756688309945958424))))) (node (node (node (node (node (lf 1138821) (lf 83572547977240) (lf 1138821) (lf 1138821)) (node (lf 106114751766673) (lf 15972810803) (lf 106114751766673) (lf 106114751766673)) (lf 15772475619) (lf 3350935)) (node (node (lf 9961593097067773902854) (lf 9298275989428408090648) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 105016045559963) (lf 11007000612) (lf 105016045559963) (lf 105016045559963)) (lf 139104127590605) (lf 3383707)) (node (node (lf 122608365592731) (lf 1144008871808401452) (lf 122608365592731) (lf 122608365592731)) (node (lf 963883583311200390) (lf 129752708055148) (lf 963883583311200390) (lf 963883583311200390)) (lf 16980549861) (lf 1135001673426501676)) (node (node (lf 101716168319113) (lf 1144037459110920264) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098995421161226388) (lf 15838740588) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023611969) (lf 126456924258376))) (node (node (node (lf 4630585349) (lf 1144008873016803372) (lf 4630585349) (lf 4630585349)) (node (lf 11363716797751741530148) (lf 891789701160681480) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 15906676901) (lf 3391829)) (node (node (lf 9731940489) (lf 9298023791147809767454) (lf 9731940489) (lf 9731940489)) (node (lf 1135012671898730668) (lf 999895883695505456) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 110621361578709332299202606) (lf 83572212760600)) (node (node (lf 794689) (lf 9298023799943902789678) (lf 794689) (lf 794689)) (node (lf 1925315) (lf 130854501384302) (lf 1925315) (lf 1925315)) (lf 13872528070710259515448) (lf 1135002772938129454)) (node (node (lf 103915460010125) (lf 9372081019704308629600) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101239449) (lf 8781713150650979549278) (lf 15101239449) (lf 15101239449)) (lf 3514795) (lf 1144030862913814612))) (node (node (node (lf 9597689991) (lf 138548129792112) (lf 9597689991) (lf 9597689991)) (node (lf 1564851) (lf 96766150443016) (lf 1564851) (lf 1564851)) (lf 131407143297191) (lf 3391845)) (node (node (lf 2080579607) (lf 9150449844055423057960) (lf 2080579607) (lf 2080579607)) (node (lf 12819226783) (lf 1062971567246245982) (lf 12819226783) (lf 12819226783)) (lf 958563) (lf 1135014319085289502)) (node (node (lf 125906229502117) (lf 864793390553235514) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731087) (lf 14899429470) (lf 7449731087) (lf 7449731087)) (lf 16846119099) (lf 1144013270727770164)) (node (node (lf 131404458762415) (lf 12013748364) (lf 131404458762415) (lf 131404458762415)) (lf 16846119067) (lf 3178785) (lf 1144037459983581280))) (node (node (node (lf 9740205152083657170948) (lf 783709905562746904) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4362543129) (lf 12617678988) (lf 4362543129) (lf 4362543129)) (lf 16040960235) (lf 3375473)) (node (node (lf 10268876937) (lf 7084333445201925619756) (lf 10268876937) (lf 10268876937)) (node (lf 1728707) (lf 129751902421006) (lf 1728707) (lf 1728707)) (lf 1728691) (lf 1135014319756378152)) (node (node (lf 15503515811) (lf 9150593972437638709312) (lf 15503515811) (lf 15503515811)) (node (lf 15034073232) (lf 130853695766576) (lf 15034073232) (lf 15034073232)) (lf 140204578824383) (lf 1008913531800387648)) (node (node (lf 35737416605737) (lf 1071955127135223822) (lf 35737416605737) (lf 35737416605737)) (lf 140202833862815) (lf 3309873) (lf 136352529055856)))) (node (node (node (node (lf 1138823) (lf 783713206245113886) (lf 1138823) (lf 1138823)) (node (lf 864788446912512144) (lf 107764757454916) (lf 864788446912512144) (lf 864788446912512144)) (lf 59930162274341) (lf 3260741)) (node (node (lf 96216999387271) (lf 756691603649003550) (lf 96216999387271) (lf 96216999387271)) (node (lf 1126004372998078618) (lf 1062939681409040420) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1135037413930598572) (lf 107213927612460)) (node (node (lf 999886538786652302) (lf 9371954890327439704108) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 40136939708425) (lf 891802896105521188) (lf 40136939708425) (lf 40136939708425)) (lf 16443547829) (lf 864786790463569966)) (node (node (lf 11879653513) (lf 136347495825480) (lf 11879653513) (lf 11879653513)) (node (lf 12618104422856248573974) (lf 8781650074967428808752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 70926889525345) (lf 136352529055816))) (node (node (node (lf 11074084997) (lf 105562780860480) (lf 11074084997) (lf 11074084997)) (node (lf 103915996881045) (lf 78074452492296) (lf 103915996881045) (lf 103915996881045)) (lf 134706081079461) (lf 3490135)) (node (node (lf 10134659219) (lf 1144001175227334686) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 107764757135428) (lf 8523358271) (lf 8523358271)) (lf 140203773255855) (lf 1134990678310223896)) (node (node (lf 1017911383462019235) (lf 95665028399150) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8634058124478226382986) (lf 999907978860281926) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2039993) (lf 864790093830291508)) (node (node (lf 846773498580074636) (lf 1144052852273938544) (lf 846773498580074636) (lf 846773498580074636)) (lf 123159665344664) (lf 3211529) (lf 1117010364661170262))) (node (node (node (lf 10134610055) (lf 1144052853481914492) (lf 10134610055) (lf 10134610055)) (node (lf 1564823) (lf 129751499767816) (lf 1564823) (lf 1564823)) (lf 16711999657) (lf 3408231)) (node (node (lf 10671562903) (lf 92366493515816) (lf 10671562903) (lf 10671562903)) (node (lf 8657575985) (lf 129751768367212) (lf 8657575985) (lf 8657575985)) (lf 2056437) (lf 864783496760524840)) (node (node (lf 8412490009117514285188) (lf 1008911876090298432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695887) (lf 999906879751307332) (lf 1695887) (lf 1695887)) (lf 139105067180221) (lf 107214866874426)) (node (node (lf 855780697969049742) (lf 12617932940) (lf 855780697969049742) (lf 855780697969049742)) (lf 8389402709) (lf 3375401) (lf 1117018061242564708))) (node (node (node (lf 756688309476966532) (lf 8265006119719660945432) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953526453) (lf 129752305336428) (lf 12953526453) (lf 12953526453)) (lf 16846282987) (lf 3252619)) (node (node (lf 837756402512576650) (lf 6862999537914772619308) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953868501719538221060) (lf 7305703364793423233038) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8121131109) (lf 878297596391964716)) (node (node (lf 26940786663433) (lf 9150611986836148224064) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 15839232108) (lf 14698586323) (lf 14698586323)) (lf 1148555360443547838) (lf 1035935129564659776)) (node (node (lf 11215908654132681343016) (lf 108863664848966) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 8265145767599913156766) (lf 3473717) (lf 139651063988336)))) (node (node (node (node (lf 1204363) (lf 1116985076229275688) (lf 1204363) (lf 1204363)) (node (lf 1482931) (lf 999906881429028932) (lf 1482931) (lf 1482931)) (lf 13134604253569890156580) (lf 3211591)) (node (node (lf 7600842263877932630150) (lf 7822194193255813709854) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399665325) (lf 13154484292) (lf 103916399665325) (lf 103916399665325)) (lf 1957999) (lf 125357412974692)) (node (node (lf 8191210140077751713934) (lf 1144008871808729132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1794253) (lf 13288767558) (lf 1794253) (lf 1794253)) (lf 974951) (lf 1026927929101942830)) (node (node (lf 59926672416805) (lf 1144050653250650184) (lf 59926672416805) (lf 59926672416805)) (node (lf 14967038103) (lf 107764757037124) (lf 14967038103) (lf 14967038103)) (lf 70926621089857) (lf 139651063988296))) (node (node (node (lf 13221601413) (lf 123154966773832) (lf 13221601413) (lf 13221601413)) (node (lf 9002839869819446395028) (lf 103364026236936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 13208400238163494748198) (lf 3162463)) (node (node (lf 99516071190675) (lf 9150359772062875484200) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341871) (lf 999906878811783236) (lf 8523341871) (lf 8523341871)) (lf 1144045712696787118) (lf 783713201077731358)) (node (node (lf 55528894308389) (lf 864790089333997620) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906480325) (lf 122055723843678) (lf 15906480325) (lf 15906480325)) (lf 17114833147) (lf 1008913530995081268)) (node (node (lf 1433647) (lf 806234502379896840) (lf 1433647) (lf 1433647)) (lf 136354475966616) (lf 3211535) (lf 1144031966183538774))) (node (node (node (lf 13356032135) (lf 6420241640352802766872) (lf 13356032135) (lf 13356032135)) (node (lf 2023575) (lf 8191237149027105013768) (lf 2023575) (lf 2023575)) (lf 15436906664) (lf 3178861)) (node (node (lf 14429708439) (lf 9298167911833444024360) (lf 14429708439) (lf 14429708439)) (node (lf 106115624304824) (lf 10335928334) (lf 106115624304824) (lf 106115624304824)) (lf 2056439) (lf 1008898684836642856)) (node (node (lf 1368103) (lf 1116998268757803072) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 7305793448880598712356) (lf 16040845519) (lf 16040845519)) (lf 139105000128700) (lf 1144021520219095098)) (node (node (lf 1071961176664227982) (lf 129754385711212) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1826911) (lf 3457325) (lf 1144039662764933220))) (node (node (node (lf 1155211) (lf 9371810764144247308312) (lf 1155211) (lf 1155211)) (node (lf 12953526425) (lf 1261708) (lf 12953526425) (lf 12953526425)) (lf 62129722662957) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 9150422824656682041388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 954875284410613892) (lf 891790800135438350) (lf 954875284410613892) (lf 954875284410613892)) (lf 8389566517) (lf 107213927022636)) (node (node (lf 10920724715757726105608) (lf 1144019866925006912) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5704933445) (lf 130855037943876) (lf 5704933445) (lf 5704933445)) (lf 70927023841393) (lf 1116999922857476160)) (node (node (lf 11216124835161333661736) (lf 882803944261713956) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 8657838175) (lf 3424567) (lf 1144050657881211000)))) (node (node (node (node (lf 1597587) (lf 94567664255020) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 81373256810504) (lf 1482805) (lf 1482805)) (lf 130307497681093) (lf 3195211)) (node (node (lf 97316511015053) (lf 810734799177547806) (lf 97316511015053) (lf 97316511015053)) (node (lf 139101174472877) (lf 15973056622) (lf 139101174472877) (lf 139101174472877)) (lf 69826438324327) (lf 138548129915004)) (node (node (lf 4362330137) (lf 864786790799114286) (lf 4362330137) (lf 4362330137)) (node (lf 1794255) (lf 1212544) (lf 1794255) (lf 1794255)) (lf 2023655) (lf 95665028358190)) (node (node (lf 130304007577765) (lf 1135030259722092640) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711950551) (lf 999906878006476868) (lf 16711950551) (lf 16711950551)) (lf 116061638501487749844697152) (lf 1117009265149542484))) (node (node (node (lf 1105927) (lf 139647641436232) (lf 1105927) (lf 1105927)) (node (lf 1564857) (lf 81372988309512) (lf 1564857) (lf 1564857)) (lf 16040911047) (lf 3318163)) (node (node (lf 954862087250813074) (lf 864783492264230952) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 17114341567) (lf 999907978323411014) (lf 17114341567) (lf 17114341567)) (lf 70926084202545) (lf 86870747643934)) (node (node (lf 125905692565667) (lf 1144013269854912564) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 11812421680) (lf 7449731143) (lf 7449731143)) (lf 17114816747) (lf 1116991672963498036)) (node (node (lf 91277957943850287122137102) (lf 1071955126732570632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14967070931) (lf 3326223) (lf 1117015865977405536))) (node (node (node (lf 9740061028098481635332) (lf 7822194189957278826520) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825639465) (lf 10335977612) (lf 3825639465) (lf 3825639465)) (lf 1925227) (lf 3342701)) (node (node (lf 1261038683667218440) (lf 1144006672785473576) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 565315) (lf 12617629710) (lf 565315) (lf 565315)) (lf 2056403) (lf 107213658914856)) (node (node (lf 11342766243) (lf 9150539929242110165056) (lf 11342766243) (lf 11342766243)) (node (lf 15034073292) (lf 999889285820432420) (lf 15034073292) (lf 15034073292)) (lf 70927023726687) (lf 954870336271843392)) (node (node (lf 62125695688749) (lf 16577036416) (lf 62125695688749) (lf 62125695688749)) (lf 105785658228184424664121374) (lf 3457327) (lf 1135033563021803622))) (node (node (node (lf 7527046280383705464964) (lf 9298167903037351002136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622809) (lf 122056126595166) (lf 16711622809) (lf 16711622809)) (lf 13429788193594314407980) (lf 3187075)) (node (node (lf 87421577519247) (lf 9298023798844391161900) (lf 87421577519247) (lf 87421577519247)) (node (lf 98530627489893313900199942) (lf 12617728148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980582645) (lf 94567329038380)) (node (node (lf 11342766217) (lf 1144030862041055304) (lf 11342766217) (lf 11342766217)) (node (lf 14295916693) (lf 13288603718) (lf 14295916693) (lf 14295916693)) (lf 70927023808609) (lf 1144021520621748288)) (node (node (lf 97318524493969) (lf 16577495108) (lf 97318524493969) (lf 97318524493969)) (lf 1843423) (lf 3359035) (lf 774702708455473176))))))
set_option maxRecDepth 524288 in
private def p18964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ac2ea41178986045c0df87070b121bfa0dfc2bf098606fc2d186948bbb1e8c2c4879a8b471c9c03c820105b609040e741bf857e1d0c26186af04da147433b8513037e16240ef87530dca1b1410a82b102b208ec2fb85a30bba06f424b83ff0ae106fe33b86af0f621b7435f80c703b6056433b87b1057e1d0c261826d0a3a144c007800700de0ffc2b887530d7e1e2424b82150562017452680fd037d1ec603d807907ce043a3a1c07b0432150c14746af8d5e130a08bc007002e045c14d8c1e8beb08ec2fa85ab0ce214a208bc4c30d5e045c39dc6e50b121b72357c6af0b121a9a08bc4c3057e1d0c08b826f05ad1af606480c70d79045e39381590e76032406386c50b121eac08b86be8e8701e40fd81cf04820b52393c71d0b121c9a39dc26b180a144c3a98215056208ec2fa85ab0bd619c43a187e90e7613b4112474384d6144c2c4874309e614a234ac69f0b121a6233bc4c30cee1ec43dd86fb183614dc3b2829f05ba155c2858695182d1ec626185950afe1b743f684c30f8e1eea362c0c9018e1ec408b86c48f8f308c26185950cee006400385370dfe0a7c16e85570912142c0a887cb0e7604dc59e467789861f1c61187648ceb19dc33a4c23982a130a3e3c4c30f8e1eea3e0c07b03b62cfa3ddc7c10f76162c3f447c18b1216543e047538ea616243a6473598221cd42ca873a8f8f001c00b84c30f8e308614e8c1f8176170a3e3c1950f8e16542c5857f183d2cf603d8b3c983f0cb418d87ed0fd20b7429b8491183b141c2ab47c78dae1eec2be85890f8e1f04608853718161cd260dc7c70afa1eea602c07b0432301234ac2070d2930662ea866b0cf1305e03b8019000e06bc2448150982b16542cc87708bdb17b42d086730a511d963b285970f75304e39a8c1184d6144c10984f30266088e2948223181f2d24339411385960432087c10f049e044a606c4dd0aa5045e16581169817142c2ab4c09857e0b6a602c2b90515045e03d807901ae045a328c66b0ca1300e2ad85c096931a0c2f64b418a8615ba370c5ab0bea08ea2e9c6770ba51936343864c8987130c60186e08e4701ec5a0470389c20962333c44104b115662ac820b0a3a0b242b7857109c2070c12c45598a6e154c0d1855689871564191831b06c60d7c1ff8c0308b6117428f8c050e061dd40f685910fe214dc283856b0aa615bc24b84ad08e20aac39184c302b21764333470388b6147c3c6832d063601e403b800f000e0afc5fa85370fe22d2403786ab015a01741038703092611e45274b498fe20cb418d807b04ee0b6c1038703092611e45a44c058ab2300c22d845d080a147c191831b06be0d8c196832b0036005c00780070fea16142bb87750fe230141d383a104ee0bdc1b9830718120b6c12682bb096e1122604c507080a147c19683230032001c1008207096e1124124824d09d20b5c2a7829d180f052c2184c058fea1e34196832300f201dc007800700de1aac056805d04021c8c25b849d14a1300e191831b06be0eac1d287d98b86005c00380bc8b8701ec03b8a5e8b4b01ec518455986460c6c2ac87d903b20d7c3c486dd0fca1c741d5839f02b21a9c3d5826900ba03240bc85d50b4a170c06f45d98b5617640de4c018b4e171208bc3eb022d2ffe10c851d0a8613a25fec217046508de10b823697f70ac42998285842a0a122acc5590fb30c8c18d800f000e1f943ec8a5700dd1f6603c8077015a1a622acc55906460c6c36e87e50fb21e2402e86a714af0eac1af47d98f121b740ec849714ae112c3ec851702b61a64100877104ca05e42e785ab0c9a10e417e87ab073e0e8c3dd81290d4d295e007800708ae12b43f68a5700de01b41d582010f76161c3b84a578fda295c3dd858717f9295e3e5831b000e006c17c83a50f360bb4525455986560c8c18d80790036003c003878917f6147c0b581d705760b2416386dd0fca1dc43f686bf0896156417c87cb0f760eac1d2839f00de1a9c3cd87ab07e6017417683d914ad2ff63b882010d312fee03c81d303b21b743f287d902b6146c28b869904021dc413285590f760eac1d2839f0d4e1e6c3d5805d01920bf41b68179071a173c2adc6870c5515662c985870fd21fb416481d58a6e15b20e9c1d3049a075216ec55b099e156216cc2dd047e0b62461c8cb118615fc4634bf992d626842cb89a497ef25cc4d5857b13592fd615f856e97e701dc019807c97e30e541834bef849a0b521c7c519071d2ee601b8bb8837f06fc11d85dd0cee17da184c2e506112fb603b8037067201fa0cec19d00fd177e33585de97d701e404b4bc380ee2f0a5f4c6610c692f9e16f840f00520bc25f2c50709d11846233832e8b9b184431f85cc97c70efc2744be188ce12425efc1bb01112f761a7836297b70f0c1974bd9805205c4187804300c5022603a808897af063c0364bd584ee0b6a30ac67f0c2911f625e847c97a71a1c2fa4bd1830601b25e7c04501112f360c5806c97970ccc5e4c34d06c52f1e1658537177d2f1633f85b497870cd403f45cb8cde172a1b4c34f012d0d9e1b3831306d12f061b6838a977f14741f3856e977b147c0b1825897770d6c04d4bb986720be25dbc51d095a2ed60b584489767126c0ae81bc97630e6c06983b6975f100c209418d842604e4111417d831a05f412c4bad880610d2292c5130a49) (ReplayFast.packedGroup 6 0xbee2db82258d0219620abc2bf04f20b6a0a2c6870d09047e12782da822f16dc00dc6810c19006614e80ba802f186433785b8801f1a1c2ff40078bda045c00780190ee2001c1d283a70fca1a9c2c087ed178e047c35f4007801e045c2f680190ee20cb4195831b0036005c00385c3017a030c1d583a1042e142c3f283730b021fb428e85370aae154c27482a10836124200cc019028a0b641048698828b005c00382248033005c00383a71842006c1d38509065a0c6c00b80070aae0b7426f84e1028a02ec0ab8386801f17b408b832d0636005c003800f003214241d382fb0aae0b742708c1f028b09d40a282330282124217dc017000e308200cc117001e09d400b800700320afc16b8225853a18aa00cc00f022e005c0038019028a18aa0fcc20906c505162838275042e0a740a282328033045c00782750bda0c6c00d8017000e0bec00c857d0f4e1f5436782ed03f2030c10b850b053a08cc0c282d883f301dc5344019803207e411287d883f3006c18d800705f6113c3cf87cf0f1a0bb43ec87f501f20cac191807b07421ebc1f983d9169d006603d80790032113c36182bd021a033c3ec4019865a0c8c03c84b1003208941b5872b0fc2126c0fc436b844a07e424e84990e3108961d5845283f3005c00380bd00f62c2200cc1fd03a5003e11285ed022e0cb4191831b0036003c00380190d722f1c3be857d0eea113c1d2839f08a21d6418382f70eda12c43ae87610ed20bf424c82ed1739006611285ed022e0cb41958323063601e400d8019002e003c00380f906d61dd422783a5073e11443ac830705ee1db43ae876103f21da417e877d07e60bb41ec8b9a86d708942f681170afa1df41b583a702321a821b5c5370a3a0cb4195831b0036005c3ae836b0ec20dcc065837b07ae17cc131872f0a16155c2a982a10922085c2d0c41b09d10dee3ae836b0ec20db400d801706560dcc27885130b4e16ac226850b0ed21d6439782ed04c614a41bd867286d713c429b851d0a260e841f187590d4215bc2ee85a704da093c21f844d0a520e6c3b4867306d60bb41bdc5a10c4e0dea208cc0f0ab108962f681170b2e104429b851d06560c8c00d8017001e08942838451089a1e343ee83090b4e0f8c2a987af08360bf450084e906e60dfc2e145a78a6e147419683230b890896196832b06460c6c03c801b0032005c00781f9089e1e341128bf1087e1772112c5a90ea208543e785370d56134c27585090a161e7c39f82ed044a14741f1856f049e0e6a112c79f0f5e0db411285f10b4e18a41bd422584ba0892355c6af074e048c35546af8a6e0cb418d8017000e155c2a98491054218ae06185c28b5714dc28e856f0bba091c21d84e883f314dc22984ff074a0e7c1b981f90aa510462c285970bda045c19683230636006c00780070fea113c1d583a5073e114417c8795061212c43f086b30f4e1ed43ea8517080613e41b682fd01920bb41c68b9d0c5612ec2d586450821088e10984f304451a7e1ca83ee8cef0af416d42238a26098c11145f7832617d612682da8bdb0c8c18d835e8b8b15bc2ee84c3859212d20fcc51d089e1144205849109d2091c124856d096a07e40e74157884a0be208bc4c3022e30542f64117898617b42bf85950b8a055c08b82770dba1fb415f82d7053e0a7439a86fe8be7144c2788bc10a5217dc31545ed8b8a055c08b84c30dae17b460d8277057e0b5c14f829d18261bea2f6c4c302ae1d922ecc23b17a6173a2e2c4c302ae1eea2d4c2c50e85169628985ec8b4716a42f9455984260892264c05b01d5055e08b83a1074e130c03c8077002e001c0ab84c90b86038c07480e70186142c2d183ff0b8a176405686c504d6156406585130b4a13c429486710b5618ac5e083d90efa165c3f645dd8a3a14dc2b545d986360c8c1b145c58ec2165c3d545a389860ffc2d145a58f4e16043ae45a380f601e408786ae8993170c0ab8017000e045c1d380c3053a1c8a0abc117074e130c00b80070b86030c2ee84c30baa130c2e181570b4a0f4c3fc4157898613c408b80e301d2085c39d826b0a26147415f874304b20b6c0ab81d909920ffc2d185710ea60ac424b85290bb219c2264c3d30d3d045e2618117099217143fc85890fd9171626184c90b4b15f42ba87e88993045c26184c90d6615f435344c98992045c26186e500ba1b3a264c4c304da17d433b8017000e13242d280bb017a037c14e826f073a0b5c15e86bc8b4b003c003806f0b49132626487d88b83085c14e826f0a1608d2264c5c50b4e19ec261826d0bea045c33b85230a261424264857d0a5213cc22e8747042e0a741378233084e0b72264c7ed073a17142d3867b0b8216ac315826d0a2601ec03c87ab0a520324264838b07ae0f6408786be8dcb045c26186e90afa1b72367c7950afa1e222fac1170cee130c03d80790bea1a8408c86b907fe043a2fac58102461aca08bc4c30cee045c1ff85370a3a2fd42b782ab058a0b2c16486af0d8a17d435085970d4d1b1636785970db917d6063826d00f617d428385530912082c36285970e3a078459f46c58e1a1f0437945f58a261b142cb874b0e1a17d43b446c58a261d3438e87cb0beb08540ac84ef0be91abe35c85970d7d1a5628e83ff0add17de3438670822f045c26185d58baa16342c487708bab1fa42cb8778837f)) (q (ReplayFast.packedGroup 6 0x1c9e1a98726984f09dc16b45ff8bfe03d2612c02b00f9308e1a583609843081c16c4c1f87120d0417f4c1b87ce305e1658570982b010439780629513014c18440d195122a4a066c0d1019a008a558c041008a289a544cab1032e2a22293c4f30a4d304e194831f180b147c28e84b097eb01040314bf180aa0c225f4c03901752f7e0f9865f0db91af635e806e97b703e41f74bd3808a0c025e7c33506c52f061a783609777157c1ef42ff808a0bfa5dcc0e5176b08a405d452586b62faa0bbc15b02ed12562778524891f123c18c84948ac30f8c367453b878603ca0b2c0230b52059412c45398a7214ec19742b7856e15825d8c0050026054a5d6c5370aa52e6e2798528972f14d41424b4f80a60d545f54b41809a0c1c1d0806a8daf0cc436b4b3d88ce124a584c53704651fe605480808feb0ccc1af44cb899610d20cec03503390dee190837b07da0b2c2b647f188ce12323f6c1bf0bdd1eae3d586f28fd30ca4248472f8e5e16b23f2c3110fc32fa41ea475d892a124429c875c8cbf2f142f0465b868a03f404545e9978a1f1a2e5c01100dd04ee1e181148007196c32f831b0b9617a409d81f70006048c02f47dd88ce12da08bc02706820c3c374811705e11f6608285d48fab000c03146bf861e009c35f45cd8b9a04ea3e7c5b300c51afe5ec840f0d7d1f2e014840f05e51f1e0228341010d1f061ee8389060d1eee0dd808a8f6b013432347b1868e2f7a293c2630a4d1ebe029864785ca191a162c543058a15b23d5c2c301e901fe0d2807e883f0f1c1e2841f085a13a2204c4a30cc616f20b3c167081204ba23ec46108f918260bf86088f4f0d0c2fd41c1812a07045f547a385da1daa3cfc1cb039a09620e0c2c703811e6e05880f48f2b08fc088478d809e014412c46b382061aca3c4c5050a5e2ff23bec0e50d791de607480e304b11dd602b82588ee30d1407e80868edb0e441b9471d88ce01ec38e40178602005c043466d86a619b23b4c3f707a90c2e221830a8ecb02ec28880bc8ec311ac3aec46909d11d6605d80bd0a222ff23a9c301036e10cc25a47518dfe0cb402f474d81660dca062c301002e1b7205fc0c5001202fa3a5c3c509d11d1e21286608b43108c2d0474386260c8424845f98ca217e237fc3470dfd1cfe235846906fa0e04274473b884e053a39ac5090aad1cbe5e280868e5714341c344818a9a13042404727887e0c1238ec35717b51c662a684c108fd1c361ca83048d7f1afc1784707867200dc03e46ff80822f7a20ec12d0839132e265864e86070e2418146fb87760caa379c0b101e116c61a985b08dd30104043441d883a10ec20546e586aa014c04d468d831601ba341c3f10d03150c162828c8cff06ec36e466f88c206ec252466d887e0c22335c35500a60252324c521176115be28b856e8c8f0d445f8419d80ee0672321c517175910de28b84368873145c21c44358a2e10d2177c2df05dd0bce16f82f285e30b7c1784283842a0a0a1c5c5190715149e28985268a53144c294438d8a320e322b1c5150ac5158628a856086070b84181430185c20c02045c075011508861098220844f084c113408780ea021a17fc2e105fd181e1ac866c8b7f181c2df461f8d02187a317c6430c5d18fe33586488baf19ac2eb44cb8d06132a31bc6830c8d180634186008c4718fc34646198cde18622fdc67f0bf5188633f863686231884188461f8c3e0c4230ec623062117ee30e8310847717ec11d45f98bf208ea36ec34100ea2f3a36bc03105f10fce03b83f283ab14740ea46cf8a3a2fd2079c07b01e503be03d80ee81eb01ec07a40f780f603da186c2e506190c1617283048d8b01e45dd409b80f2026a2b5c51d0ad50a3e10c828e8ae714742b9456d8a3a15b2078c07b01e10dce1738372810301dc040408380ee020a17bc2e305ed15c628e8570846b085c11a46c38a3e2ed2224c51f08910c2e172830a860f0b94183440b85d2102a17ac2e305e90be617182f8825f086c097409980f2026204ac07901290da603c836880ff01dc03f407d80ee01f21cdc5210735025e1ad80968cc30b8c5dc463b8cc218ea35fc01b0b5d1a7e1a8869e8383070412c46638c7e198a35ec049009609622d9c6070b6501ce0c7807180e200140394155831209620a6c1550016053204bc07900a2072c04b46b986de0f22359c0ff04b118260c882588bfb08ec30485fc8d5f007406046ab88ba116c20284488d430b8c19882f68cdb01e41e181050cd91a6616e82cf0a9a20ca343c2cf0a9a25d2342c3ff06bd00f6171803d05f118d62a68b968bab01ec2ea460f8c6a1984307466d81e2004404a46598a8208ca319c8e111ae15fc472462b8d921bd40f086ee8c5309040e845e98c0e17a2032c00500c9132e33684ca80cf02c406140658026052a000c06700020192313c0a706c118960b081d0851b0864146460d88de11b427445ff803e0cba2f8c0db017917b617484e88b9319842e445e78d0218ca2eac0b1078603c22e2c317062616d6290851d07d916c621f84b48b5705ac0e845a9843a086c01145a78c7e179a2b7c15b17590fce19c808286f70c8419483ee851714741628b40846714742b7413d84320a5c11a8233051600e409e80b100450dae2ea87750fe216443f2432d8b6a19fc2d6432b8c4a0c42191c279057e0b5218dc66f0b61) (ReplayFast.packedGroup 6 0x24542bd891687070e0c3504289878e0a220f9c1bb03e5343608283f09a1702a45e44d0984c2089a683cd071a12259c2c289a49a13160c2cd897a9a0f165c2ca857d12d534162ba8832881711a42054d0397d60b1c04a43e587ca0f841974d01857e0ae42a4419f833e0614213814c99ff10fc22d4cfd804e26d267dcbb708b533e619b8425091921be08c811d10dd326607c8219043a270c4e380fd01ee0f0c4ea413b848e092c10c821d01de04ec64c4cf788960eca64ac3c3192933d60d68c5e99e7090412682d6851302c414480f499e30dd46484cef8abe29ca33ac50f09d1125633a849480ff0cec03f4ced87860414078447b8a9a11ea675c1a10ff133a613581748de31bc409b86fc93eb15741f649f393ea27cc12c4ce7939a272c12c4759819e1d621d8c52107612ff65fe8c49091d331e28d851f099a13646634ce5826e088a381c4d70e0531b61e18cdf0c8e041c3ba4169827603d2026c04d18d905960b2816904b1338e1d5845c99c30d2c1ff87f499bf0ffc34f4cdd930216444a74cd5980a335266dc0e719151df6016806d0efa01c266ccbd7043601c40258cd787561aaa66ac2590386083c668c2bf096d070e0e18cd0995f0874657421b8a3e146c22d414b842e086c0a54cd3815631da668c1c704b1333e16583ec880f0ba4203832e999b0ffc1b34cab842e32aa665c5751899332606780ea983309ac60c4cc7886211623f2c4b90fca195c662c2ed08f5330e26f85529983141c2a9447b88c212ec23d40618082018265fc51d064132f600e800b018532ee3ba8646997332dc283845c996f117422d8405086103a60748385076d322e1178c8a86e70dcc3064cb5863212da659c0e70d1932c61fd82cf025532be10b80c098fb130463e4cad8a0e10c2655c26f04b12f360178bcc995314bc1da4ca78a5e116a652c4ad08a9328e29782588fab0aec16a46138a360ed22d9c27701d50cfe230833f0c3d00a60138be7081e065c0b88613005216cc3ea4ca18c5e0e2a64fc2bf0ae102ce1bf80b2951313041fe8a888edb0e4427440b381661db2544c2cf0a9a167a096c12d08151676167855f0b3911fe230847e86ab0d5454444f989f219165d786430c9a1912070c0e501c11a36017868c993b11845b3422d819e0962070c22d17d1036607080af01b1061e0178187193d04261aa8108992b0d640828c9501ed05ee26082cf193a12020aac17b02a9327e116814a993b07dc11285e29937157c4bb4c8b81622fa2186c3c31915070602881c08213147c29080530619038e0278109072e02bc07180d89933087410c80f4992f0d9c1d58070992b004404a4c9387fe0fc2648c0b1007208bc06145cd814617323a5c3c70e95323e1c984e8991b0034010814a991702c407b4bfd8a1e2ff2644c52101ae0962643c0eb076d17361a78c22805300a42e64c31868a30c2337c4bd0cdd0bfe1a082fe989b098c6264c2b89de14a25e9c3ff18552ee60168bb897370d045e947f9866a1fe25cbc26317350ad615a8b968edb0efc3b64c4b86b2042c164809a88db0a7462542f7806e0bda20ec46d0839321642688350b1a213a5e8c04d17a1320e1a48c7e9903033c08a436586960d9263fc0ab184531f616781f298f709bc16d4c79831601c25ddc3f7177531de073807297af02ac5eb4c75862e30b25dac0e917692f460178bd08987130c2584c738c160bc261ac03918690fce01b83f297a302ac5e8430388660c0c1f74c7189a21404637c44908ad31b61a4830698d719d43014c25814e30921b2c33306c902de05b802298d30e543934c6780821dc22f6c2e70bd931961a48362885710ac01e4c63873a0c1217ac40d05e9318619b842505e9183e1a2860e8b9b173417842ff861e0bfa043c0fd068a0fe41dd80868f9f00cc04147a78f9e184a25cc3bb0f4d12ce1988bc8864312e419084b2989b3134607852698bf0cec0414c5d816203ba257c39707dd12ae25584af065d316e27d8558831b13ec0c64c5982ba126c3214c57875202ea62ac00f0bd5314e02e817898a305640ba4c4f89ee1562626c4f3044d312e1378c498a162ff2623c2c90ae13116160828e98870a8416e4c41858212da044c347011130e61648b08846b09cc11a475386821d4a1eec0a71871021e04383dc8c8316fc320465f850e07420f8c6ff0376197c0f84c3f806a069c041470d84f6064a252c3510e19022625280888e5f07245a740618e5e0182292c1c90a4912962de8663094930f61a380889877013418440878c8216fc0434c3980562f0a61bc18b186b08bc0a5442f80a619b2210c42f084213a23f4c3170fd117f610a82b30bf910de0ad8403086d30ce14f82dc986303f460a45ff80f60f1c14485fe86030d041804c2386660d8a01ec33100792f6e213833b03562f823a9c045178a18543a98088833b0cd4054819c96830ffc61142118056029c1a48b4104211f0619882f48c1f0eec3108bc507f21dc407e803f0f810c0630a8bc5008a0bfc043838917b5010e021830087ab0bbc30783d48c4f109c2474211866a189a05ac0b506e5060616981810421309619a8c248617015c185477580aa1dd217bc33905ed30be16580f692bf257c176896e985b0d341af46498c920eb2357c043061e01820a9c0390d5e054a60cc175183214a2615c395075930a60298355060d))) (q (q (ReplayFast.packedGroup 6 0x6f4134829f05260a6c4cc894b127e313c2f585ef001e06fc159817511560af441f85db05b5031e05c83d110f209e41018451089e264c16c82db13162634149829b057a145c0ae8c59129624fc455865504c2031a05cc3d110f209e44838199044211442278993131626340fe893518b202e4327899916920a7449f8261031907f615d81fd05b502e627a847702ba316405c864f0272180449f8bfb0c09088641f83d110f2234413c8199120e355449a8221133204944c383a507a625fa27bc4f702661fb4113422184d20a7449f813304421fb63f68c508c0b0a444a5419985b2066416b45df82ba02e21e8c3ab130e0ea41e8897e8bb7082410388d10266241a2ebc227113e2eba2aac95b024e261a141c2a11a4d06f6610883e833306644688209107d066615d82b9055624d40ac890712962dc40ec89930332152c5fd84790b1218145b789970bbe123c2258bb3131906664c98907126a252c5b881d9133206645b784bb08ee06f44c585db0a0e18042aa853105090666483894b03b211c414186050bae0662628c1db18a11e363c6809a989f09846274cd7969219cc5cb40c7818e17f264cc26f05360b5263fc4b102d612da3b6c64107bd131e23384b0875f0edc1d7852b0ed910661988bc088131bfc0dd83470811105620a84c7083131960dd8b76987706541ee8c039a9a2a722fcc2610bf1184e01886a08a431484309422d82c208b256bc55f135d280e4ce899f0b1a2592222c4451875269e290851f060926964d289a70b1a25aa500c333092127ce121823f0229121e2418487065d274e4e484928823098c20849c98a9e15442f64769877615343b449c382b2078c67444a182ba1284321436587fe0d9217ac37505e914ce1ef81b70aba12da0f8c19702e207c2159c533056527061c4830493670d2c1df832e88470ccc21189b30925129e1a281bb0abe129a4dfcd0302211f861998be0888f015c22383088f63050c229432d80822fd419687b08cbb0eec240854d07ee1f8432e41f1897a07c24dcc0a7066a2f224dbc33317b926ce2a784e893130afc32c422d858e08b211ac505046909ce2828273046d227e31f85ee902303241b6838d1806037a0cfc30f008506760548bce81d703ac4fd819d014a0d3c5ee8c23066a275a0cec9b913f6067410e8219063e092c123834b022a03dc1a482470492092c08a823d14020c3c6738a0315ae02a4408419d937203ac63f89fb048e092c10b819d1312067c6708c23022a02a40138217138626cc4e98c9913920d0444f8c15026e045a4c4c249048e08f412589d71a6227ca0cec19d13ae201e054833d866a31920cecc230152272a075c9cb066a27ec69880a918fe319407589b5061e27ba075c9fb1396067463f80eb136e103c19c84e509aa11c44fd819d086231fc6858989138212ec4df40eb93f6272c054833518ca0ce427284d508e206742188c7f1a6233f4124823d0496335c1b180eb1a160cf4224845702da278460a8119100d335e4fd809f139526ce4d9830f13a5325e1c48d3e937331fc4dc432b88c20d1c1954c7f992e27ec0558d5d092e092426d818f1abe0d9c63f80710692335a64bc9fb0156357424b824909b62f440c18c970d55357e19c84d513f602ac0c78c97196d35764fd8d5d184a27626aecd0b13950ce619c89fa9ab70cc43424d2f86622f760528bdc86730ce401d89c4867300dc19c8d2e9a2f14b468b897c91870b3c4614c6b98d614a26acc3c30f35206e2ba881a9aaf0b8c18a84930861355615d820105b50ac61358528850b0ac41424d539a5202b26a8c54117c5353e0778a5e9a9b2a4c0cb8a86915b04744564d4b863a0c541af4d29866a020a5dec45d177a114a0e0c25503810ace159828498330c4c69443f183b630621b0c31f062e0d82189c313062e0fc26a4c2bd0221351e2308a9e9833056460c48d982fa117231ac63516dd1d0e21387430fe905a615e810d82d20432322c57511b105a60b480ee8173126c32240b7817202da6a2c6090d79350e1fe854d130935062af83f7130d34fe02080869a7b16fc6334d3b89862c22062c0450682031269cc0fd0f75349e0a08d269a6f14fc2b5461180f20d6c308409f813e0cd45ee405f804a017a26ec4cf09ba10c256bc0fd15ad34d61f381109a670b941a4832e9a6300cc19a8d2f815201f252cc2fd14b134b6126823f032534ae19a80a7168134a61a5835e8f9f0734362433b867606b43e74d2784e23122690c2bd02291e260a087889a2b16144d34d13869e0d7a208c4f30822149a5fbc52d17ee344c4bb4d11866a3482296c55d1a29066e2c08d1081d314b4074418183360602337c3470cdd342e19a8d0a8f5702c43d54d0989fa342206cc04901b1349629f832e9a47306c623809899bb33744c2468586961a12062c4b7096206dc21980c49a43029c1b14d1f8986073a68ec4b109861962343c4c10d0d329e0508c228b630e746144383859e2dc20ffc30f0ea5070e336843f0b6201540ff8ca7038500ee01d83828f770d1c3dd4d1b8a9a2dc2556cacf155a12f45684d19859215b25acc507181a10c21ecc3d916b1345e6898bf71363344c4d84d159a2e2fdc6898d149a2f15f42c2857712f126c62c889b09a27165c2c08d129a2b15f42ba89749a2716344d74d118aea15fc4b448fd8afa161447e4d0f91f6) (ReplayFast.packedGroup 6 0x2d4204ec00d003e02ec17186a9161a05c40b4809d1471105619382e3002a0c7415d82bf057a12dc04d89070e421cb42bb872882a301fc014832705d20b8c00a831d05ca054416d824d05760afc15e84b70136241c22487210e5a1c6c24c8b8d09822e820a8c27704de0c54006808302a10c8e38285890e010b563a28c110fe50546171800d003e05420f4c3e705150666006801f01760e9c061413785c62c0203fc327062a04dc24685cd00fe0b9c0cc82d503d224342d041e983d20b6216ac5cd00fe091c16d41e9864e0c542498293064a30242a44199864e0c5424985cd00fe0b8c006801f04ee09bc16c81ad02a302ec53441378b9a06640b6807f026e1cec5f785cd08da1e240cc807f05c607a4380873d03b604cc39089f713f205420f4c1e903c61bbc6aa868e82a327243ea41378b9a06640b6807f064e0ba418e82e509120a7c5aa813704f20c8c3ea84b718dd04de03f85cd053e2d540cc816d091211c401482e9063a0b9422a815108921f7415d87d51932096c16a81370fae1f342be87d0826f04dc27d84150c96168c11346cb8a120e1a16ac73d0e8215f43a44151833205b424485cd053e1e2403f82e905c6003400f82e5057e14dc5db8c9905aa054413b873501821b640f187cd0d961cf236cc00d003e030417187170e161b2e09b8b0c8b9b1e2436c819902da00a4171897f0dea17345bf851d0ee621e40f184bf139212243888ca51431173628d897f0dea06a43c486d9033201fc3b981e30e22243c4e486cb048e09242e6490f8db21dcc4bf86f503521e240cc816d00520c9c18a82e3001a0054172877b091a163c3ad8767113e0eac5ab806f02e2295237ac7890db2066437a81e90ee51cee010800d0e751bc63788133026a1ce244fc77b005221e43b9844b0b1e1dbc3b382fd073e1d8a3c4c2e300fe2d8a36cc2e300fe1b645b146e3913e1e4236cc2cf00511b2e17186cb139228344de817113f11b2e50589bb02e227da0a8c021001a109c0a84221863a1fd20ccc07f00520c740cc86cb173a088436c83a50fe91b6636c84ff0a36085c4e485ed0a6e1b8c37585850dbd1b8e3c48bb28db3146c371852f09fe0b8c18e86d9089e2ecc4878a0f0bda14dc2638b95171612fc3f7878b0fb6161c17e87bd073e1eb2487c161139206a412381930b9b17340e746e385c60b9450a89c90dc51b6628d800d003e2e4c36c83ab0182243a5c9c59b0dbd243e1718b2513da2722110cb9d044200a45c9890e975f09b46154b9d84421b4401482e3063a0b943b98b9311561dfc22785830eb6131c3b7876709320e7c5ce82fd0ec52e4e365819913a70b246708b088d9708840148c650d951b8e17182e517251b2e11080290dc61b420ccc2210052066436886cb0dc71b9c2c886de8d9700a403f822103321b44371851b0d960b8c27f86df0b0a07943758a0b13a51b8e36886e30b2e1b7a5bfc8ab0ee50666110802912fe2dfc3888c1b175e066260dc02918361cb428e8327063a272412381d50e4212d42cb844f0e49306e2c2872096ff25fc110802905c62dfc60d898b0a3633a260dc2e30a3a33a25bfc22100fe00a41718015063a33f45d789070136339c5bf87f30b3216043e18c1b0ff52dfe0148b7f0b1a15ec60d87f699cf00a43bd87770aea162c3bf8c1b0ecd319643c8baf864e0c54228848c920f2b846328b62844301fc1938325062a0b9c1108275175e241c16a8251048e0afc15c85490d81241e5d78ce7035a241a67ec327062a0c7425a844d0919339e193831509252ebe110827500fe2ebc16a82e3121a33a25d9c327062a11442484baf80fe09441238bb284432ebc3758ce700fe0b8c00a831d0dbe33f415d82bd0fba1b2c04d849d044133f603f82da975f339c5d7807f05c6147415f82d519d327f44e44ce7975e01fc5f7c245047a2ece4e482d8975f01fc01486e70dbe16242bb86e302ae1baa5bccbaf16f21b9a5d7c6df04ea1dca5bfc58d0b261efa5bcc5890dc52d561208bee95e70b8c53449ff8a3a274e29b85ec83330664388498d8e421c942c48728931722ac3f787e70b021dca4bfc2e316d5252e193832504f2340416b487990f21fac3f3858d0ee524fe49f87bf0f8616243de493f927e1fac2ca87f2927f163c2c587e6921f22ac3f785810fcd01fe006807f120d243617189fe80ff02a403f490785c62a5a455c8ab0b0a165c3fb48d191a216142c887fa91a31fbc2bd87ea91571dfc2be8776913f0174358487990f21dec2c4877690f3165c2c887f28fdb165c3df41fd84ea07f23d1c18b03611b062d0848c8cab0c7418a83628c0b058c224402980522a822fbcd2d039d00a65b880290bdf0cec58f42b384ea17da014c029062a30fc5b840298c022da42f782b305ca18145c3802916a91816529830f16fd00a60148a528c030c5418e80a906c517be18e8d108bb71e8c3af44f5862a003403e4169862a003400f80830232048c36087730526047c0b443d183d21bd21acc327062a068c4e942b385c62de208fc243023d08b62338203869a12da0fdc1fb0406243c2be890c84432e346328af28407160c2ca891883f7244c48b857f121506f613d822c83331ca42c68724831b0f0c1ac8d0c82eb0af415d8098818f13c429440b984f202e40638935057607ec16d40c781720f4443c8279018e23444c9815903c6)) (q (ReplayFast.packedGroup 6 0x84e236844f0f0e145c13e878b0caa02e43c883ab0d4a00a4228839f0b0a1e143c0875b019208240fe841505b61c4c39882ab02ba128410985f888db11b405c879088db11b43c7878b0caa0c9c006831d003e0eac01483a508f21e5c2c2875b04f210546aa80c1096e1c4c24e8b1c88f313fc18a89ff048e1a14584446d8a4611743c580290172165c2be87910eb61e5c28382bf13fe115611e844781d6076416d43b18f421e3c17687d0842f085c28584e8855f146c1d842ad855e0ab43ab41378e161d9c3bb85950ee5027609b809c888b02ec1c344398a1227fa20ac4150b81043615e80cf02190dee0618a5e86db0ba417382170ce908ee11d80b90ef5099605c82650ff504ce098813286b30ca41bd413787ea04da19fc5010b450c8e01386ae85fb13f42ac42b185ce26ca130c2610ab10a4628e8d5084db098462d426b8b0a26c212fc3530889031e13680c6846b0d2418441f989e20ac20dfc34d0fe905e61a984468173152c05c416984361aaa0acc2e1067d053e07a8a5e817302e40df8265047600a417482e5029e0afc0fc878f046a0b6c13a827716f21ab402e815919f61c920acc0b9037e00a4132814f057e0b6c137874104ee1ab411d827516f2096c3f381e302b205e40b485d0846b02e40fc87e70f1e00a40df807f064e0c54006801505ca08d41038323092611e45bd830f17ae293a11ac0b90d3907e60df802904ca02e40a782e905ca13b42c4823503f21b7c13585290ce2003c12f8cfb1319097e014869b040e0c8c27b8bfb0e7a0a443a741f9837e08d418a831d03f108d60148589037e099405c814f057e0b6c13b826f0d521cf45cb867302d32d24627414f8fee16243f74139819617f433e40b99a960e940df82790a36099403f80b912960b5c12382bf0bda140437741358de21b6c36681390d9102e66a583a5037e099403f8135046a02e437787a90e921144225839f07561bac3f187b70d6a097c17e4135837e09e4604807d037e352c13c8c090872146c03f81d901d60d641938315063a0d8c6aa820702d211541d2807f0042003400f814f026a09cc1d580bc826b0034010814f08da0db4176878b0dee1b4c23a8135151d0db638b86db0dfa0db439c446d8daa1c5437c836d0e6510e61d2807f08a2082434b869105da1a4a1c6c6350f310db612f84f6837f192c11d807f00521dcc2c78767074a0e7c1d5875f0ec61a8c3ad82ed06da03243b584510896227c368876f071a09a40ad862d0ca206fc21c84bf18a50996014855d04ca1524236429184de0ae414882d68a9315f42bb87f284cb157401482650a920e942e782350c021d1403f839f07561ecc3c886b105da09843e9845108961b9c17e87de846b0e9410b82348c0300a42bb8549074a173c03f873d073e0eac3d6878b0d52140c130845108961b7c3ed82fd80ba0bf440845cf8f4a15dc3ce45498a9215dc2bc87bc8a931fac2c187c2846b146c1938325001a007c1d585050bda152414880bd0469099611d80290ef615dc3b9423b805208ec2ae88d0847700a4166887904761fec01482e905ce1b64228850108961b9c5ff87df0c021fac13281ed02b61d5428b839f0756085415687b30d62032437085cf0dc605e236cc23b00fe00a43e986010f220bb41d287a4847700a430086d9074a08ec01485910e0a01fa11dc0290b220ba417384510a02112c1d588d10f3a1b7c35487db073e2ffc132851702b61eb43a7836d01920854156823b0c5e0e3417e878a8e0b140c3c546ef8f2e1f5c17687a88db300a416688788d1f0b2c5df463585da1ee2281c7cd05da1e7209bc6ef0d1d0276377876680ff1c6c03f8137001a007c31a407f80fe1b6404e4415801a007c1d58414813b00a428188d10a060274014877f0ef615e438287668a070274014872d0e421dec28187050ece163c3b9463598ae030a281c09d0e5a1c843bd813700fe0ba417182e70c6a0a945ff850307a61d7a396c13700fe13d2390c00d0e42007c09b872d0752030c38d472d8e42003400f80bb0e351c8601487050c0318042c885930f791c1609b8315001a007c1d583a5017a09cc11a8c3f15e506660cc8386826f00a404e813710f11bd6192801f01ea07a407841378e0a04dc03f86d985ba0c54171800d0e4104de09b800d003e030c284809d00fe00a42a981990a6e1bd436c8766826f01fc192831505c6003400f82dd14d2020c14c80f5026d1c6e1718b148e0b00a404e87770e0a01fc18a82e3001a0b9c16e871b0a120e1c0cc87218542020c54b471b80fe0b74014809d062a0b8c006801f0fce22ac5d6850b01861c6c534829901051c6e006801f01860b8c192801f01ea2c02382c7050f7d1bbe377859b0b0a1f22385c7050fda1ef2382c59b0b321f9a37ac6f50f9216043df46f58b32161c3fb46ef8fde161c3de46d98afe1dfa347c77f0b061dca325c879005104ce17482e3026604d43a287d30a1e10c22e6c2e905c61732300c7c30b361faa2e6c5010861168e17482e30862114464644f589fe2eb2236c7e70fde15d43f54455889612d220ac3a50179027604e82e30c022a5a0d3c2bb19a105a63428c9e82a30c5418e8a5680fb0c54006807d040e020a04ec2cd00fe00a419282e3001a007c16c815105360a4c14f80f5082a0b6c13c827504ee2de405d8a6909ea069c5a5809d0982) (q (ReplayFast.packedGroup 6 0xec62bb858f12d501f6642807d1a0a20c21c7c8191036205a1c6c6330c8a23521c3c2cb003d0e0e41d8575107d0db61c280be833726940cd89a30af6259a19fc82f106215f441a42c785960b1c25b432f9a0e2fe44ce858112c909ae2968d1717ee09ac2c4897a864f26142c48982851b1a04620828c864b015c16a431d8066317a18ac2cb16110c0e2a8874a85e7164c46240558cda01543ba817d0a5e33fa174c9bf01290b9e0d7848e84430c7c4c484b68227044c1f642078442081a172c44119450b8e16783fd12c9054e0d4822f02a50b5e26f84cf070d033e067848c804701ec058802285ab347c25a42d180f6107c0a842ad82ee155a155c0270f4e0bc2142c1a917c109be295845c84d31594062426785961f3a132c3750759098e18184b484773284329422186ae088211bc2d9042a20aa110c3c108de054210fc7ab04b1085e162853a842b0e0c5b042138af62122107c3bb02b108361ab8c130b69082e00485ca8413078c473420786ae30145f18150836b071c106820f05a206d2006c00d090d05960068164819b003406640b7801a02da0ebc00d0c210746006871c833300341f24189801a12aa0c2c00d0b5105de006853882a300341974023801a008a09ec1a90c4d04de17784f905e104d669d84c68267147c65f411b857e2c2206ac51104e208da067c2a11891032e065888d1136078c45240cb8196222c0f28890819707840f6889c8173046c437409d869e329a041c02705e501fe00680b100661e6c07887ab022a27cc06780d50eca04f405d407d8af61604425406f88c212f4204402993e61d6408a401f801a19646928232803304443c6401587d21962006c07f002a08ec6a5800d074a0062006c2cd002a007c15f800d00de01f41b682db005202e4384826f04ea0b545bc407d801a005416b406f801a005432a82090402081c04180b900de1fca006c015003e147405c815703b203ac0a88655040e1c2404182090dce04cc10087290f4a1ac4006826918a217445a48d090e8a14142f6807d026d020e32a8327062a081c249406f8dce1e943948709026613c41f8401f802a0992006c00d003e02f200ac019019613fc00a8bad026a0c9418a831d003e0d7c16e8c33082a0cfc07a8082802b13fc0658bad026a032c193800d002a0c741728029013a0eac1d2839f0426062422584510b9a12c40378131030a05dc36886a30ee61d8c3b7805d093229620bbc5150b0a0ab43a786a90f5a1f6c36f821502ed06163bf87570f6e1ad437587e3055a085428c817780ba099c064815b0bb205da065c655064e0c7411080190a3613fc01483a5033227fc4e48185048208fc13c827d0312112c24484b101962d8410580a503ad061600c8199030a088432a80190a3606644e484ff13fe0e9401483ab001a007c0c484510912109c5fe80c101962d840548a668197032c3b986df03ce1c02065c0cb0dd616143684199844200641d28029064e0c7411e8247049203ac0ec8ce105b62c240c484510896122425881d10c56066436f81eb0da104d610c853d026906660f381db0e2104d628d84ff0bd9020e0148019010602741d281888107006427f8315001a007c14f8083026a0dea0c4c2130bb6140c2c286ee830b007c192851b09fe0ba417384e90a7a03d44e482d900fa29e209bc327062a0c7452f85ff14cd04d6171800d05ce007c1d48444819707b41e84021830a10c200cc0190196195417482e3001a005418e802904ca141c4c580df004208240fe827505b60b6412882bd053e272404d8d53031610c2010c0cb0052262c06f8019005219544c58265064e0c74172821b00420b6410084b719e605a2010c50705d20b8c010800d053e0a744e48c0681bf08f412384468033037c0658315063a0d7c171800d05ce007c0148265131614240c48387074e006206fc3b10426032c377846d0a05032e06f80cb08ba195411d8135057e082416d4135847609d422e40cb8a3a0b8c1738537042e04d406585090331032e01480cb01be084c2818597076104d606582cd026e00a2065c51d0a6e085c06f8213026a032c39c82ed0e66098c10f802884c7142428e8537042e0b8c1738198842f0ba41738216843f1cf42ca8736826b037c1d8877708720afc22a40cb8a6e037c10980cb0872140c2ed82bf005216541c685610269062632a8327062a308424882dc826b195410f83b3184e2f5414f8209026a088a065c26309e603ac0ec8247047a084c01482db0195037e0c482ab0a6e091c18a831d0d2a0d7a065c2470a6e04dc1198bc707c60f5c35d8763019614a42f986710cf61d7c2ad8c01071e0e9c18780df0d45062614282d7031208ea034c0690e19062605c87f301720afc10f8327062a0db424981890d9e1a3c24e86c683130b8c26e8c8d0312061416d449d84c60c9c17483d707c61ecc06582230be604c43d2850d1aad0db605c8655057e081c5ea811f0dea1ac408c8d350d8d0b5e49f8028850b02e43a2823b04de0afc28e836d0a861d54298850f0fe61fac32a832705d20b94014849d176e263416b82db053608246ab86e7050a04c430185d313851276137865505b6082422d4479819e0ed2155c50713fd084e6a5878b04261e3c155879708db15f401442ab8f1611b4109878f0caa00a42cb875b041209d4604421384261e5c05c84790f21) (ReplayFast.packedGroup 6 0x6ac01440cf810e288402180cf14f20d3423383330e46054418f80e7005a301404283c7016204ec3b2874b0aae101424640cf810a29dc073802d069a119c602833300f602c46458151176a1d9405d813b063e1d2c20280cf0fc104de21d874a810f021c09b89b9148104de4dc8a4f0086021469889b90066130c6a9807f065206545238a49066a30fc5268a45081e294c1a684810cae2f143108532810f288453b8a9d00862a5405880e7005a0214645828902761d9405e837506fe2a6c07e89cd150e13a43e5825f0c1617a454c404994420764075804900870b84146804303fe119c1a68c05066627b45948a69068a319c07e80770b76054431d83b907f20f7c592855d035a12c43f0859d080a141c3a58b0080b30fe43b6404383fe338458c828d03fe119c1a68085010e0b1c021805916060d1401380fd182a319c2dc8619063616dc00d8471092e2e6c0ad8afd17b204da02cc30f1605010e0138467069a3014199807b02a20abc0218a6b164227bc618817100b22c3a021c46706660d340a883b90085021e1a2828d008207fc233834d1a16319c07e83f90776021c2dc85bb0712186431d83df0aba12c4219819f0e4e29aa146c28d05c333840ff428d851a287c0ff846706660d3403b8151136a301451b8a31035a0f1420d428d83fe119c1a683331a22299c52f85c30bfe054418f83c5138a119c1a68c0506660a3421d8303091901660d5805883ff07fc58a4155883a0554137c26f09d107fe0ff8b1a855f0c3c58b41ff85c217441ff8357004e31a43428335138a29ac187826301ca07fc30580db17ce0bbc5308375083a0aba172c45d05ca115a080c101095d176e6668685066a02b20ffc357061e0c8c0ff85ac85c32c642e883bb069a010c58b8c970e4d010e1a28027061e0b842d6860b17ea0bc40b6840d08ae10cc0218d3d0c35031618780c48bb30c3c41c45d79a16298a2e9c433033d10a6306842908a517462e88a328a670d1407e83f9077614cc32d426387fe0d3434283170632098a2e8c9b914c5098e0228341178a18543e386dd01f206dc1314569823e34821a9cd0b02f20cd403b8353087e1c9c6348c2d073e33fc69681cf003e0c822b0c3350d0914e62be8956826b0d3409a45118e96086407742e186820b8403a85fb08be1d4a269c4d319850c261a6833106be10fc18441ff86020ca40ff4325985a0c641a682c7887e0c94336429381560d9a146c467069a30142d041a5834a1fe2014c467066601ec1a68151078e0744058828d0051022e1a28bc50c42022c1ef81b70aba08b2014cc5d058e00a2134c8c11242078c4ae41b58ad20c641a6835d058e0c4a086c0b105360a4c05d810d18b9060e42981231145012602481b481cb11bc1344049830602ac1a68bcd18f22f24025804901ca0c6466a41b58156063c66381b50ef9140e1dd851089fb0d2c29c44938e9634ca210c1a3092501661e283c708421fa2011c07b00b2008a186c3c30d060c3219ec0ab17a2060c0178bd70ac231e2015c33d005504ce09985028403080427e454987f6152218fc329063d0cf6055833c850b0ccc14241c1848207022cec333167902d61e280b483af0ccc0eb41d18666074203fc07b00fd106e20d8a008a9312fc2ce450d85c214341dc85488b9f05dc2a94059819a01622e6c5a11401172e59984bb166d1706012804102e21d42184c3490612318c00286a08b6b03ac4e845a984d62dc22d1c92f117a07b448f457f81fa29fa2b2c6a709f22212015c0a906ce00ac0c78cd88ac30d9c0258559875605a22aac1bb1525152625e84610376011433f80890b72157430c8c1f07d915062a08a9a8a8f14bc0b440d9872e040406c4545977235122a0c55f154114e61e181508a63241402e88608a5b048c40044c3806601dc5f98bc3062e01fa222c05d11a510b62688c0c85a3151429641c7866e10b43b082d080ab31a41a989a7087e0d4c33680550022071c22284c306420ca4617452d8a8e0542291c3010c15124e2a784928a33088c4a14515845e06c21b6c2dd0512154a125c2e10a1908c6118836c830b092c12480590309140616f85010dfd144616f85011a711436280867e8a0b114c302845c8a0712d416386668a0316fc19543af875e34544b444fd9aaa0aec31444f99a6e15ac2a0815089ef21dc02e88ca89e7244c2c088fa865f341c19784f30b32161c4d644f3865e341c4bb857f12e513c61c9830489db26044a78585130d131e4aa898f0b02264a255c98f132615d44c844a792aa164c4c844238e9603ca1e8c59713050c7e18f8d1c84430ca411043b18b1e0f421d7c59107610a162138284838309240e0426189fa0982157c2af075d106e20d8422894300e405e449d89f6175a24cc4bf094d0cae03a832a8383094c0e0449184aa09440e78132890f113c16a413588ce04d2236c37f0e9911562ca8956888f260c4a785810aa9111614582c1064110e628e854109d20dc41b783b287070e0c41e43f187e210e42c88597109510e6418858910650fa62c783e8883f18cc2bc858b11c5105642288490aea211a204c9a1133e15ec4b24213905e084c423433f867e10242cb858510991026422858110910fc642388450b1a20ba1f4c5950b3625e21f2c9950b2a26421f1ca0307c6268c2cb896887c716442c7858912cd0f462cd858312f9))))) (q (q (q (ReplayFast.packedGroup 6 0x63e0c38a968297288455881b5004e063c2d6860b038e103422b816d02960c3c031414b8c16071c01b8ac3158a2a9425d814a831f00dc5e281bf061e0b7c01b818f153d071e0138165038e2a920c7cbc5036a01d4230818f0dfe12e40e18aa6837f2b0c37f8aa48297118430585e1037606fc0a5858103e9071e01b802702ca2b0c56286ff05f611ea0e1c08507fe02b41fe8836837f009c37f85bd0c4606fc177830f15122b120dfc6ff0b7a188c2db82250a020eec01382ed079a0f2c196847f03ce167c5658ac506960ffc28641b5808a2a720d5c3bb06920d1c2af849907ee10cc4e083da830f061c0d1c037153d061e6ad8186831f28b437f8b68831718c432b847b05ea1da20c3ca9b077600ec50f8cef0095011601b8ce1008a2a6a080c4bf193501161fc8a9f008a2a4c1dd83d7068e34e407e85bb0c7615041ef40598a460592022c037008a061c51581011576276c4ec833319c22b246338d3f008616dc1c4845f00362acc0d18421140201645414187808a00dc0b3c0ab18ee29c2080c045006e00ec5384059881a16840418375016901160228c8319c2150451080591535011654c8045015628840808ce1153504061a383bb18ce012c53185b90076186454b8043093e067a022ca99008a0d1c1b28a9b01fa04045504165861e0bc20adc0b1176a087a0aac351134e32ea0a5c04103760222087c3ff0696269c08780ad06c104ce08783170d0904ae644852f11b1043e1ff834b072a337c6678395061632ec3bc8ca882031dc432080e481d303f45c740238076008a072c3bb17750136055804d052501ee03d849280e7223c4668121117d013602683a100e503862b280d780ba237a011c02316ed0316055818f00e6338c14940b388c61194265408b806e2d9a043c037170101fe01b8a5080bf2e9c25f8ba880b30eec025c34501fa01646334037806e356c01140498f820e9422e4037804600ec024804b00be00dc17b866107e60dd42068195160a2bf45858aff0cba33d4583405f8076297a025cd0b14bd0126011803b1632021409d802300760d342eb8a63006e309417b866107e60dd41be840d032a01240258b6f13d6071a025ccf5163501260248c670b6e179c3b48b1e809328d432e8a3e808701d41a28d3d0229005e1a08045002d008e04280490046021c02540238092008c0258b6b16862d8c5b98043066a00cc6948c25187e02145258b530082319c0b885b90636017c06d807e8097008c54b40498046010c6988a968047008c67080230092012c04280879a56176a025c0490046012c02180850bb6039c0168ccd0d0a06d41ff820d138e021c0c5820b01c21af2043c0e7005a333434281b506320ffc10683570116090c12983970d7a121c1da404b810a010c01183c300920d5c1ff85db0d0a33341068101063206d40258087139e022e073802d0c121af429780e9196d021e01683c3016201ec1ab8d590de62ee410c81650265012e3428ccd036a0c6402180850bb60d5c1e183ff0202336c65980130096062c0168357039e06cc186814b030e04ca024c0431a62008c02481d901d6021c5408685199a06d418b83ff041a010c0598357018a0c3c07280cf011603e4206840f095e055453a40c598d229f2043c0230d0a33340da831718d20ffc106804903b203ac1ab810102fa0b94206808b010e2b02045c027061e098c639408780860ffc10681d901d633341ab8685062e04040da817d05ca00a42068c69004e021c178860b04c6350c562408798d201561878a988053141c1b640238086021c01180551a16119c199834d00ee05440428029021e0cec5ed82d9063e110419d8b6d067608540df83f508ce0ccc1a6807702a20ee402d8085068a03f4633808b114216ec2e3863b02560f7c02e855d111a17dc11640558046021c1a68467180a016c0428bcb015a076407581c300aa15fc06280cf157d0316042805b179602b41a28c670b72186453c81a30b3a04d4219819f14f901565e58333069a119c602807b02a20f141e3831f0b9a168421d820504dd008e02a80870086008c6988335185a0fd45b682dd042a0b640198075010a0d1407e8c670b7616fc2e4812b01b634a403f810f16de229c4528473022901fe01980b1027601fc3b28c13026e0c7a011c0430066016c04280c51a620cd46948c3f09220d4c0118b46818b010c019805b010a34c419a8d29187e12441a9802301fa033c5a2402380ee00cc0c280b1051201fc1e2831f088210ec0b384e900461d9202ac0c5010e016c0428055015a035c5638aa715960b6434c40d7810e319c2df834500b602140628055015a01d416e823705b2085469f8115061e20cc417838908e61c9c560405580aa2a6a067c30f0682009c3748117182a16e4206816d0c32174c22b405594f20d3463385bb0c7616e430c85bf01fa0d140ec80eb00ea01541dd83f9022a0f7c22f855d019e12c2062c0d714fe035c2bf808718ce16fc1a28075018a117c08ac2df0df5031663385bb0c760d141a68d3f07760fe41c483df0e4e15740628a9881af2a6c0218087010a035c63385bb0c7616e430c80fd068a0d341dd83f907be15742588433033e10fc54c40d782760ca437987ab022a320412b80d7046211b430640cf8866067c54c4087810e033c1a68043010a00a4688833b148500a619d8033063a) (ReplayFast.packedGroup 6 0x6ec0118037008a2ea402f82cf00c2296c37f85bd0b4e07cc0fa819502e22d6c01a8d2880c3005c02c81bb004601141ee8211032a2f7c5d14059962601641ff8b61008a2da41fe8037066a01dc04280331a522cfc04485d50162356408683eb05320a5c0cd83a3017501665b2802380b22da402c80450046029c1dd80170abe012c5234059806e02140e98017068e03f401187bb0b7618ec0728b710b7e06ec02280a707760f5c042805900c20cac2f78b8680c31adc2b4870e80b3005c1a380fd0f7616ec31d80e516e206ec0228335187e016438f84bd03d62e1c0d686ec80b3005c07e87bb0b7e0eec19583470b7618ec0728b8714a6005c5b8804506762c4409185c0804703f41eb8017006e011419a8085004606ec0208bf303a6203c4f98677199214b44144041984a0112011c045066a2fcc5894017806e005c5b38045006e008c0158a508047010402280590152005c01b8045004601ea02cc017006e2c8c02c803b1719008e0118017006e011419a8bf3164601840d08bed018901ee5938d3116c101860228d31006e201c0678b3080b3005c01b8045171e010c5918b61067632745c840418082005c045404186960674022402381fa005c01b8045166a34c40744017806e011419a80590156008c0208171002e03f45ae8c3f16d9005e02c8023008205bc0b8807b061e009c1a08037140e1f1c00b811700c216dc2dc85170ade100c06e801b0c32193c32982ef05fe18dc317837706f2104c1c580b30085008e01180d8808301ec1a080590082009c18782ab182a018c61880fb0b5e16b400d8bc50c2a0bbc36e819f05fe0ddc0dc8403047610d203dc037015601ec59a805900f601fc01b80451a7e2ce4598838906922c9c183800519e901ee03f8037008a021c03f810700f602ac5b680450066016401b8c670b7617245a680b101f101ee03f80ab006e011403d8ba706762db203dc37f070a011403f8059006e0cd469f8389020e2dbc5098a1117322d343b08349060a10f403d4107806e011419d8b84810f2eac19d8b7080ff00dc03f834901b2021c30781070c620dd43b48b88810f02ac0434107808a00cc1a48059006e34fc30783890b8e0c1c0088b8901f303f42f88cb081b300dc58e40c5806e2caa055c561008902261a584fd07860d6402683ec80ff00dc5be4059808a309403f404d878214fc0a8404581120164022803700ea02ac0628abb15722af455b834707fa157c1dd80fd07be18e431e81590cc62ad4337804d154503160558045007629bc01b803b14da29c41a38331007603f453980ad8316188407240ab80b20ffc04480851ab62abc53d80ad14d102260d180ab0112298c54d805901ce0ffc062802d008a00dc04280d901f2074c2aa8107186e30ea083c8eb024a215a07cc05901ce031401680450f46082c28a80ba81b30164073804500261a340d883ff00b2011401b808503a6155461d88eb07fa2a82056c0e70a4200b405880d9015a04ec2a240c580b200dc53c80d9139e0ffc05680e70a421ed401686090d7a09042a340ab811201640558cd3199a29b2056c1070ba9022602c8045006e02240b383d705d60314669833d16b213745378a730ad612ec2a68ad6811300dc54f80fd068a01140448aa91a7216ec31d80e5159d022607e83bb068a0b7c03a84610a06187c31c80e516d101660448059153502260da81a308c228840c383bb0086012c2af8abc80b30224510818703b216d40da804506960ffc342831700b214bc29580ad021e044c07c8a7d072a1a7c66781548227061c53d40ad80b214ac297808907fe1a142e283171442061c0ec85b5036a011401b8c6d015a044c07c8ac5097615341fe899f06da29aa089cabd097615341fe899f06da29a207cc347069601d4013830f060216b43058bf502ca0bbc0b6840d08ae10cc0cf80170c2e03e40ac8c19079a0f2c5d68984815b2aec5688ac3061e15341fe8a7106da261202cc08907fe1a142e28317069628840c381d90b6a00dc0568113022a052c46c8133081a2aec5618027061e01620a5c3ff020e085c60c4133806e061c04481d90b6a044c08a834b07fe1a1418b80ad0b8a05f446c8169081a090409980f907de0e442ea872b190d04ce1a38a21036a061c37485b7044a11ec55e80cf158904561a583ff0d0a0c5c05685c5072a1a7c0998bd307da041c2b688d909be1caa089c34b07fe1a1418b80ad010a045453e839502261a7a08ac10f07fe28840da8187150a29ec25d83fd061e2602087c037150502b61cb8479095d02260a58349036a00dc042810f1456288c23081bb097a045451483ff0c8e0e54056803f06c227d40444115830e289416f81b5006e28ac230834700ea0eec188861d0c76198c0d58a2c821f061c54b8041036a01d40ad81a3068e11840378115036a056c0d1806f13f6052c042810f14c9015e02b84430469056e0a581b5006e2a7c21984a5008201d41a3846102b6045655381150b7e155461e415b886608d402b800506922fc425289a70a020ee41dd89d514fe2db40ad8a6c829706d401b818f029610cc0df8a2b144e288c1a38461097a06ec25186650b7e19fa0dfc18f029610cc0da8037037e2b0c0378aa4837f063c0a5843306820c3c0cf86170c3616fc0e181bf0db9070e0da803700ea2aac5b481c3041e2a9a0dfc1bb0345)) (q (ReplayFast.packedGroup 6 0x16c4001409f80060f0c08282c501ee0752045c4ab011626642be8994811715dc2c4899680df0f8c1f4806f0b26162c4b9406f87d225d42cc89aa80c30ebc204403580060d6c06e853708de12da010c003069e02945e780208053027c00140218006029c0458017069e0294027806100de070401a8021021230a43358b4f0e5e09641d0839f188e34bc0be812b0052299c1698181050208ac65b402980522a7c55084bb0829022611480be8043000c0108245006a005c1a780a5009e01bc0e08363062e0c640448525039212dc008809903d203d2010c003002e0d3c052804f00c201bc0e082590a3e133426c851b1a5e086c0108452814f000c052834f020a32541ff818d0132150c0e48d188117000c052834f179e018454e408984b205f42a34035806a000a027c003009e03fc04a408580060ccc1e380ea80ff0a54077406f800602941a781c502060262030c9b70005010669684b30c4900de3d78003818a022401d801701b20cd46988037015201845b48003015a26e403a814b00fe0c3c35f806f187e0b7416c82151a36256201bc0d9008202240428017184a02ac698814b00ea0cd461f80a7006e022c35f80c8814f033c0444085811200ec0598125010a029a059c0d916dd02160448d3105b2036416e80170a9a000c09280b31372085403a814b010a2562092c4c10a9a022469882d901b20b741678974817302e40c18125024e21420a5c33502f20d344d3843f0e4e0d4c61684f105aa0e7c214413b84d60dac00f413783c2233a055c0ab018901ee1fa807b0fe902ae055800301b20102099c1e503c222d208ac2ed0f25043632f80ee8217091412a8193043503de07b8011189503f6120827502d103ae235807881cb04140c686810a75037e0bb8be480eb01d4510407980f20d3c0a84075822e01d206ec4ff0aa5021e1a780790e8e0cdc630842507020ab4173405f86660ac4360405983a2154409b8134806715b4085810c80570d3c03c8d2306ba13e200bc0170d0a005c6ad8ccd0066135419984e10aa600ac4fd833500bd00ce1998a048057076405280eb01c9005e00b834d0056021c03b80c51a22061401980dc8057037c05084e7002e01e41a6805909ca138426a824709b60874119802b01fa275c11681d7012214441e440fd89aa11c42e7805e805708f40ec824705b60284199835d13ae275401589dc81bf005c02c84e109aa2f2c5e48553066a281402fc23d03b2091c16d868713b9016600b834d09c2091c19c89fb01d6039405281c9179208cc65a4017848e13842b9823d01be005c02c805f0abe03f4072833903b20b3c16d810081bf045412384e10ae6037c504813301d627f2099c247047a076416782db0202276408bc34f01422f3a06fc115142e037c50e80eb143612fc167882f0142275208ac34f048e13842b9823d066200ec1b18bdd01420b6c4f8833913ba0b3c08089d881fb03ac06f82cf01f9021e3368727000a021c1ce83a1195e0372043c30901ca03ac0ec8324810b0c3c042407b810e0d3c03d408786960fdc1a7808682270b2400f410f988a0a3c161809a821b0b2404c41078086221205dc8df11b615d446e409d813a0362053c0bb1a62029a06cc0890676036203bc07700f20312067c03b019d03f625f8976804b12fc4aa4003820e043407e8003081a103c33080ce800705c40128197097a000c23e410d806e34c4044410781b20cd461f80c881fb309403a40fb86860eec2a6855f07b618e42f38225198a1da207cc5090b9d003639586cb0919001e199834d19c2001c0bb800d0b420c7c1b88cf681d3065c0bd4017802e2792072c01713c5037600b89e081b3005c56f40cf802e2b82064c01715b1031600b8a5c8177005c56a40b3802e2bc2056c01715f502ae00b8ae88153005c57a40a7802e2bb2045c01715c5022600b8ad2810f005c5724085802e2bba03fc01715ed01ee00b8aea80eb005c517406f802e2b6a030c01715f1017e00b89e880b3005c4f3404b92e2256c1768960808b004400280ba8087220c2ba88808083005c5734037802e2b7201ac0a506cd00ae16783fb09822592011c349134d005e022802301521c1c00b8041006a01140118d3101520cd45a08b32802f010401a8045004602a400b8037066a00ac4038b4100862e7c25d854d108e33ac16e4043808a008c05483351682010401a8d31002e172c51d85d9165d010601a8045004634c400b83bb0082012c2af8059167611840214059802e0eec020804b0abe00d402280231a62017c59d4041804601146988059006a017c0208a3c80bf008c02280fd1a62005c1a38335015a2c7a02cc0fd006a01140118d31002e0d1c03a8041077628f451c846105be187c31c80e5147d010e1dd8045004634c400b804b0086157c5964035808a0694011c059002e02140228037037600d4612805f0dfe16f42d38ce10046074c5b6833b00de12fc49782cf00c2047c0fa805d0b66219a037c035004633845c14061924612fc59b405f804600d46708a4c806b008c02280ab006a017c6128a4c80bf008c00b805916da011419a81f100be30fc5af405f80b2005c37f85b90c320c6c2de86230b4e16dc112806f03e212f40dd8023059e11ec54481f5080613bc0b985290ce219e4326855b0c7e10dc20b824b05fe0c8c1de80c9071500d6055801700b2) (q (ReplayFast.packedGroup 6 0x88c4b9400186ba049c1ae800101ea04dc048807303da253c08e88a080030284199835d02520244090800100862b3c0e38455129d010e000833302820d740948091024213d407a8b87059e13b42c1895a8003050418c833306ba04a404881210002113c27a81af01ea1304021400182da0d740948091024202e413d80f50146036c00085af00360d7405080310982010c55e89df13ba05e401382ef01a609920a0c35d0282050e0e18cdc82830284550404386660284021413184e2050402d41219302255409088a882530d7409481279302049c4aa412986ba0ccc0508129129e247c09889570b2a05140e2895903be23e4567847512a2050c055414586ba04a44a7803101420ccc09889570b2a247c0a28953089a25440ae88f903be11dc26284950cd1057609480a106660d744a7813112ae16541418411126d051624d815d01ea077c47c8283126e149c338864d18b210d44a88401028632b2098c91f089e254c07a849b03be23e4098895909ea256c2c1814518b211444a841458ca21a2415b853501f20a644a24131889e03d40ef88f912a602ac0988141028624dc4a884fb08ea177a094c35d066602840e48929025224b407a81eb11d2062c05581eb11d2166c098814102862474495825d09f612741138475097a17ac499864d028a13d4321893504720fe42b1418b81ea07ac47487b1015623a2094c35d039224a42cd8163089e24c40c58069025221920c5c18b03d623a40988141189a24720e4c1e501e9071e2cd83d0838b01bc0c541378b46071409b8954838b078c0f288be8387129c2cd858f12b1070643a805d119106fe462859311b906f6222887a8257013c04b82588163317414386f30652005c0588109035e1de421d823101e103b6430885d03da215203ac0d1008e028c095406d80da06f4035405b80b603b2035c06b00e901b6036807480e301c403a4191832201d20bfc17f00e9039e0738074805b00b403a40a3814601d2017c02f00e9011e0238074837731c40b4413383ba04ca07dc3f701f5016602c818c8053152c01440fd84f203f2078c51101e102be05880ae806700cc0d040e9869603a20dcc34b1925027e04f85dc834f048c0d341b5824631fa0d9c0d10fe906c609184b4835f048c25841ad81a20d8a035c04700d501b6023806c809b0d2c02641ab81d614ea0cdc2bf02b709d407f400b80162ed2057c011015e066a07ac0b301a900ce026803281d30f841f3815b0131033e3a5801880ef305c6238098807b00c407a403b81a2308a018c0b31542033c018807500ee05c401d80b3007a109420680e914dd01de01d80b308562982015c077070d000e0158002806700cc001411380ee044a03cc0790005043e087800281cb0394001405f80ee017a06fc07701bd013603b804c834b33b400141a380ee173a010c0210ced068603b84f8833f0084173419d84ce000a0cdc2e9000506660108214832f01dc103401f80ee007a034c02100d1047e010811e83270084601417582ea000a0c7c02117a9055e0108156819b01dc06640b780ee02da0c6c1d70005062e0108b688313344c00141878f9e000a0c2c0770331060e1aa80028303340c001417d8fb2000a0bdcc29000505e63cf800282ef1acc00140e381c6000a0b5c6e50005059e625800282b701dc0c441599782000a0aac42f0005054603b8176812f025c001414b8c0e000a095cbeb0005040e0818002824b1b14001409b8136000a047c08f0005048e1ad8002822f0084554410d80ee0542085c1cd000504260e58002820b008416c40ff80420b6a07cc021036503de01081ae81eb00845b140ed8042064a051c0a30005011e0238002813302640014095812a000a075c1050005023604680028123024400140938126000a06cc021154d03560108a928143028400140d1869e000a029c0530005033e059803b0193008453240c580422aaa059c117000502b6402882b00ba2052053c02101a10146001805102c20da2043c021048217d2024c07700060e1c0898098808301dc07c403d86621f041c0804106fa00f4330803b0dae000c1a7801706be0e9452f80210006042c229843b0c1a1d2c03c4041800600841a780410f820df41c08331007a00ec00b86d706be1a141d2802b00920354159810b08a6021c39f875d02c633e414c819304b62c7c00187c1069e0cc41af83a7074a029c05680b302462212059c581128222044d480a9129902b6438896d127225cc5d78c0f04d9029e053857d0b0a25bc439893b129202a61368c550569029e053897b12e221dc49e826d09de1692053c59702462222024c003069e0cc4024835e8083000c3e08331069e0d7c1d2845d00ee000c010833105f200141a780ad01361f041c0835f0b9e1a1401583a500820df4004803d0cc2005c36b82b30216114c0b18193014e02a42d440ad8006008419887c1069e0d7c1d2803d0dae117469686248153000c01080a90136040c05681b100420a9c63d82a8815b01dc16880ed080e13a2054c003004202440b5810c8083000c01087c106620be4002834f06d210641d2804101521162020c00300420cc417c800506d200f436b8040815700840d840a99a0616aa021c021155900c60018031008e0cc4051861317820e9c03540298aee010a010c029004229da00cc0190005029e1218794814b) (ReplayFast.packedGroup 6 0x130425f8093014a05540448b388127025c55c407180120d74342402b802a00a4026802b00ba022a015c029004209dc0048091020e00ac0f180f4805721a4435857510d900a6004809307ce0d740154015804209dc026801500520174038807987ca163c2c5898e80e3008413b802900ba26140108277005201744c18589004209dc014805d130100a6014887f10fa162443d40298052221c2ca88828053163c2c58880802b013401482bd002a008413b811f006201c4075828b04661e6c16b83b680e304441f583b480db09e4010406180c205fa026c00900e201b403c804d06ba112c02fc01701a20ffc1d2831f003e04340ce801100bd013603c80710132013405e80f5059e002405080a3002e146c22581b302860624017805d063223ec43881b10156052409f827f019a05e203cc04d013201c403680c100f20b8c07a407980120d7403c84a908ad030604c804d0012028c06083ab01ea0b3c02840c198ea01c205ec1bf11a502be0ce8015013501b604c804d02fe0eac00480a300da01dc2bd899301ae221204cc0710092069c024807104f200840c38011002e0c6404c404d80e2005c0268279009200840d381870632004404cc189074a017e194851b0a560e7c1b9404d81ea01c404c80170a3602bc3f8818d08ce112c0d7831f009a017a057c07102aa01c404c80af059e03443428137022601aa057c009014613040508097006213045ba409980120ccc00080f5098205540be80090146028404bc30f158101c6038833301320024038835d015e234c04b88dd02ae0bca057c00900e20d7405180af133e260402e887b07520f4c4cd40af80e202bc16780f4815f02bc4ba8279004222b2057c009014615e4057800100ba21c41d483cf12b902be13c81570042047445740ad8012028c01880f5098212fc5d08ba5061e0ff448140998012028407a807d898212fc56640718012034403e8189074a0eac0388201057a0ae404d80110012028405e8d4e80e3002405180d107fe0eac0d08070812f237c46e857911a501f60688049009e01f404b80618762018204bc04901a2013c03e817e812b00240508031156e157c55d407d81a2013c004804901460ffc1d5807181ea01b403880770af603844c940779106264402e88dc80e316440f6858511c901b600480a300a201ac27b8577038101ae4ac857712b501464aa887100ba2312027c01f009a15b2024c27901fd00ee0ac8d0f1202164448d403399820532016c467032e06bc20287e08013002401d802e8053107c1c64009816600a400483ab06cd002600480d1005202b40248ccd015e00cc0d6836706660e94016806b018100b6004802d01ea00cc62180e700a204c2024c029001200cc666851b002e0344057804900ee0ccc04b81930ef202ac25083a506cd00a60048033002e0344014851d199a02bc02480770666025c0c9877901f202ac1178be8805300cc014804f067d01ae01c80aa809f0a7c0824029801200b4019801701a20e0c03e8175020a021c0c880db0ef201ac1c74009812a002401880d1009e00a403b81930466137c16b83f101a2047c0908277076605541cd4029809e0024068807d0242036c13b838f00e20e0c02e880b00522032035c05d028a2032027c52f0a360254059801701a2297c0278077032604aa027c0d10166297c02780ad0a36002400b806b075601b4023807103020502036c0d10066071c0598a5f009e14bc056851b0012005c0368051026205dc12c82a505820262036c0f501a202b4004806b075601b2073c1c3038902b613c8120812b02cc04a40098166002404ac14b14bd00260e3803305320a7c05980d101ce06b418b83330376002419f8a5f01ba013c0798103012a014413e8702812b0d9c1d580f500db0b3c0564009802e03440238075012a01b4004814e838f02cc53341c5842620640f688328387084c2c88577106902f60088005017906ee26684d70aa5064e165810b0131039e61c8315013101ae0358835106615e4416406b80d6213c2c9884280d715ec2c38840805b039c016806a82b3157468785770b0a23fa074c8fd09e500ce019882701d220742c2882081d3034409080db01d100ce0688159006601220acc8210666056440e85970b22208c27a882482b303440cd812101d309dc3ff8813103e0174038403381a200cc07481588323091412880fe82ff05fc03085930b0e26ba0c5c30f157d05fe03089770af225d20bec03116e9057621e818282b711240dd843108ad051607a80db024209e414d829f0ffa2024401880b02e2332a0a0c17f03220962094c58910f9049e08f82011a92026a090c17501fd036e0ba815a81ab15341fb83bb05be0d0c6a0855f08c21f143f240d3847a091c07f408182a20372017c02f032a0cd40508080805f2a74069802f02aa2a62017c031152e03540c989cb139a00bc1878aa109820ff406d898107fe2a6a017c0d1008e028c03a802f00da025206dc0d302aa036c54c4115992229da06dc031152e009c2a683f907762a540c9830f07aa298c6788a7681a703540188a9705be351c54f80d315360eec1a180db00062a842a0854d0a921a2c2f382250c3e1da408a847a81b72a6c1fc8a9f06860eec06a8d4705be2a842a685490d16179c112861f0ed211ec176878281a7298c0be8a7680e7055456640439272)))) (q (q (ReplayFast.packedGroup 6 0x344014401f8062000c5ac803f007a007c06881a309fe010426980090436005c0238649075a0e6402b817100a6096446182bd004d00f600480a1007a031408b80d501b1007e004803100062d6406881a309fe1164020803f008a0284120844902f60e241db8277009a00f406283fd088e007c08b404d800603440d184ff118605c4023c009014200c45458a8f151a0354548403f81a2000c004835d0102117201bc03100063384009803f16b200dc0228241089214bc22c4025802e009201fc009014200fc67080aa808b10b4001403f80120d2c00d800319c200fc14e8295004235540d5809b0022001400480a10696000c0dc831700820dea01fcce1006e0ffc07a802f059e02b447d40298042009e6aa809a8037000c2ee8537003613442a9833308d206140d9401b8006075412685dd02ce014c224801319c20056018800316b213d422c40138006004c2ee81d502ce093411f805b008d004e00a827d0026006c07a8245047a000c2a78551004a00ac01384bf098e00a4187803b8012028401882cf19c2040455b4029801202841678ce102022afa013c00901422b0c00480a1006200ac55d82cf061e255429c895a804b0574647817a803f03ec06c401b8006004c004801504fa0284068827b04e20cbc1ae8041017e03240018009065e0d740688041017e0b3c00d84c1097e2ce200dc93912ba25cc4388cd704c1005601580130006002402d825304aa0924126815f02c6058406880a1002a006c017801f06ba060c056890b11f6161c48b401f8062000c5ac802b00b6093412480d104a6054406e8bbc8037034400185510036120c3b08bbd036633841d2839f016a006200dc33301a2106c08684e3077e033a00ac0ab09161214244854f0aa20434205874b09d20efc00c401384ea021c02d802a8007004c0018275010e0414015805b027a006c00a8003002609d41668021005607f40b580f502da02cc01781f701a200c42f185e50136089418d803f003e024c03180271571007e07a8d470e31006e00a8003002609d41668021005607f40b580f5033605b411680b3005e07dc01885e304060c84112845f089e022c38c8092802b000c0438105002609d4010802b00b607f40b580f50336130425f813d016600c45668321089e024c04540038006002405080a3006200ec0128013003e024c07a82cf0036113c1fe801519ba255402f806a804b000c00a80290025000e01d8009003e03d416780a1006200940018a970012028c050805480771a1c07a40258012028c00f80f5059e02840188093004a2b32014c7f108ce06cc22681af031a1fc41f0844d063d007e00a80d10026014c00f826b02aa06840b3804e803f113c0c14003802a002405180d10006004c00d827d08a2123c3f881a900b60934027806b12a9006e4aa89590b12255a00ac0090146004c1ae806f089e060c07a803101420004199809309820b8a001c0030012028453c40038012006c1ae801b000600a400a4003808a006c001801584d614ac00d8045001209ac1d2839f016a004c22784510a360134050801701a20054086876101f200bc01d4015865204b43a5400381a2000c00f85670029013600480a301a2004c026801f00c3093411f805a809b0024050801304d6114407b819f014e00ea022c3ff00370394030801300de005c145851d04fa113c0c483170632006c0bb80f2803709340b081b10ae10056145856b046603bc008819c802700240518015009a004c00d804511c2165c46e40458b1a164446d401b809a231c46485891189004e00a804d00de013400a826b0a3a002401480d1002e0d741ff813b0006044c145856701ea05cc0b780cb08ba116c254810d008a004c2d0837106de0b3c4b98963128e09a4289813903f1004e004804d002a09ac1ae80d107fe000c22d84a9021a10ec22e81130276067411f824f0142005c018851d0036143c21c8cb70e9613240a38012803703d400d804583c607b44928589124d006e07a8171059e010a009c013186a29e200ac045003600541ff8c18808b006c015804d00120afc0c7868506ba01c4022807500ee01741934077809a235c2c488d480eb04a443f4071809a01e403885950b1e238402e888680e3013403c80770b16236c02e8880808b06f44c0401b802a006c043804d00120804038401b8012011423381a7031e06344c4859d044206dc19987f1081a04140d4829b032a00540508031059a00ac0c880f500fa07bc2f1801b00ea29ec0588a6880fb05c453080b114e901d6013808302ca0dd405f815514d5011603a802b01ea011400480a100622adc56384c10a9a05540c58990808b01d401780f50012028403e8a9d009a13042a68045057e02ec015810502e224544d5829b0a31011600480a1023e021c0c8818f19560114531407d802a00ac00480a1020a00bc068809b030e06dc6aa818f00fa31f42f185e70ed20dd40448a6280fb00bc00480a1009a01f40558a8f02e222dc45c8589116901f600480a1006201340aa841d0126116c5db808a80eb03d400480a100fa0054015804d193e02ec00480870116017408382771aaa01c60b581688057028c00440158012024403a804d002a00a401580bb004209dc15e80090122047c08280d30322022c0388111012e08b4042845d01fa16841c9817a812f03d400480a10062) (ReplayFast.packedGroup 5 0xa6415080090142005c0028011045a06d4085801500b2297a00ac0170ef202fa008c18d0246000c0578c39095a07441488a5f197a102a002c0a10022001404680ef06f5003e0038009014202aa003c00f005e002405080130246000c0c687e108ce15446098007002a02bc0d88011011a10140788a76802b274c00140078026002405083330006063460985510a9e119c3f08017005a08b40da80590d72042c52f8779000d003e009800f002a007c01380290fc2119c22581ae8053004c013851b0012028400b802b0246000c26980450aa6068c01a860d0a7a00040478109035e0a8c07a812f089e09cc05b8040803f005400780170026000c29b85530fc2007c09a8c39089a03d4014803711f604cc476403783da0822014c8b511620794459401f8fc2063400185370a3a0efc2d04015801e002405080130006133c284850b09fe1544151801f004e0a2c0d280eb002204941ff8109095a02e40348014804f03a448089190b2e245a00fc12314be00a4087400f801202840098003053a003c52f801f0036142405f8277004e00a600880050185007e00480a1001e297c0c88003053a005c009818d0fc2119c2a781a7031e02fc1b785a08037064400b81230006134c2a981a30c1a14dc00c81a70091003e0c88003052a005c0098059008a003c27f806d0845003e0018013002e064414a81ab00b2046c0918019001e068a00cc00906ba07ea007c03100062d6414a81ab0236021c0c8829d002e13ac284801902ee096c13a8277001e246448888f319ca22ea007c01b001e217c47a80a91211003e17e85eb1692003c33982b510b6031c47b401b91de23c463582b48033000c14a81ab02360a74009807f0022061c013818f04b6006400d88590232224a00dc01b10be046444b401b85fa17ac00782b5112a046442d40199132046443140138012028c07a801f0032004c00d8009014200dc0148a9b0abe237a014c00901422a7a00fc009014212fc54f40198012028407a8171003212fc54840198026006c10d80190006153c2a8802501ea05c401b81b3059e007c02e802903b600f414f80870ab214c201ec00311f6014415083ab008500a607a82cf001200a4491897700a2024404a83a1114a0c3c1ec89628053002404380fd02d235541d58866803f00240018955053e03f44828d5503b624ba00cc0450062000c5ac80130036002410d80a1002e034401b803f003e115c65c803d09fe00a4000804708921b0c1298241049a0064020836d0991011e0018cb902f60e8c020c0ab005e03b402e88b31176161445a4029810e01b4024815b057605aa00fc013003600dc00f40278012)) (q (ReplayFast.packedGroup 4 0x2e07a80010006034416e833302a21cd460e8009014206640828031001625b44ae82ed00762aea005c0030002034416e833302a2155c27f8735183a00240508199020a00c425f8abb009615f44af4007800200241ff80050006034416e833302a2155c27f80a3033204144aa89570afa256c07a8b091872018409b400580020024050800301a20b74199815118161cd453c8a670072019a000c007000a02cc00180010aa6142408a80b314c5000607a80070012002c068800302a200041ae80a3006202cc17184c1097e01cc049400b800e011400181bb09a60014004829d053e0a54068801700160034007850701be0c5c1ae802f01e60c4c0fd801b08a20194093400f976205340fe809a801b000c14f829d000e001429b819b0065002e00b80d100060a7c14e8007008a06ec2698005004201b413a802f029a141c06f85530a6e0062003c0030a9e15440038005084e06a450084690666005c142809d0e86141428d83a507560e7c3ae8153016a297a003c0230049001600b80130006003c0c684670a9e1544609800506de13a4003843b0361001e0098003000e003c018818d000a0dbc1998467001a154460980170a9e13a40088489187212b4071840b02f20074005401188ce10ec0d740058026003c0c68c13000e000c244855108ce) (q (ReplayFast.packedGroup 1 0x416e807b000d001600280030002034416e833302a2307400480a101ee1f82003c001001202840018007013e29e2003c001033204140058007129d) (ReplayFast.packedGroup 0 0x2cc55080050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18964 : (runProg 6 (evenMask 217) (s18964,get4 s18964 0) p18964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h46 h52 h80 h85 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u13 := (R u46 (R u16 (R u14 Z675 14) 16) 46)
  have u10 := (R u46 (R u16 (R u14 Z684 14) 16) 46)
  have u6 := (R u46 (R u16 (R u14 Z686 14) 16) 46)
  have u30 := (R u46 (R u16 (R u14 Z687 14) 16) 46)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4737 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R (R Z6414 u21 21) u85 85),Z1235,Z1235⟩,Z2488,Z3591⟩,⟨⟨(R Z297 u78 78),(R Z5051 u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1446,(R (R Z6929 u6 6) u13 13),Z1446,Z1446⟩,(R Z2779 u38 38),Z3868⟩,⟨⟨Z763,Z5463,Z763,Z763⟩,⟨Z1788,(R (R Z7178 u10 10) u13 13),Z1788,Z1788⟩,(R u121 Z2974 121),(R Z4356 u120 120)⟩,⟨⟨Z1026,(R (R Z5770 u100 100) u120 120),Z1026,Z1026⟩,⟨(R u108 Z2157 108),(R (R Z7625 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3271,(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4809 u8 8) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1328 u10 10) u30 30),(R (R (R Z6718 u6 6) u21 21) u85 85),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,Z2574,Z3666⟩,⟨⟨(R u104 Z383 104),(R Z5258 u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1544,(R (R (R (R Z6970 u6 6) u21 21) u85 85) u128 128),Z1544,Z1544⟩,Z2824,Z4078⟩,⟨⟨(R u16 Z787 16),Z5533,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1896 101),(R Z7229 u10 10),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4408 u120 120)⟩,⟨⟨Z1135,(R Z5849 u120 120),Z1135,Z1135⟩,⟨(R u108 Z2256 108),Z7766,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3331,Z4612⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4887 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1380 91),(R (R (R Z6766 u13 13) u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u116 Z2627 116),Z3757⟩,⟨⟨Z509,Z5364,Z509,Z509⟩,⟨(R u91 Z1590 91),(R Z7006 u6 6),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2874,(R Z4240 u120 120)⟩,⟨⟨Z920,(R Z5647 u120 120),Z920,Z920⟩,⟨(R u37 Z1971 37),(R (R (R (R Z7321 u13 13) u21 21) u30 30) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3143 121),Z4460⟩,⟨⟨Z1180,(R Z6026 u128 128),Z1180,Z1180⟩,(R u101 Z2316 101),Z3432,Z4666⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4962 u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1397 27),(R (R Z6903 u6 6) u10 10),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u37 Z2703 37),Z3823⟩,⟨⟨Z593,Z5415,Z593,Z593⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7097 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2941 121),Z4302⟩,⟨⟨(R u91 Z967 91),Z5724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R Z2059 u100 100) 104),(R (R (R Z7567 u21 21) u30 30) u85 85),(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,Z3233,Z4522⟩,⟨⟨Z1206,(R Z6102 u10 10),Z1206,Z1206⟩,Z2411,Z3545,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4748 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1244,(R (R (R Z6446 u21 21) u85 85) u128 128),Z1244,Z1244⟩,(R u121 Z2529 121),Z3620⟩,⟨⟨(R Z323 u8 8),Z5055,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1483,(R (R Z6948 u6 6) u30 30),Z1483,Z1483⟩,Z2797,Z3884⟩,⟨⟨Z768,Z5475,Z768,Z768⟩,⟨(R Z1814 u100 100),(R (R Z7186 u10 10) u13 13),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2978 121),Z4364⟩,⟨⟨(R u116 Z1030 116),(R (R Z5775 u100 100) u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2170,(R (R (R Z7632 u21 21) u85 85) u128 128),Z2170,Z2170⟩,Z3275,(R (R Z4574 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4815 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1345,(R Z6726 u6 6),Z1345,Z1345⟩,(R u116 Z2582 116),Z3713⟩,⟨⟨(R u104 Z395 104),(R (R Z5273 u100 100) u120 120),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1551 u78 78),(R Z6979 u6 6),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2843,(R Z4108 u120 120)⟩,⟨⟨(R u16 Z796 16),(R Z5544 u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1901 101),(R Z7252 u10 10),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3076 u44 44) u52 52),Z4416⟩,⟨⟨Z1139,(R Z5857 u120 120),Z1139,Z1139⟩,⟨(R u108 Z2265 108),(R Z7847 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3339,Z4620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4900 u8 8) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z6807 u21 21) u30 30) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2646,Z3780⟩,⟨⟨(R u27 Z522 27),Z5371,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1597 91),(R Z7029 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2917 57),Z4256⟩,⟨⟨Z928,Z5660,Z928,Z928⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R (R Z7329 u13 13) u21 21) u85 85),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z3155,Z4468⟩,⟨⟨Z1184,(R Z6046 u6 6),Z1184,Z1184⟩,(R Z2325 u110 110),Z3472,Z4672⟩⟩,⟨⟨⟨Z184,Z4976,Z184,Z184⟩,⟨(R u27 Z1402 27),(R (R Z6907 u6 6) u10 10),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u101 Z2732 101),Z3828⟩,⟨⟨(R u108 Z607 108),(R Z5421 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7105 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2945 121),Z4310⟩,⟨⟨(R u91 Z979 91),Z5736,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R (R Z7577 u21 21) u85 85) u128 128),(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,Z3257,Z4530⟩,⟨⟨Z1214,(R Z6166 u128 128),Z1214,Z1214⟩,Z2424,Z3551,(R Z4714 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4774 u8 8) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1253 u120 120),(R Z6526 u30 30),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R Z2562 u52 52),Z3639⟩,⟨⟨Z334,(R Z5204 u120 120),Z334,Z334⟩,⟨Z1527,(R Z6957 u6 6),Z1527,Z1527⟩,(R Z2802 u120 120),(R (R Z4012 u8 8) u100 100)⟩,⟨⟨(R Z773 u80 80),Z5498,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7214 u10 10) u128 128),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2982 121),Z4380⟩,⟨⟨(R u116 Z1035 116),(R (R Z5784 u100 100) u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2197 108),Z7685,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3279,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4856 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1352,(R (R Z6748 u10 10) u13 13),Z1352,Z1352⟩,Z2592,Z3742⟩,⟨⟨(R u65 Z437 65),Z5313,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1564 27),(R (R Z6989 u6 6) u30 30),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2853 u120 120),Z4116⟩,⟨⟨Z883,(R Z5548 u100 100),Z883,Z883⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z7263 u10 10),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,Z3105,(R Z4432 u100 100)⟩,⟨⟨(R Z1144 u85 85),Z5872,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u108 Z2272 108),Z3353,Z4642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4926,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1389 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 Z2688 116),Z3789⟩,⟨⟨(R u91 Z546 91),(R Z5381 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1634,(R (R Z7036 u6 6) u128 128),Z1634,Z1634⟩,(R u121 Z2932 121),Z4272⟩,⟨⟨Z933,(R Z5711 u100 100),Z933,Z933⟩,⟨(R u101 Z1995 101),(R Z7359 u13 13),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3202,Z4502⟩,⟨⟨(R Z1196 u85 85),(R Z6062 u6 6),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u46 (R u14 Z2342 14) 46),Z3509,Z4684⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z5008 u120 120),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u91 Z1422 91),(R (R Z6915 u6 6) u10 10),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2753,Z3858⟩,⟨⟨(R Z666 u78 78),Z5440,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1735 u38 38),Z7116,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2949 57),Z4320⟩,⟨⟨Z1001,Z5742,Z1001,Z1001⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7587 u21 21) u30 30) u85 85) u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3262 u128 128),(R Z4538 u120 120)⟩,⟨⟨(R Z1224 u8 8),(R Z6214 u10 10),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2432,Z3569,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4797 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6562,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2567 u52 52),Z3645⟩,⟨⟨Z350,Z5221,Z350,Z350⟩,⟨Z1535,(R (R (R Z6962 u6 6) u21 21) u85 85),Z1535,Z1535⟩,Z2811,(R (R Z4034 u8 8) u120 120)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z5507,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u101 Z1892 101),(R (R (R Z7222 u10 10) u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4402⟩,⟨⟨(R (R (R Z1119 u6 6) u21 21) u30 30),(R Z5788 u100 100),(R (R (R Z1119 u6 6) u21 21) u30 30),(R (R (R Z1119 u6 6) u21 21) u30 30)⟩,⟨(R u108 Z2205 108),(R Z7703 u30 30),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3283,Z4596⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1371 27),(R Z6754 u10 10),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2619 u52 52),Z3752⟩,⟨⟨Z499,Z5325,Z499,Z499⟩,⟨(R u91 Z1580 91),(R Z6998 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2857 u120 120),Z4210⟩,⟨⟨Z901,(R Z5604 u120 120),Z901,Z901⟩,⟨(R u101 Z1938 101),(R Z7290 u10 10),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z3136 121),Z4448⟩,⟨⟨Z1154,(R (R Z5978 u21 21) u85 85),Z1154,Z1154⟩,Z2276,Z3385,Z4652⟩⟩,⟨⟨⟨Z139,Z4953,Z139,Z139⟩,⟨(R u91 Z1393 91),Z6854,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 (R Z2697 u100 100) 116),Z3811⟩,⟨⟨Z560,Z5402,Z560,Z560⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7082 u21 21) u85 85),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u121 Z2936 121),Z4288⟩,⟨⟨(R u27 Z941 27),(R Z5715 u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1999 101),Z7534,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z3208 u110 110) u128 128),(R Z4514 u100 100)⟩,⟨⟨Z1201,(R Z6094 u6 6),Z1201,Z1201⟩,Z2401,Z3536,(R Z4694 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5020 u100 100),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1427 91),(R (R (R Z6921 u6 6) u13 13) u30 30),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2768,Z3862⟩,⟨⟨Z724,(R Z5454 u100 100),Z724,Z724⟩,⟨(R Z1761 u100 100),(R Z7171 u128 128),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2954 57),Z4336⟩,⟨⟨(R Z1014 u52 52),Z5750,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u46 Z2134 46),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3267,Z4546⟩,⟨⟨Z1228,Z6364,Z1228,Z1228⟩,(R u46 (R u16 Z2439 16) 46),Z3577,Z4730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4738 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1238,(R (R Z6430 u21 21) u85 85),Z1238,Z1238⟩,(R u57 Z2490 57),Z3593⟩,⟨⟨(R Z298 u78 78),(R Z5052 u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1468 u13 13) u21 21) u30 30),(R (R Z6930 u6 6) u13 13),(R (R (R Z1468 u13 13) u21 21) u30 30),(R (R (R Z1468 u13 13) u21 21) u30 30)⟩,Z2784,Z3875⟩,⟨⟨Z764,(R Z5466 u100 100),Z764,Z764⟩,⟨Z1791,(R (R Z7179 u10 10) u13 13),Z1791,Z1791⟩,(R u121 Z2975 121),Z4358⟩,⟨⟨Z1027,(R Z5771 u100 100),Z1027,Z1027⟩,⟨(R u108 Z2158 108),(R (R (R Z7626 u21 21) u85 85) u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3272,(R Z4561 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4810 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1329 u30 30),(R Z6719 u6 6),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u116 Z2578 116),Z3668⟩,⟨⟨(R u104 Z386 104),Z5261,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1547 u78 78),(R Z6972 u6 6),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2829,Z4080⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z5538 u120 120),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u101 Z1897 101),(R Z7236 u10 10),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3052,Z4410⟩,⟨⟨Z1136,Z5850,Z1136,Z1136⟩,⟨(R u108 Z2259 108),Z7788,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3333,Z4614⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4888 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1381 91),(R (R Z6768 u13 13) u30 30),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u116 Z2630 116),Z3763⟩,⟨⟨(R Z510 u78 78),Z5366,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1591 91),(R Z7007 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2882 u40 40) u52 52),Z4242⟩,⟨⟨Z922,(R Z5648 u120 120),Z922,Z922⟩,⟨(R u37 Z1972 37),(R (R (R Z7322 u13 13) u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3144 121),Z4462⟩,⟨⟨Z1181,(R Z6030 u6 6),Z1181,Z1181⟩,(R u101 Z2317 101),Z3436,Z4668⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4965,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1398 27),(R (R (R (R Z6904 u6 6) u10 10) u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2706 37),Z3824⟩,⟨⟨(R u108 Z595 108),Z5416,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7098 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2942 121),Z4304⟩,⟨⟨(R u91 Z971 91),(R Z5728 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R Z7568 u21 21) u85 85),(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,Z3236,Z4524⟩,⟨⟨Z1208,Z6130,Z1208,Z1208⟩,Z2414,Z3546,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4749 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1249 u120 120),Z6454,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2537,Z3632⟩,⟨⟨(R Z324 u8 8),Z5194,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1494 u85 85),(R Z6949 u6 6),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2799,Z3888⟩,⟨⟨Z770,(R Z5490 u120 120),Z770,Z770⟩,⟨(R Z1815 u100 100),(R (R (R Z7187 u10 10) u13 13) u128 128),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2979 121),Z4372⟩,⟨⟨(R u116 Z1031 116),(R Z5778 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z2193 u44 44),(R Z7633 u30 30),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3276,(R (R Z4576 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4849 u8 8) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1346,(R Z6729 u6 6),Z1346,Z1346⟩,(R u116 Z2583 116),Z3716⟩,⟨⟨(R u104 Z398 104),(R Z5276 u100 100),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1553,(R Z6980 u6 6),Z1553,Z1553⟩,Z2847,Z4110⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5545 u100 100),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 Z1902 101),(R Z7255 u10 10),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u116 (R u108 Z3092 108) 116),Z4418⟩,⟨⟨Z1140,(R Z5869 u120 120),Z1140,Z1140⟩,⟨(R u108 Z2268 108),(R Z7852 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3341,(R Z4634 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4901 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1385 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u116 Z2675 116),Z3783⟩,⟨⟨(R u27 Z531 27),Z5372,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1598 91),(R (R Z7030 u6 6) u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2929 57),Z4260⟩,⟨⟨Z930,(R Z5671 u100 100),Z930,Z930⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z7333 u13 13),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z3158,Z4470⟩,⟨⟨Z1193,(R (R (R Z6050 u6 6) u21 21) u85 85),Z1193,Z1193⟩,(R u46 Z2330 46),Z3491,(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4977,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z1403 27),(R (R Z6908 u6 6) u10 10),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2734 101),Z3830⟩,⟨⟨(R Z612 u80 80),Z5424,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1712,(R (R (R Z7106 u21 21) u85 85) u128 128),Z1712,Z1712⟩,Z2946,Z4312⟩,⟨⟨(R u91 Z980 91),Z5737,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2064,(R (R (R Z7578 u21 21) u30 30) u85 85),Z2064,Z2064⟩,(R Z3258 u128 128),Z4532⟩,⟨⟨Z1216,(R (R Z6192 u10 10) u30 30),Z1216,Z1216⟩,Z2427,Z3563,(R Z4716 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4784 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6528 u30 30),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2563 u52 52),Z3641⟩,⟨⟨Z335,Z5209,Z335,Z335⟩,⟨Z1528,(R (R (R Z6959 u6 6) u21 21) u85 85),Z1528,Z1528⟩,(R Z2803 u120 120),(R Z4016 u8 8)⟩,⟨⟨(R Z774 u80 80),(R Z5503 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1889 101),(R (R (R Z7215 u10 10) u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4384 u100 100)⟩,⟨⟨Z1036,(R (R Z5785 u100 100) u120 120),Z1036,Z1036⟩,⟨(R u108 Z2198 108),(R Z7688 u30 30),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3280,(R Z4585 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4857 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,(R (R (R Z6751 u10 10) u21 21) u85 85),Z1355,Z1355⟩,Z2594,Z3743⟩,⟨⟨(R u65 Z441 65),Z5316,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1565 27),(R (R Z6990 u6 6) u30 30),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2854 u120 120),Z4118⟩,⟨⟨Z894,(R Z5549 u100 100),Z894,Z894⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z7284 u10 10),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u57 Z3112 57),Z4436⟩,⟨⟨(R Z1145 u85 85),(R Z5954 u6 6),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u108 (R Z2273 u100 100) 108),Z3359,Z4644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4930,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1390 91),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R u116 (R Z2694 u100 100) 116) u120 120),Z3791⟩,⟨⟨(R u91 Z548 91),(R Z5399 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1643,(R (R (R Z7040 u10 10) u21 21) u85 85),Z1643,Z1643⟩,(R u121 Z2933 121),(R Z4276 u100 100)⟩,⟨⟨Z934,(R Z5712 u100 100),Z934,Z934⟩,⟨(R u101 Z1996 101),(R (R Z7491 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z3205 u110 110) u128 128),Z4506⟩,⟨⟨(R Z1197 u85 85),(R Z6066 u6 6),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u46 (R u14 Z2348 14) 46),Z3510,Z4688⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5009,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u91 Z1424 91),(R (R (R Z6916 u6 6) u10 10) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2755,Z3859⟩,⟨⟨(R Z668 u78 78),Z5442,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1737 u38 38),Z7135,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2950 57),Z4326⟩,⟨⟨Z1006,(R Z5747 u120 120),Z1006,Z1006⟩,⟨Z2112,(R (R Z7592 u21 21) u85 85),Z2112,Z2112⟩,Z3263,(R Z4540 u120 120)⟩,⟨⟨(R Z1225 u8 8),(R Z6222 u10 10),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2434,Z3570,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4798 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6682,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u116 Z2568 116),Z3651⟩,⟨⟨Z352,Z5224,Z352,Z352⟩,⟨Z1537,(R (R (R Z6966 u6 6) u21 21) u85 85),Z1537,Z1537⟩,Z2813,(R (R Z4036 u8 8) u120 120)⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z5508,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u101 Z1893 101),(R (R (R Z7224 u10 10) u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4404⟩,⟨⟨Z1132,(R Z5798 u120 120),Z1132,Z1132⟩,⟨Z2222,Z7736,Z2222,Z2222⟩,Z3284,(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4865 u8 8) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1377 27),(R Z6759 u10 10),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u116 Z2621 116),Z3754⟩,⟨⟨(R Z506 u78 78),Z5326,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1584 91),(R Z6999 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2861,Z4212⟩,⟨⟨Z906,Z5605,Z906,Z906⟩,⟨(R u101 Z1941 101),(R (R Z7291 u10 10) u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z3137 121),(R Z4454 u120 120)⟩,⟨⟨Z1158,Z5990,Z1158,Z1158⟩,(R u46 (R u37 Z2278 37) 46),Z3386,(R Z4658 u120 120)⟩⟩,⟨⟨⟨Z141,Z4954,Z141,Z141⟩,⟨Z1394,Z6875,Z1394,Z1394⟩,(R (R u116 (R Z2698 u100 100) 116) u120 120),Z3813⟩,⟨⟨Z565,(R Z5412 u120 120),Z565,Z565⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7094 u128 128),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u121 Z2938 121),Z4292⟩,⟨⟨(R u27 Z945 27),(R Z5716 u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z2000 101),Z7558,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z3210 u110 110) u128 128),(R Z4516 u100 100)⟩,⟨⟨Z1202,(R Z6096 u6 6),Z1202,Z1202⟩,Z2403,Z3538,(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5038 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1428 91),(R (R Z6922 u6 6) u13 13),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2774 u38 38),Z3863⟩,⟨⟨(R u16 Z729 16),(R Z5460 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1763,(R Z7172 u128 128),Z1763,Z1763⟩,(R u57 Z2955 57),Z4342⟩,⟨⟨(R u116 Z1019 116),Z5751,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z7602 u21 21) u85 85),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z3268,Z4548⟩,⟨⟨Z1229,(R (R Z6402 u21 21) u85 85),Z1229,Z1229⟩,(R u16 Z2445 16),Z3578,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4740 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1239,(R (R Z6438 u21 21) u85 85),Z1239,Z1239⟩,(R u121 Z2516 121),Z3594⟩,⟨⟨Z300,(R Z5053 u120 120),Z300,Z300⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R (R Z6931 u6 6) u13 13) u128 128),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,Z2788,Z3880⟩,⟨⟨Z765,(R (R Z5469 u100 100) u120 120),Z765,Z765⟩,⟨(R Z1812 u100 100),(R (R Z7183 u10 10) u13 13),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u121 Z2976 121),Z4360⟩,⟨⟨(R u116 Z1028 116),(R Z5772 u100 100),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u108 Z2159 108),(R (R Z7630 u21 21) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3273,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4811 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z6721 u6 6),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,(R u116 Z2579 116),Z3670⟩,⟨⟨(R u104 Z389 104),(R Z5264 u120 120),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1549 u78 78),(R Z6973 u6 6),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2830,(R Z4084 u100 100)⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z5539,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u101 Z1898 101),(R (R Z7238 u10 10) u30 30),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z3073 u44 44) u52 52),Z4412⟩,⟨⟨Z1137,Z5851,Z1137,Z1137⟩,⟨(R u108 Z2261 108),Z7794,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3335,Z4616⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4898 u8 8) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1382 91),(R (R Z6793 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2632,Z3775⟩,⟨⟨(R Z511 u78 78),(R Z5369 u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1592 91),(R (R Z7008 u6 6) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2885 u40 40) u52 52),Z4246⟩,⟨⟨Z924,(R Z5653 u100 100),Z924,Z924⟩,⟨(R u37 Z1973 37),(R (R (R Z7323 u13 13) u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3149 121),Z4464⟩,⟨⟨Z1182,(R (R Z6034 u6 6) u10 10),Z1182,Z1182⟩,(R u101 Z2320 101),Z3437,Z4669⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4969 u100 100),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1399 27),(R (R Z6905 u6 6) u10 10),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u37 Z2708 37),Z3825⟩,⟨⟨Z605,Z5417,Z605,Z605⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7102 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2943 121),Z4306⟩,⟨⟨(R u91 Z973 91),(R Z5734 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u104 Z2061 104) u120 120),(R (R Z7573 u21 21) u85 85),(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,Z3251,Z4526⟩,⟨⟨Z1210,Z6150,Z1210,Z1210⟩,Z2416,Z3547,(R Z4710 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4750 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1250 u120 120),Z6456,(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z2541,Z3633⟩,⟨⟨Z331,Z5197,Z331,Z331⟩,⟨(R Z1495 u85 85),(R Z6954 u6 6),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2800 u120 120),Z3891⟩,⟨⟨(R Z771 u80 80),Z5491,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1817,(R Z7205 u10 10),Z1817,Z1817⟩,(R u121 Z2980 121),Z4378⟩,⟨⟨(R u116 Z1033 116),(R Z5782 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z2194 u44 44),Z7650,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3277,(R Z4578 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4852 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1347,(R (R Z6730 u6 6) u128 128),Z1347,Z1347⟩,Z2584,Z3721⟩,⟨⟨(R Z400 u80 80),(R Z5308 u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u27 Z1554 27),(R (R Z6981 u6 6) u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2850,Z4112⟩,⟨⟨(R u65 Z866 65),(R Z5546 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1903 101),(R (R Z7256 u10 10) u128 128),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u108 Z3094 108),Z4420⟩,⟨⟨Z1141,(R Z5870 u120 120),Z1141,Z1141⟩,(R u108 (R Z2270 u100 100) 108),Z3351,(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4902 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1387 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2677 116),Z3784⟩,⟨⟨(R u91 Z541 91),(R Z5375 u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1606,(R Z7034 u6 6),Z1606,Z1606⟩,(R u121 Z2930 121),Z4264⟩,⟨⟨Z931,(R Z5702 u120 120),Z931,Z931⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z7351 u13 13) u30 30),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u46 Z3172 46),(R Z4498 u120 120)⟩,⟨⟨Z1194,(R (R (R Z6052 u6 6) u21 21) u85 85),Z1194,Z1194⟩,(R u46 Z2335 46),Z3495,(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4978,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z1404 27),(R (R Z6912 u6 6) u10 10),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2738 101),Z3835⟩,⟨⟨Z660,(R Z5427 u120 120),Z660,Z660⟩,⟨Z1726,Z7108,Z1726,Z1726⟩,(R u57 Z2947 57),Z4315⟩,⟨⟨Z989,(R Z5739 u120 120),Z989,Z989⟩,⟨(R u57 Z2067 57),(R (R (R Z7583 u21 21) u30 30) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3259 u128 128),Z4534⟩,⟨⟨Z1219,(R Z6194 u10 10),Z1219,Z1219⟩,Z2429,Z3564,(R Z4718 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4788 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6534,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2564 u52 52),Z3642⟩,⟨⟨Z348,Z5210,Z348,Z348⟩,⟨Z1530,(R (R (R (R Z6960 u6 6) u21 21) u30 30) u85 85),Z1530,Z1530⟩,(R Z2805 u120 120),(R Z4022 u8 8)⟩,⟨⟨(R Z775 u80 80),(R Z5504 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1890 101),(R (R (R Z7217 u10 10) u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4388⟩,⟨⟨Z1095,(R Z5786 u100 100),Z1095,Z1095⟩,⟨(R u108 Z2201 108),(R Z7695 u30 30),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3281,(R Z4586 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4858 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1356,(R Z6752 u10 10),Z1356,Z1356⟩,(R Z2616 u52 52),Z3746⟩,⟨⟨(R u65 Z450 65),(R Z5323 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1566 27),(R Z6992 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2855 u120 120),Z4120⟩,⟨⟨Z896,(R Z5550 u100 100),Z896,Z896⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z7285 u10 10),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u57 Z3118 57),Z4442⟩,⟨⟨(R Z1146 u85 85),(R Z5962 u10 10),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u108 (R Z2274 u100 100) 108),Z3382,Z4646⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4937,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1391 91),Z6839,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R u116 Z2695 116) u120 120),Z3792⟩,⟨⟨(R u91 Z555 91),Z5400,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1654 u128 128),(R Z7043 u10 10),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2934 121),Z4280⟩,⟨⟨Z935,(R (R Z5713 u100 100) u120 120),Z935,Z935⟩,⟨(R u101 Z1997 101),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z3206 u128 128),Z4508⟩,⟨⟨(R Z1198 u85 85),(R Z6082 u6 6),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u46 (R Z2350 u38 38) 46),Z3512,Z4690⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5010,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1425 91),(R (R Z6918 u6 6) u13 13),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2764,Z3860⟩,⟨⟨(R Z669 u78 78),Z5445,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1759 u100 100),(R Z7136 u128 128),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2951 57),Z4328⟩,⟨⟨(R Z1011 u52 52),(R Z5748 u120 120),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z2117,(R (R Z7594 u21 21) u85 85),Z2117,Z2117⟩,Z3265,Z4542⟩,⟨⟨(R Z1226 u8 8),(R Z6224 u10 10),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2435,Z3572,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4802 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6686 u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u116 Z2571 116),Z3661⟩,⟨⟨Z380,(R Z5231 u120 120),Z380,Z380⟩,⟨Z1539,(R (R (R Z6968 u6 6) u21 21) u85 85),Z1539,Z1539⟩,Z2815,(R Z4040 u8 8)⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z5511 u100 100),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u101 Z1894 101),(R (R (R Z7225 u10 10) u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4406 u120 120)⟩,⟨⟨Z1133,(R Z5847 u120 120),Z1133,Z1133⟩,⟨(R u108 Z2250 108),Z7739,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3288,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4866 u8 8) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1378 91),(R Z6761 u10 10),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u116 Z2623 116),Z3755⟩,⟨⟨(R Z507 u78 78),(R Z5330 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1585 91),(R (R Z7000 u6 6) u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2863,Z4222⟩,⟨⟨Z914,Z5607,Z914,Z914⟩,⟨Z1958,(R (R Z7309 u13 13) u30 30),Z1958,Z1958⟩,(R u121 Z3138 121),(R Z4456 u120 120)⟩,⟨⟨(R Z1170 u21 21),Z5992,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u46 (R u37 Z2281 37) 46),Z3388,(R Z4660 u120 120)⟩⟩,⟨⟨⟨Z161,Z4955,Z161,Z161⟩,⟨(R u27 Z1395 27),(R (R (R Z6888 u6 6) u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R u116 (R Z2699 u100 100) 116) u120 120),Z3814⟩,⟨⟨(R u16 Z570 16),(R Z5413 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z7095 u21 21) u85 85),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u121 Z2939 121),(R Z4298 u120 120)⟩,⟨⟨(R u27 Z954 27),(R Z5721 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 Z2052 104),Z7559,(R u104 Z2052 104),(R u104 Z2052 104)⟩,Z3211,Z4518⟩,⟨⟨Z1203,(R (R Z6098 u6 6) u128 128),Z1203,Z1203⟩,Z2404,Z3539,Z4698⟩⟩,⟨⟨⟨(R Z295 u78 78),Z5039,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1429 91),(R (R Z6923 u6 6) u13 13),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2776 u38 38),Z3864⟩,⟨⟨(R u16 Z733 16),Z5461,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1773,(R (R Z7176 u10 10) u13 13),Z1773,Z1773⟩,(R u57 Z2956 57),Z4348⟩,⟨⟨(R u116 Z1022 116),Z5752,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z2145 108),(R (R Z7603 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3269,Z4550⟩,⟨⟨Z1232,(R (R Z6410 u21 21) u85 85),Z1232,Z1232⟩,(R u46 (R u16 Z2451 16) 46),Z3579,(R Z4735 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4741 u8 8) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1241,(R (R Z6441 u21 21) u85 85),Z1241,Z1241⟩,(R u121 Z2525 121),Z3613⟩,⟨⟨(R Z322 u8 8),Z5054,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1476,(R (R (R Z6946 u6 6) u21 21) u85 85),Z1476,Z1476⟩,Z2796,Z3881⟩,⟨⟨Z766,(R Z5472 u100 100),Z766,Z766⟩,⟨(R Z1813 u100 100),(R (R Z7185 u10 10) u13 13),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2977 121),Z4362⟩,⟨⟨Z1029,(R Z5773 u100 100),Z1029,Z1029⟩,⟨(R Z2168 u110 110),(R (R (R Z7631 u21 21) u85 85) u128 128),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3274,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4812 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1331 u10 10),(R Z6722 u6 6),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u116 Z2580 116),Z3708⟩,⟨⟨(R u104 Z392 104),Z5266,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1550 u78 78),(R Z6977 u6 6),(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2831,(R Z4106 u120 120)⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z5540,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u101 Z1899 101),(R (R Z7246 u10 10) u30 30),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z3074 u52 52),Z4414⟩,⟨⟨Z1138,Z5852,Z1138,Z1138⟩,⟨(R u108 Z2262 108),Z7846,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3337,Z4618⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4899 u8 8) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1383 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2639,Z3776⟩,⟨⟨(R u27 Z518 27),Z5370,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1596 91),(R Z7028 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2916 57),Z4248⟩,⟨⟨Z927,(R Z5659 u120 120),Z927,Z927⟩,⟨(R u37 Z1974 37),(R (R (R Z7327 u13 13) u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3150 121),Z4466⟩,⟨⟨Z1183,(R (R Z6038 u6 6) u13 13),Z1183,Z1183⟩,(R u101 Z2322 101),Z3469,Z4670⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4975 u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1400 27),(R (R (R Z6906 u6 6) u10 10) u30 30),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2729 101),Z3826⟩,⟨⟨(R u108 Z606 108),Z5420,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7104 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2944 121),Z4308⟩,⟨⟨(R u91 Z977 91),Z5735,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R Z7576 u21 21) u85 85),(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,Z3252,Z4528⟩,⟨⟨Z1212,Z6162,Z1212,Z1212⟩,Z2418,Z3550,(R Z4712 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4770 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1252 u120 120),(R Z6494 u30 30),(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2560,Z3637⟩,⟨⟨Z332,(R Z5198 u100 100),Z332,Z332⟩,⟨(R Z1499 u85 85),(R Z6956 u6 6),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2801 u120 120),(R Z3992 u8 8)⟩,⟨⟨(R Z772 u80 80),Z5493,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1822,(R Z7206 u10 10),Z1822,Z1822⟩,(R u121 Z2981 121),Z4379⟩,⟨⟨(R u116 Z1034 116),(R (R Z5783 u100 100) u120 120),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z2195 u44 44),Z7680,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3278,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4855 u8 8) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1350,(R (R Z6735 u21 21) u85 85),Z1350,Z1350⟩,Z2585,Z3722⟩,⟨⟨(R u65 Z434 65),(R Z5309 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1560 27),(R (R Z6982 u6 6) u30 30),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2852,Z4114⟩,⟨⟨(R Z878 u85 85),(R (R Z5547 u100 100) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1904 101),(R Z7260 u10 10),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u116 (R u108 Z3098 108) 116),Z4426⟩,⟨⟨(R Z1142 u85 85),(R Z5871 u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u108 (R Z2271 u100 100) 108),Z3352,Z4638⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4903 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1388 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2682 116),Z3786⟩,⟨⟨(R u91 Z544 91),(R (R Z5378 u100 100) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u16 Z1626 16),(R (R Z7035 u6 6) u128 128),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u121 Z2931 121),Z4270⟩,⟨⟨Z932,(R Z5710 u100 100),Z932,Z932⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z7357 u13 13),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,Z3193,(R Z4500 u120 120)⟩,⟨⟨(R Z1195 u85 85),(R (R Z6058 u6 6) u30 30),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u46 Z2341 46),Z3508,Z4682⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5005,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1421 91),(R (R Z6914 u6 6) u10 10),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2740 101),Z3854⟩,⟨⟨(R Z665 u78 78),Z5431,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1734 u38 38),Z7109,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2948 57),Z4316⟩,⟨⟨Z995,Z5740,Z995,Z995⟩,⟨(R u121 Z2096 121),(R (R (R Z7585 u21 21) u30 30) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3260 u128 128),Z4536⟩,⟨⟨(R Z1222 u8 8),(R Z6198 u10 10),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2430,Z3568,(R Z4720 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4796 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6550,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2565 u52 52),Z3644⟩,⟨⟨Z349,Z5213,Z349,Z349⟩,⟨Z1531,(R (R (R Z6961 u6 6) u21 21) u85 85),Z1531,Z1531⟩,Z2806,(R Z4028 u8 8)⟩,⟨⟨Z776,(R Z5505 u120 120),Z776,Z776⟩,⟨(R u101 Z1891 101),(R (R (R Z7218 u10 10) u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4400⟩,⟨⟨Z1108,(R Z5787 u100 100),Z1108,Z1108⟩,⟨(R u108 Z2203 108),(R (R Z7696 u30 30) u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3282,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4861 u8 8) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1357,(R (R Z6753 u10 10) u30 30),Z1357,Z1357⟩,(R Z2618 u52 52),Z3750⟩,⟨⟨Z488,Z5324,Z488,Z488⟩,⟨(R u27 Z1571 27),(R Z6996 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2856 u120 120),Z4199⟩,⟨⟨Z898,(R Z5598 u100 100),Z898,Z898⟩,⟨(R u101 Z1937 101),(R (R Z7286 u10 10) u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z3132 121),Z4444⟩,⟨⟨Z1148,Z5974,Z1148,Z1148⟩,(R u108 (R Z2275 u100 100) 108),Z3384,Z4648⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4952,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1392 91),Z6843,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3810⟩,⟨⟨(R u91 Z557 91),Z5401,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z7055 u13 13) u21 21) u85 85),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z2935 121),Z4286⟩,⟨⟨Z936,(R Z5714 u100 100),Z936,Z936⟩,⟨(R u101 Z1998 101),Z7522,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z3207 u110 110) u128 128),Z4512⟩,⟨⟨(R Z1200 u85 85),(R Z6090 u6 6),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2382,Z3531,Z4692⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5011,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1426 91),(R (R (R (R Z6919 u6 6) u13 13) u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2766,Z3861⟩,⟨⟨Z670,Z5451,Z670,Z670⟩,⟨(R Z1760 u100 100),(R Z7144 u128 128),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2953 57),(R Z4332 u100 100)⟩,⟨⟨(R Z1013 u52 52),(R Z5749 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u46 Z2122 46),(R (R Z7595 u21 21) u85 85),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3266,Z4544⟩,⟨⟨(R Z1227 u8 8),Z6362,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u46 Z2438 46),Z3575,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4803 u8 8) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1307,(R (R Z6714 u6 6) u10 10),Z1307,Z1307⟩,Z2573,Z3663⟩,⟨⟨Z382,(R Z5237 u100 100),Z382,Z382⟩,⟨Z1541,(R (R (R Z6969 u6 6) u21 21) u85 85),Z1541,Z1541⟩,Z2817,(R Z4042 u8 8)⟩,⟨⟨(R u16 Z783 16),(R Z5532 u100 100),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1895 101),(R (R (R (R Z7226 u10 10) u21 21) u85 85) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4407 u120 120)⟩,⟨⟨Z1134,(R Z5848 u120 120),Z1134,Z1134⟩,⟨(R u108 Z2255 108),(R Z7762 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3290,Z4610⟩⟩,⟨⟨⟨Z88,(R (R Z4867 u8 8) u100 100),Z88,Z88⟩,⟨(R u91 Z1379 91),(R (R Z6763 u10 10) u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u116 Z2626 116),Z3756⟩,⟨⟨(R Z508 u78 78),(R Z5363 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1586 91),(R Z7004 u6 6),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2868,(R Z4238 u120 120)⟩,⟨⟨Z916,(R Z5616 u100 100),Z916,Z916⟩,⟨(R u37 Z1970 37),(R (R (R Z7320 u13 13) u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3142 121),Z4458⟩,⟨⟨Z1173,Z6022,Z1173,Z1173⟩,(R u101 Z2313 101),Z3390,Z4664⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4957,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1396 27),(R (R (R Z6901 u6 6) u10 10) u13 13),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2700,Z3817⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z5414 u120 120),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7096 u21 21) u30 30) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2940 121),(R Z4300 u120 120)⟩,⟨⟨(R u91 Z964 91),Z5722,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),(R Z7560 u128 128),(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,Z3219,Z4520⟩,⟨⟨Z1205,(R (R Z6100 u6 6) u128 128),Z1205,Z1205⟩,Z2406,Z3540,Z4704⟩⟩,⟨⟨⟨Z296,Z5040,Z296,Z296⟩,⟨(R u91 Z1430 91),(R (R Z6927 u6 6) u13 13),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2777 u38 38),Z3866⟩,⟨⟨Z761,Z5462,Z761,Z761⟩,⟨Z1787,(R (R (R Z7177 u10 10) u13 13) u30 30),Z1787,Z1787⟩,(R u121 Z2973 121),(R Z4354 u120 120)⟩,⟨⟨(R u116 Z1025 116),(R Z5760 u100 100),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z2147 108),(R (R (R Z7604 u21 21) u85 85) u128 128),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3270,Z4552⟩,⟨⟨Z1233,(R (R Z6412 u21 21) u85 85),Z1233,Z1233⟩,(R u108 (R u104 Z2466 104) 108),Z3589,(R Z4736 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18964 ok18964)
