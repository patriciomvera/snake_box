import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s19801 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1026930679088971840) (lf 155655) (lf 155655)) (node (lf 130853629116558) (lf 8560181053094384680996) (lf 130853629116558) (lf 130853629116558)) (lf 8657838161) (lf 141304358969569)) (node (node (lf 2080579607) (lf 990890333708189708) (lf 2080579607) (lf 2080579607)) (lf 68723839311931) (lf 540493534982864936) (lf 139648446742556)) (node (node (lf 103914654638221) (lf 78074720927756) (lf 103914654638221) (lf 103914654638221)) (lf 1153027620231151800) (lf 132507192107241) (lf 17047388286)) (node (node (lf 125906229502117) (lf 127552879132686) (lf 125906229502117) (lf 125906229502117)) (lf 16376307922) (lf 8523849851) (lf 8412724189696705167388))) (node (node (node (lf 4764917767) (lf 117661972889686) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123072213014) (lf 129755660517446) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6913040483) (lf 3547567)) (node (node (lf 2214797321) (lf 12013830180) (lf 2214797321) (lf 2214797321)) (lf 68723570745373) (lf 9150666052579048063144) (lf 102266124582956)) (node (node (lf 105014166282383) (lf 9445426597056309575692) (lf 105014166282383) (lf 105014166282383)) (lf 128106595147913) (lf 2023669) (lf 138555109113976)) (node (node (lf 15503581351) (lf 120956614574106) (lf 15503581351) (lf 15503581351)) (lf 8053850198) (lf 141304224653533) (lf 954865386858692648))) (node (node (node (lf 110512261111943) (lf 1117019164847833190) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362543157) (lf 130856782774366) (lf 4362543157) (lf 4362543157)) (lf 1099008067021611234) (lf 3457381)) (node (node (lf 102815008776339) (lf 16577822828) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808194401697948) (lf 132507057823917) (lf 14228553780)) (node (node (lf 106113677910169) (lf 127552744914956) (lf 106113677910169) (lf 106113677910169)) (lf 1810573) (lf 8389599349) (lf 8486529178191163850776)) (node (node (lf 1044936279962468516) (lf 90170691190816) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 69825498701911) (lf 141304358756543) (lf 6862999537914772619308))) (node (node (node (lf 42882966872070) (lf 9298276029010826690656) (lf 42882966872070) (lf 42882966872070)) (node (lf 16711622825) (lf 8191345275000580702288) (lf 16711622825) (lf 16711622825)) (lf 9076870068535266394278) (lf 98966247473176)) (node (node (lf 51131384569883) (lf 8117197971152999383048) (lf 51131384569883) (lf 51131384569883)) (lf 17114325179) (lf 140203773452463) (lf 136352327729216)) (node (node (lf 15235063971) (lf 8560280119092047478796) (lf 15235063971) (lf 15235063971)) (lf 61579094270030) (lf 1040503) (lf 7084387479601361141788)) (node (node (lf 7315365933) (lf 8117504229121800667168) (lf 7315365933) (lf 7315365933)) (lf 6510338141) (lf 70927023743073) (lf 900822192135553076)))) (node (node (node (node (lf 1204357) (lf 1026937276158738496) (lf 1204357) (lf 1204357)) (node (lf 1482931) (lf 8560289139485441769508) (lf 1482931) (lf 1482931)) (lf 123710025212065) (lf 141304224751841)) (node (node (lf 10268893319) (lf 1153057303689166860) (lf 10268893319) (lf 10268893319)) (lf 33539064438813) (lf 132506789404841) (lf 136350046027806)) (node (node (lf 990879889489084556) (lf 8707502790911056789516) (lf 990879889489084556) (lf 990879889489084556)) (lf 1153027620096901280) (lf 132507192074449) (lf 131956428636256)) (node (node (lf 8412490009117514285188) (lf 7305757407988951777294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6376054855) (lf 16980598971) (lf 9371954881531346681884))) (node (node (node (lf 11208302727) (lf 131955624050800) (lf 11208302727) (lf 11208302727)) (node (lf 1515671) (lf 122059750096976) (lf 1515671) (lf 1515671)) (lf 126459139874978) (lf 3522857)) (node (node (lf 101165808427158) (lf 16577429564) (lf 101165808427158) (lf 101165808427158)) (lf 139100906021045) (lf 893035) (lf 123156845821996)) (node (node (lf 105014032031887) (lf 8117288045344570212364) (lf 105014032031887) (lf 105014032031887)) (lf 1044949476249747592) (lf 2007219) (lf 954848893110288408)) (node (node (lf 57727112224777) (lf 130852219371546) (lf 57727112224777) (lf 57727112224777)) (lf 6241869851) (lf 139104127525053) (lf 1117002670025932840))) (node (node (node (lf 900803497552822404) (lf 1117010369560117334) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8120705081) (lf 130857722298476) (lf 8120705081) (lf 8120705081)) (lf 1099008067021611172) (lf 3375481)) (node (node (lf 102265051635858) (lf 1112503470458011718) (lf 102265051635858) (lf 102265051635858)) (lf 4362592315) (lf 16980484325) (lf 105565599039546)) (node (node (lf 123705863938201) (lf 7305757406889440149516) (lf 123705863938201) (lf 123705863938201)) (lf 7449747535) (lf 8389566517) (lf 8264898035527627112476)) (node (node (lf 3959808045) (lf 108862389141536) (lf 3959808045) (lf 3959808045)) (lf 4649011904371877396558) (lf 9445881521099734106302) (lf 7084387488397454164012))) (node (node (node (lf 11678236815) (lf 9150621013826612281444) (lf 11678236815) (lf 11678236815)) (node (lf 4094124059) (lf 9445777921807710224476) (lf 4094124059) (lf 4094124059)) (lf 1908841) (lf 92369446043676)) (node (node (lf 33537319477261) (lf 8707583853505326350344) (lf 33537319477261) (lf 33537319477261)) (lf 9371810785588751483038) (lf 1144046262788341934) (lf 15034024032)) (node (node (lf 95119098552483) (lf 8707863078881247084556) (lf 95119098552483) (lf 95119098552483)) (lf 16174948553) (lf 2023655) (lf 900825489059872796)) (node (node (lf 59927477723149) (lf 8707854082677108604960) (lf 59927477723149) (lf 59927477723149)) (lf 6510338129) (lf 70926889590881) (lf 9298023803242437673012)))) (node (node (node (node (lf 1335443) (lf 8855446067257749012544) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 120958896275516) (lf 1482805) (lf 1482805)) (lf 141302345474209) (lf 141303956119745)) (node (node (lf 10671546503) (lf 936847139119169562) (lf 10671546503) (lf 10671546503)) (lf 35738221977629) (lf 132506789388489) (lf 123156577386536)) (node (node (lf 1302559) (lf 6936669403027247153164) (lf 1302559) (lf 1302559)) (lf 56080328089606) (lf 141303419347153) (lf 126459138850916)) (node (node (lf 3154452519) (lf 8707854072781503954958) (lf 3154452519) (lf 3154452519)) (lf 122609976533143) (lf 70926889492573) (lf 9298239962830412316700))) (node (node (node (lf 13355835527) (lf 1135030264822464608) (lf 13355835527) (lf 13355835527)) (node (lf 1564839) (lf 140751448047696) (lf 1564839) (lf 1564839)) (lf 7047258149) (lf 3359031)) (node (node (lf 17044376608787) (lf 14764703795) (lf 17044376608787) (lf 17044376608787)) (lf 106115557138589) (lf 68727060930661) (lf 138550008840236)) (node (node (lf 8191210140627843104918) (lf 8117306059743079727116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 745551) (lf 2056419) (lf 900814493674995736)) (node (node (lf 10920940896786378424328) (lf 8707755000186771390490) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 68725987057693) (lf 9335178535360133824700) (lf 1117009267095699496))) (node (node (node (lf 900812294652502148) (lf 1080989269122482276) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12953526453) (lf 8560280145480326545468) (lf 12953526453) (lf 12953526453)) (lf 108203214782563847118798886) (lf 3539321)) (node (node (lf 18143888236557) (lf 1062958375723958342) (lf 18143888236557) (lf 18143888236557)) (lf 4228243487) (lf 1135039063399366828) (lf 125356808634426)) (node (node (lf 1008894837821505688) (lf 8117459182130410602508) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 5302181903) (lf 16712114389) (lf 7084324429206577840156)) (node (node (lf 58278008963116) (lf 127554087092256) (lf 58278008963116) (lf 58278008963116)) (lf 140202833862815) (lf 2105473) (lf 1026930677746794540))) (node (node (node (lf 10403111059) (lf 9372063014101892137072) (lf 10403111059) (lf 10403111059)) (lf 138001528610971) (lf 66528037642343) (lf 105563585773596)) (node (node (lf 6241361933) (lf 108860778528776) (lf 6241361933) (lf 6241361933)) (lf 11806492703664705568800) (lf 62129856946257) (lf 16644636792)) (node (node (lf 125906229436579) (lf 84671925010446) (lf 125906229436579) (lf 125906229436579)) (lf 49483795292178) (lf 113643749955258445950943288) (lf 9298023790048298139676)) (node (node (lf 129754989961380) (lf 9445777888822361391136) (lf 129754989961380) (lf 129754989961380)) (lf 53332689952801) (lf 70926889394241) (lf 8265006138411358617658)))) (node (node (node (node (lf 11074117765) (lf 9150666030031676768320) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460773) (lf 114362497499206) (lf 134702859460773) (lf 134702859460773)) (lf 1153045214564941984) (lf 9482770506747171569856)) (node (node (lf 1253401) (lf 10738393120) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 128108474212521) (lf 136350717116456)) (node (node (lf 105014166282395) (lf 8191048000041778364428) (lf 105014166282395) (lf 105014166282395)) (lf 126457260597382) (lf 1153054011731804368) (lf 136354877866086)) (node (node (lf 11342766215) (lf 8707583863400931000346) (lf 11342766215) (lf 11342766215)) (lf 8120967255) (lf 114852675792889672658288700) (lf 116561655611422))) (node (node (node (lf 1610686470) (lf 1117018065336205412) (lf 1610686470) (lf 1610686470)) (node (lf 2023591) (lf 130856648556636) (lf 2023591) (lf 2023591)) (lf 130307497681061) (lf 3440961)) (node (node (lf 405355854179819538) (lf 14899634270) (lf 405355854179819538) (lf 405355854179819538)) (lf 139101174472861) (lf 558507933760831532) (lf 123156980039726)) (node (node (lf 432363708182921240) (lf 108861046964236) (lf 432363708182921240) (lf 432363708182921240)) (lf 1810641) (lf 1859763) (lf 116561655562264)) (node (node (lf 101716168319113) (lf 8560280126788628873242) (lf 101716168319113) (lf 101716168319113)) (lf 68175962783772) (lf 115457138711704186634747966) (lf 9150611973642008690728))) (node (node (node (lf 2953019405) (lf 1144052858045317244) (lf 2953019405) (lf 2953019405)) (node (lf 12953526441) (lf 9445723866517553774662) (lf 12953526441) (lf 12953526441)) (lf 131407277777063) (lf 3539325)) (node (node (lf 4093878299) (lf 1153057309192093790) (lf 4093878299) (lf 4093878299)) (lf 12953575583) (lf 4132570630350539702318) (lf 13423345728)) (node (node (lf 1008911880453062808) (lf 9445624755439914237964) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1712209) (lf 16443547829) (lf 7084360458003596869660)) (node (node (lf 4094009381) (lf 8117414157129253093408) (lf 4094009381) (lf 4094009381)) (lf 139653010940062) (lf 70927023841345) (lf 1144024268058640428))) (node (node (node (lf 3557007385) (lf 12013633548) (lf 3557007385) (lf 3557007385)) (lf 1548349) (lf 62129454227497) (lf 125354795368476)) (node (node (lf 103914654638235) (lf 127552476479496) (lf 103914654638235) (lf 103914654638235)) (lf 141300197728441) (lf 70926084186217) (lf 15302557796)) (node (node (lf 99517145063557) (lf 108861181181966) (lf 99517145063557) (lf 99517145063557)) (lf 117661972979858) (lf 9445854497302812360888) (lf 1008922875233304604)) (node (node (lf 131403384938639) (lf 127554355527716) (lf 131403384938639) (lf 131403384938639)) (lf 6510321697) (lf 70926084087873) (lf 1117009268303659066))))) (node (node (node (node (node (lf 286739) (lf 1080973874617516096) (lf 286739) (lf 286739)) (node (lf 130854635823246) (lf 8117504231320823922724) (lf 130854635823246) (lf 130854635823246)) (lf 6510223393) (lf 141304358969537)) (node (node (lf 5838675991) (lf 1112510063635562508) (lf 5838675991) (lf 5838675991)) (lf 33539064504365) (lf 136904835916005) (lf 117658348077086)) (node (node (lf 121506840682637) (lf 7305550241306580729868) (lf 121506840682637) (lf 121506840682637)) (lf 9445602264933595545760) (lf 141303419363565) (lf 123159664394326)) (node (node (lf 125906229436549) (lf 129751902421006) (lf 125906229436549) (lf 125906229436549)) (lf 134155184283858) (lf 8389615675) (lf 8855446047466539712540))) (node (node (node (lf 4765048839) (lf 123159531028576) (lf 4765048839) (lf 4765048839)) (node (lf 1515699) (lf 130855172161606) (lf 1515699) (lf 1515699)) (lf 7181492323) (lf 3375401)) (node (node (lf 88520954929289) (lf 11006828580) (lf 88520954929289) (lf 88520954929289)) (lf 106115557187765) (lf 9150634525732254580904) (lf 105564659515436)) (node (node (lf 122606352326799) (lf 87970325725196) (lf 122606352326799) (lf 122606352326799)) (lf 128107132035209) (lf 2056437) (lf 139654620758136)) (node (node (lf 15503515783) (lf 122056126218266) (lf 15503515783) (lf 15503515783)) (lf 6443155480) (lf 141304224653501) (lf 1026930677478359080))) (node (node (node (lf 110511187370117) (lf 1117024662405972080) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639465) (lf 140752387571806) (lf 3825639465) (lf 3825639465)) (lf 1062977070778040484) (lf 3408231)) (node (node (lf 837756402579759250) (lf 15973376110) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401632412) (lf 16980517101) (lf 123157382692916)) (node (node (lf 123705863954585) (lf 129751768203276) (lf 123705863954585) (lf 123705863954585)) (lf 1941645) (lf 8121131109) (lf 8855464059666025971736)) (node (node (lf 1044928033423917192) (lf 7674584212968361459744) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53332690001951) (lf 140204578824415) (lf 7084360466799689891884))) (node (node (node (lf 42884040613894) (lf 9372063005305799114848) (lf 42884040613894) (lf 42884040613894)) (node (lf 16711622809) (lf 9445723872015111913552) (lf 16711622809) (lf 16711622809)) (lf 9076843046387410583718) (lf 13423018008)) (node (node (lf 2214830093) (lf 78074452492296) (lf 2214830093) (lf 2214830093)) (lf 12819226783) (lf 139654084813030) (lf 138551351017536)) (node (node (lf 1351717) (lf 8707854071681992327180) (lf 1351717) (lf 1351717)) (lf 61579094270030) (lf 974951) (lf 900822190524940316)) (node (node (lf 7315234829) (lf 8191291205416773091360) (lf 7315234829) (lf 7315234829)) (lf 53332690051153) (lf 70927023743041) (lf 8264979113515059462196)))) (node (node (node (node (lf 1335429) (lf 1080980471687282752) (lf 1335429) (lf 1335429)) (node (lf 1532083) (lf 8707908128071660404772) (lf 1532083) (lf 1532083)) (lf 141302345490641) (lf 141304224751809)) (node (node (lf 14429659287) (lf 12013649934) (lf 14429659287) (lf 14429659287)) (lf 68723570860077) (lf 136904835915977) (lf 138549069316126)) (node (node (lf 8117414157133615939724) (lf 8781289767206029213708) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1630279) (lf 141303419363537) (lf 136354475212896)) (node (node (lf 8412526037914533249156) (lf 8117414147233648443406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 122609976631495) (lf 17114816699) (lf 8855464061865049227292))) (node (node (node (lf 13355786375) (lf 136353670561912) (lf 13355786375) (lf 13355786375)) (node (lf 1564851) (lf 127557308317776) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 3391797)) (node (node (lf 101165338640520) (lf 13289021510) (lf 101165338640520) (lf 101165338640520)) (lf 103916399599773) (lf 909419) (lf 125355869110316)) (node (node (lf 122606218076303) (lf 9445453618654073847820) (lf 122606218076303) (lf 122606218076303)) (lf 127556839325832) (lf 2056439) (lf 8412471985918548705304)) (node (node (lf 10920940896786378440740) (lf 140747824168986) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 6376087579) (lf 9445872513900345131228) (lf 963886879764824104))) (node (node (node (lf 900812293645844612) (lf 1080987070099226720) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3825541145) (lf 140753327095916) (lf 3825541145) (lf 3825541145)) (lf 1892455) (lf 3408249)) (node (node (lf 102265185853586) (lf 1112510067527876678) (lf 102265185853586) (lf 102265185853586)) (lf 4362592303) (lf 139104127590573) (lf 13423296570)) (node (node (lf 123708011454621) (lf 8117414146134136815628) (lf 123708011454621) (lf 123708011454621)) (lf 5436465167) (lf 7852564533) (lf 8412471988117571960860)) (node (node (lf 3959791651) (lf 114359947362336) (lf 3959791651) (lf 3959791651)) (lf 3542202753600629358622) (lf 9445881521099733975230) (lf 9297996777246626889772))) (node (node (node (lf 95668115988614) (lf 9150666049822886068324) (lf 95668115988614) (lf 95668115988614)) (node (lf 94905178124558541550665754) (lf 8781713149551467921500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129454243941) (lf 94568469331996)) (node (node (lf 51129505521677) (lf 9445453616455050592264) (lf 51129505521677) (lf 51129505521677)) (lf 1581121) (lf 139654017630382) (lf 15302459492)) (node (node (lf 99517145063587) (lf 8781650055176219508748) (lf 99517145063587) (lf 99517145063587)) (lf 16175079633) (lf 2023639) (lf 8265006121918684200988)) (node (node (lf 103915460010125) (lf 9445723845626832846880) (lf 103915460010125) (lf 103915460010125)) (lf 8657838175) (lf 70926889590849) (lf 1135017069340753972)))) (node (node (node (node (lf 89070240841860) (lf 9150593972437638709312) (lf 89070240841860) (lf 89070240841860)) (node (lf 4094074917) (lf 122058407919676) (lf 4094074917) (lf 4094074917)) (lf 141302345375905) (lf 141303419248833)) (node (node (lf 14429708439) (lf 1112511164086730778) (lf 14429708439) (lf 14429708439)) (lf 68723839311925) (lf 132506789388457) (lf 125355600674856)) (node (node (lf 52228882915343) (lf 7305604284502109274124) (lf 52228882915343) (lf 52228882915343)) (lf 127008023060679) (lf 141303419314385) (lf 131956697071716)) (node (node (lf 6912598055) (lf 87971265249306) (lf 6912598055) (lf 6912598055)) (lf 1108007568553951382) (lf 70926889361469) (lf 9298275991627431346204))) (node (node (node (lf 13355901063) (lf 1144037464077221984) (lf 13355901063) (lf 13355901063)) (node (lf 1564823) (lf 122060555403356) (lf 1564823) (lf 1564823)) (lf 7315693605) (lf 3522871)) (node (node (lf 32437673631771) (lf 14765416540) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472885) (lf 68726792429613) (lf 139649520484396)) (node (node (lf 8191210140077751713934) (lf 8560027917512914272268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 876623) (lf 2056403) (lf 7084360455804573614104)) (node (node (lf 92919941079177) (lf 8117504225823265783834) (lf 92919941079177) (lf 92919941079177)) (lf 68176164135002) (lf 9445872510601273245884) (lf 8412724196293774934056))) (node (node (node (lf 1155085) (lf 1117024663211278448) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 8560226107782356140102) (lf 12416622761) (lf 12416622761)) (lf 131407277777123) (lf 3375485)) (node (node (lf 33537319477275) (lf 990906279244038224) (lf 33537319477275) (lf 33537319477275)) (lf 8523341855) (lf 1957999) (lf 131953878499386)) (node (node (lf 8265006124671624773784) (lf 8191246158425383026700) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7449862223) (lf 16712114357) (lf 954858788983521308)) (node (node (lf 58278008946722) (lf 129753110380576) (lf 58278008946722) (lf 58278008946722)) (lf 140202699579551) (lf 70927023841401) (lf 1080973873275338796))) (node (node (node (lf 14161207443) (lf 9372081028500401651824) (lf 14161207443) (lf 14161207443)) (lf 855787295844221082) (lf 62129454243881) (lf 13423050780)) (node (node (lf 6241624093) (lf 114358336749576) (lf 6241624093) (lf 6241624093)) (lf 106115691421857) (lf 70926084202601) (lf 16913072252)) (node (node (lf 99517413531813) (lf 87970459942926) (lf 99517413531813) (lf 99517413531813)) (lf 14430150867) (lf 141303956283625) (lf 1026930676673052700)) (node (node (lf 129753983254668) (lf 114360215797796) (lf 129753983254668) (lf 129753983254668)) (lf 70925010329633) (lf 70926621089889) (lf 9298023806540972556346)))) (node (node (node (node (lf 1006706695) (lf 9298239982621621616704) (lf 1006706695) (lf 1006706695)) (node (lf 846777897163571364) (lf 120959567364166) (lf 846777897163571364) (lf 846777897163571364)) (lf 9445746397716005126304) (lf 9482770506746634698944)) (node (node (lf 2214797321) (lf 16577200160) (lf 2214797321) (lf 2214797321)) (lf 33538661785629) (lf 132506789159081) (lf 138549740404776)) (node (node (lf 122606352326811) (lf 8559982881516640485388) (lf 122606352326811) (lf 122606352326811)) (lf 126458200121478) (lf 1153054011597586640) (lf 136355548954736)) (node (node (lf 15503532199) (lf 103364428267546) (lf 15503532199) (lf 15503532199)) (lf 6510272537) (lf 141304224768237) (lf 1117009266424610846))) (node (node (node (lf 2684428294) (lf 1135032463845720164) (lf 2684428294) (lf 2684428294)) (node (lf 2023575) (lf 140752253354076) (lf 2023575) (lf 2023575)) (lf 130307766132901) (lf 3522881)) (node (node (lf 87421711769747) (lf 16577708126) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971869) (lf 558506284292014124) (lf 102266661453876)) (node (node (lf 88521357631641) (lf 114358605185036) (lf 88521357631641) (lf 88521357631641)) (lf 1941713) (lf 1728691) (lf 963886878691082264)) (node (node (lf 128105521160357) (lf 8707854079378573721626) (lf 128105521160357) (lf 128105521160357)) (lf 68176164134940) (lf 141304358985967) (lf 8855473075661373751336))) (node (node (node (lf 2953019405) (lf 9150666047623862812768) (lf 2953019405) (lf 2953019405)) (node (lf 12953526425) (lf 8560289158177139441734) (lf 12953526425) (lf 12953526425)) (lf 128108608413863) (lf 3359103)) (node (node (lf 6241361947) (lf 76974940848136) (lf 6241361947) (lf 6241361947)) (lf 17114341567) (lf 140203907735783) (lf 14228652096)) (node (node (lf 1335331) (lf 8117504218126684389388) (lf 1335331) (lf 1335331)) (lf 61579094270030) (lf 16443416757) (lf 900818891990007836)) (node (node (lf 3020201997) (lf 7674737335355692335136) (lf 3020201997) (lf 3020201997)) (lf 1144037465621446814) (lf 70927023808625) (lf 1026937274816561196))) (node (node (node (lf 1879244818) (lf 16577036300) (lf 1879244818) (lf 1879244818)) (lf 35738222026805) (lf 66527500738601) (lf 131951865233436)) (node (node (lf 121506840682651) (lf 129751499767816) (lf 121506840682651) (lf 121506840682651)) (lf 141300197728417) (lf 62129722695761) (lf 16107864176)) (node (node (lf 125906229469349) (lf 114358739402766) (lf 125906229469349) (lf 125906229469349)) (lf 134155184283858) (lf 1153058410315284664) (lf 1026937273742819356)) (node (node (lf 131404458745999) (lf 129753378816036) (lf 131404458745999) (lf 131404458745999)) (lf 70925010313297) (lf 141304359002361) (lf 9298167921729048674362))))) (node (node (node (node (node (lf 2281848838) (lf 1117002671636545600) (lf 2281848838) (lf 2281848838)) (node (lf 434227) (lf 8560226089090658467876) (lf 434227) (lf 434227)) (lf 70925010214945) (lf 141304358904001)) (node (node (lf 10268893331) (lf 1112511163147206668) (lf 10268893331) (lf 10268893331)) (lf 33539064504349) (lf 128108608659625) (lf 123155906297886)) (node (node (lf 121508719763613) (lf 7674485122781442850828) (lf 121508719763613) (lf 121508719763613)) (lf 1153027620231151776) (lf 132507192107217) (lf 125358687682646)) (node (node (lf 6641602578041397330052) (lf 130851414065166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16376365269) (lf 8523833403) (lf 9150593952646429409308))) (node (node (node (lf 9597689991) (lf 125358554284132) (lf 9597689991) (lf 9597689991)) (node (lf 1564857) (lf 140750776959046) (lf 1564857) (lf 1564857)) (lf 15504023779) (lf 3424553)) (node (node (lf 101715631349897) (lf 16577232932) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472891) (lf 9150666052578913616040) (lf 13423181868)) (node (node (lf 122608365609119) (lf 6936696424625011425292) (lf 122608365609119) (lf 122608365609119)) (lf 127557309112518) (lf 2007267) (lf 139654889193596)) (node (node (lf 8486285992611741450374) (lf 127553684439066) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8053850136) (lf 141304224522429) (lf 1035937876733116456))) (node (node (node (lf 110512261243017) (lf 1135039060915486832) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 129757942218856) (lf 8120639541) (lf 8120639541)) (lf 1099005867797004452) (lf 3482023)) (node (node (lf 86871888846994) (lf 17181335680) (lf 86871888846994) (lf 86871888846994)) (lf 9298010295745849426076) (lf 139104396091565) (lf 131953475846196)) (node (node (lf 123708011454623) (lf 130851279847436) (lf 123708011454623) (lf 123708011454623)) (lf 5436465223) (lf 8121131061) (lf 8855473066865280729112)) (node (node (lf 1044936279962468488) (lf 8560027928508030550048) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 69825498701855) (lf 140203773386943) (lf 8412526040109193527340))) (node (node (node (lf 10604372102) (lf 9372081019704308629600) (lf 10604372102) (lf 10604372102)) (node (lf 9150449853405299277976) (lf 9445732879214366670928) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9076870068535266164902) (lf 14228324376)) (node (node (lf 4093911069) (lf 84671522357256) (lf 4093911069) (lf 4093911069)) (lf 17114325167) (lf 131957436235950) (lf 139650862661696)) (node (node (lf 55528357437477) (lf 8781641047976964751372) (lf 55528357437477) (lf 55528357437477)) (lf 7516979281) (lf 2040055) (lf 8855274910680699322396)) (node (node (lf 33538124849165) (lf 9445669802431304302624) (lf 33538124849165) (lf 33538124849165)) (lf 70925010329693) (lf 70927023611969) (lf 9297996781644673400884)))) (node (node (node (node (lf 1204359) (lf 1135023667215827008) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 108864268189756) (lf 1466531) (lf 1466531)) (lf 123710025113761) (lf 141304224555201)) (node (node (lf 10671546515) (lf 12013748250) (lf 10671546515) (lf 10671546515)) (lf 68723570860061) (lf 136904835915945) (lf 139648580960286)) (node (node (lf 990895282651873420) (lf 5903651734897633214476) (lf 990895282651873420) (lf 990895282651873420)) (lf 56080865017927) (lf 141303419347177) (lf 138553498501216)) (node (node (lf 8412526040113556504708) (lf 8560181040999756775438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 122609976631447) (lf 139654890217658) (lf 9150611967044938924060))) (node (node (node (lf 10134610055) (lf 1080987069293920352) (lf 10134610055) (lf 10134610055)) (node (lf 1466535) (lf 129756331606096) (lf 1466535) (lf 1466535)) (lf 7315726437) (lf 3473717)) (node (node (lf 828750302635278472) (lf 13960110160) (lf 828750302635278472) (lf 828750302635278472)) (lf 139100906021021) (lf 1941613) (lf 131952938975276)) (node (node (lf 122606218043535) (lf 90169349013516) (lf 122606218043535) (lf 122606218043535)) (lf 1044949476249747592) (lf 2023635) (lf 8486258962213521129496)) (node (node (lf 89464347826474012186542088) (lf 8117414153830718210074) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1810525) (lf 9445872513900345000124) (lf 1008922876038610984))) (node (node (node (lf 7379454317793297612932) (lf 1117015867118256224) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639529) (lf 8117459208518689669180) (lf 8120639529) (lf 8120639529)) (lf 61029942616135) (lf 3449251)) (node (node (lf 1286173) (lf 1112511167039520838) (lf 1286173) (lf 1286173)) (lf 8523358271) (lf 15906676909) (lf 14228602938)) (node (node (lf 123708011454617) (lf 8560136003903971360780) (lf 123708011454617) (lf 123708011454617)) (lf 6375989319) (lf 16980582645) (lf 8855193845887406506012)) (node (node (lf 31888924573730) (lf 120957017227296) (lf 31888924573730) (lf 31888924573730)) (lf 140202833862871) (lf 9445881518900173848766) (lf 900825490133614636))) (node (node (node (lf 1204243) (lf 9150666050922397696102) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 9445804950002544263272) (lf 105016045559963) (lf 105016045559963)) (lf 66527500755045) (lf 98966515908636)) (node (node (lf 51131384602653) (lf 90169080578056) (lf 51131384602653) (lf 51131384602653)) (lf 70922862567457) (lf 1974385) (lf 15436677222)) (node (node (lf 125905424130211) (lf 8707908114877520871436) (lf 125905424130211) (lf 125905424130211)) (lf 132506252353737) (lf 2039929) (lf 8855301932278463594524)) (node (node (lf 130304812884133) (lf 8707863089876363362336) (lf 130304812884133) (lf 130304812884133)) (lf 6510338081) (lf 70926889525345) (lf 1008922876843917364)))) (node (node (node (node (lf 9463472261) (lf 9298167925027583557696) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337380) (lf 129754989428796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1153045214564942032) (lf 9482770506747171700960)) (node (node (lf 14429642887) (lf 10737836064) (lf 14429642887) (lf 14429642887)) (lf 35738221912093) (lf 136904835899593) (lf 126455112319016)) (node (node (lf 88521357615255) (lf 7674539165976971395084) (lf 88521357615255) (lf 88521357615255)) (lf 127008023044231) (lf 1153054011731837160) (lf 136354743648356)) (node (node (lf 11342766243) (lf 6936696432321592819738) (lf 11342766243) (lf 11342766243)) (lf 1108003719927611542) (lf 68726792364093) (lf 9372062967922403770396))) (node (node (node (lf 13356032135) (lf 1035953272043389028) (lf 13356032135) (lf 13356032135)) (node (lf 2023615) (lf 127558113624156) (lf 2023615) (lf 2023615)) (lf 107598678076773038304280612) (lf 3359035)) (node (node (lf 50029859676187) (lf 14764925020) (lf 50029859676187) (lf 50029859676187)) (lf 106115557073053) (lf 558507933760831588) (lf 13423198254)) (node (node (lf 1318945) (lf 8707601870102859120652) (lf 1318945) (lf 1318945)) (lf 876635) (lf 2056371) (lf 7084387477402337886232)) (node (node (lf 128104447402149) (lf 9445669799132769419290) (lf 128104447402149) (lf 128104447402149)) (lf 52782799994908) (lf 2089087) (lf 8486529186987256873000))) (node (node (node (lf 229389) (lf 1135039061720793200) (lf 229389) (lf 229389)) (node (lf 12416622745) (lf 9445669823322025230406) (lf 12416622745) (lf 12416622745)) (lf 128108608643271) (lf 3391869)) (node (node (lf 51129505521691) (lf 1062963873282097232) (lf 51129505521691) (lf 51129505521691)) (lf 12953575611) (lf 62129856929895) (lf 136351925076026)) (node (node (lf 1008911880453079196) (lf 8560181039900245147660) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6375989263) (lf 16980549813) (lf 8264925057125391384604)) (node (node (lf 58278008963106) (lf 130852622024736) (lf 58278008963106) (lf 58278008963106)) (lf 139653010940118) (lf 70927023841393) (lf 1117002670294368300))) (node (node (node (lf 14161240211) (lf 12013600776) (lf 14161240211) (lf 14161240211)) (lf 1126004373065261234) (lf 66527500754985) (lf 14228357148)) (node (node (lf 51131384569869) (lf 120955406614536) (lf 51131384569869) (lf 51131384569869)) (lf 141300197744801) (lf 62129856913489) (lf 17047289982)) (node (node (lf 95119098552453) (lf 8560027918612425900046) (lf 95119098552453) (lf 95119098552453)) (lf 14295916691) (lf 141303956185273) (lf 1117002669220626460)) (node (node (lf 1433647) (lf 120957285662756) (lf 1433647) (lf 1433647)) (lf 6510321745) (lf 70926621089857) (lf 1135017069743407162)))) (node (node (node (node (lf 4764803079) (lf 9298276011418640646208) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675520925874) (lf 122059079008326) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1153045214564843680) (lf 9482770504547611443392)) (node (node (lf 270361) (lf 1112497970349654048) (lf 270361) (lf 270361)) (lf 68723570810925) (lf 136904835670185) (lf 139649252048936)) (node (node (lf 88521357582479) (lf 8707556834106585333772) (lf 88521357582479) (lf 88521357582479)) (lf 128107132035271) (lf 1007715) (lf 138554572243056)) (node (node (lf 11745419427) (lf 108861986488346) (lf 11745419427) (lf 11745419427)) (lf 8120885273) (lf 139105067180221) (lf 900814494748737576))) (node (node (node (lf 2684551177) (lf 1144039663100477540) (lf 2684551177) (lf 2684551177)) (node (lf 9076653869361316282518) (lf 127558247841886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 134705812644005) (lf 3547567)) (node (node (lf 102815008792731) (lf 15570722920) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 139104396091621) (lf 105565196386356)) (node (node (lf 106113677910173) (lf 120955675049996) (lf 106113677910173) (lf 106113677910173)) (lf 1712269) (lf 9224480056518695862450) (lf 1008922874964869144)) (node (node (lf 128104447385737) (lf 9445723842328297963546) (lf 128104447385737) (lf 128104447385737)) (lf 139103322218653) (lf 141304358887647) (lf 9150620980841263448104))) (node (node (node (lf 94568470126724) (lf 9298240000213807661152) (lf 94568470126724) (lf 94568470126724)) (node (lf 16711688377) (lf 9445732873716808532038) (lf 16711688377) (lf 16711688377)) (lf 131407143526599) (lf 3383707)) (node (node (lf 33537051025421) (lf 7305541231908302716936) (lf 33537051025421) (lf 33537051025421)) (lf 12819325103) (lf 132507192058031) (lf 123158187999296)) (node (node (lf 303139) (lf 8191291194421656813580) (lf 303139) (lf 303139)) (lf 6443114574) (lf 9298276040562678857908) (lf 8855247889082935050268)) (node (node (lf 7315234853) (lf 8707755003485306273824) (lf 7315234853) (lf 7315234853)) (lf 139652943757470) (lf 70927023808609) (lf 116561655742510))) (node (node (node (lf 3489857554) (lf 1112497969007476748) (lf 3489857554) (lf 3489857554)) (lf 35738222026797) (lf 66528037642281) (lf 136349911810076)) (node (node (lf 103914386186381) (lf 130851011411976) (lf 103914386186381) (lf 103914386186381)) (lf 141300197695649) (lf 70926084186193) (lf 16644735096)) (node (node (lf 125905424130181) (lf 120955809267726) (lf 125905424130181) (lf 125905424130181)) (lf 14765695186) (lf 1121531563521933496) (lf 1117009266290393116)) (node (node (lf 104465350049934) (lf 130852890460196) (lf 104465350049934) (lf 104465350049934)) (lf 53332555735073) (lf 141304359002337) (lf 116561655889984))))) (node (node (node (node (node (lf 1106053) (lf 1008922877649223744) (lf 1106053) (lf 1106053)) (node (lf 483379) (lf 8560280132286187012132) (lf 483379) (lf 483379)) (lf 141302345490653) (lf 141304358772929)) (node (node (lf 10671562903) (lf 1062947927746248716) (lf 10671562903) (lf 10671562903)) (lf 68723570860085) (lf 136905372803303) (lf 125354929586206)) (node (node (lf 121508719730829) (lf 8117206980551277395980) (lf 121508719730829) (lf 121508719730829)) (lf 1153027620231119008) (lf 141303419363561) (lf 139652339056726)) (node (node (lf 8412526040113757855906) (lf 140747018862606) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1761367) (lf 17114833147) (lf 9298167905236374257692))) (node (node (node (lf 10134560903) (lf 126458065911910) (lf 10134560903) (lf 10134560903)) (node (lf 1515687) (lf 120960238452816) (lf 1515687) (lf 1515687)) (lf 15504007331) (lf 3457321)) (node (node (lf 87971199107208) (lf 12617932860) (lf 87971199107208) (lf 87971199107208)) (lf 103916399665309) (lf 7449976939) (lf 14228488236)) (node (node (lf 87421577519247) (lf 7674566187574735667212) (lf 87421577519247) (lf 87421577519247)) (lf 114362699792520) (lf 2007251) (lf 7084252369413516525592)) (node (node (lf 1384489) (lf 129752707727386) (lf 1384489) (lf 1384489)) (lf 6376104027) (lf 139104664527037) (lf 1080973873006903336))) (node (node (node (lf 756688309476966532) (lf 1008923978503028822) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362543145) (lf 130857453863016) (lf 4362543145) (lf 4362543145)) (lf 1099008066820260004) (lf 3539315)) (node (node (lf 102265185861787) (lf 936857586157355078) (lf 102265185861787) (lf 102265185861787)) (lf 9298023808193998979228) (lf 16175177901) (lf 138550545711156)) (node (node (lf 106113677893785) (lf 140746884644876) (lf 106113677893785) (lf 106113677893785)) (lf 6376005711) (lf 8389566565) (lf 954855490448588828)) (node (node (lf 1044936279962452104) (lf 103364830920736) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 69825364418591) (lf 9445881521099734106334) (lf 9297969755648862617644))) (node (node (node (lf 11678113926) (lf 8855473108646722584676) (lf 11678113926) (lf 11678113926)) (node (lf 1531963) (lf 9445732885811436437596) (lf 1531963) (lf 1531963)) (lf 9076870067985174806694) (lf 125354526933016)) (node (node (lf 6241394717) (lf 87970057289736) (lf 6241394717) (lf 6241394717)) (lf 17114325151) (lf 139654084812974) (lf 1736904)) (node (node (lf 55528894308389) (lf 9445723834631716569100) (lf 55528894308389) (lf 55528894308389)) (lf 15101206729) (lf 2089207) (lf 9297996768450533867548)) (node (node (lf 59926403915789) (lf 8191345248612301635616) (lf 59926403915789) (lf 59926403915789)) (lf 53332690051105) (lf 70926889590897) (lf 8265006135112823734324)))) (node (node (node (node (lf 1335431) (lf 1144030866470584384) (lf 1335431) (lf 1335431)) (node (lf 1466515) (lf 114361826410556) (lf 1466515) (lf 1466515)) (lf 141302345490593) (lf 141303956250817)) (node (node (lf 14429642899) (lf 16577151002) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 128108608430249) (lf 13423149096)) (node (node (lf 990895282853224588) (lf 84671790792716) (lf 990895282853224588) (lf 990895282853224588)) (lf 47284235067398) (lf 132507057856721) (lf 139653010145376)) (node (node (lf 8412526040113757855876) (lf 9445624756539425865742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 118211661586583) (lf 2072701) (lf 9150666010240467468316))) (node (node (node (lf 11208351879) (lf 1117015866312949856) (lf 11208351879) (lf 11208351879)) (node (lf 1466519) (lf 130855843250256) (lf 1466519) (lf 1466519)) (lf 59930430971941) (lf 3522869)) (node (node (lf 101165808427144) (lf 16577593424) (lf 101165808427144) (lf 101165808427144)) (lf 106115557138605) (lf 68727060930667) (lf 136350985551916)) (node (node (lf 122608365592719) (lf 7674584201973245181964) (lf 122608365592719) (lf 122608365592719)) (lf 127557309112456) (lf 2023603) (lf 8855193843688383250456)) (node (node (lf 10920940896786378440712) (lf 8560136011600552755226) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 68725987057755) (lf 9445872513899808129212) (lf 1080980470076669992))) (node (node (node (lf 900812294652502150) (lf 1135030265627770976) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120639513) (lf 8560181066288524214332) (lf 8120639513) (lf 8120639513)) (lf 61029808136231) (lf 3473785)) (node (node (lf 2214830107) (lf 1112516664597741638) (lf 2214830107) (lf 2214830107)) (lf 4228341791) (lf 16980484269) (lf 123157785346106)) (node (node (lf 864779649745649816) (lf 7674737324360576057356) (lf 864779649745649816) (lf 864779649745649816)) (lf 7449731143) (lf 16712114405) (lf 9150341751067296202780)) (node (node (lf 58277203640354) (lf 122056528871456) (lf 58277203640354) (lf 58277203640354)) (lf 123710025162911) (lf 9408965512754617893054) (lf 9298023798844391161900))) (node (node (node (lf 221203) (lf 9298276037806919712880) (lf 221203) (lf 221203)) (lf 138001528627387) (lf 57731273498665) (lf 102265050841116)) (node (node (lf 4093878285) (lf 103363220307976) (lf 4093878285) (lf 4093878285)) (lf 96718788228421268288241696) (lf 70926084202605) (lf 16107765872)) (node (node (lf 99517413499043) (lf 9445777877827245113356) (lf 99517413499043) (lf 99517413499043)) (lf 131956429430984) (lf 8658034793) (lf 9150449837458353291292)) (node (node (lf 130303739076749) (lf 9445732852826087604256) (lf 130303739076749) (lf 130303739076749)) (lf 70925010329681) (lf 70926889525313) (lf 9298167918430513791028)))) (node (node (node (node (lf 11074084997) (lf 9371954901322555981888) (lf 11074084997) (lf 11074084997)) (node (lf 103916265447589) (lf 140750105870396) (lf 103916265447589) (lf 103916265447589)) (lf 1013431976714698912) (lf 9482770506747171700928)) (node (node (lf 7895918115861830975622) (lf 12013797408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311917) (lf 136904835899561) (lf 131952670539816)) (node (node (lf 88521357615247) (lf 8117261023746805940236) (lf 88521357615247) (lf 88521357615247)) (lf 117661167575174) (lf 1153054011731837136) (lf 131956831289446)) (node (node (lf 11745435815) (lf 8117288053041151606810) (lf 11745435815) (lf 11745435815)) (lf 1108007568553853078) (lf 114852675792889672658419772) (lf 954855490582806558))) (node (node (node (lf 1122313) (lf 1080989268317175908) (lf 1122313) (lf 1122313)) (node (lf 1368215) (lf 129757136912476) (lf 1368215) (lf 1368215)) (lf 128108474425509) (lf 3522875)) (node (node (lf 405340461017030674) (lf 16577691740) (lf 405340461017030674) (lf 405340461017030674)) (lf 139101174472877) (lf 504463088763568172) (lf 14228504622)) (node (node (lf 53328528777241) (lf 103363488743436) (lf 53328528777241) (lf 53328528777241)) (lf 7114276942) (lf 1859795) (lf 9298023787849274884120)) (node (node (lf 128104447402121) (lf 8191345245313766752282) (lf 128104447402121) (lf 128104447402121)) (lf 558499136593936412) (lf 70927023726687) (lf 8855464068462118993960))) (node (node (node (lf 360461) (lf 1144046260975550576) (lf 360461) (lf 360461)) (node (lf 16711622837) (lf 8560280150977884684358) (lf 16711622837) (lf 16711622837)) (lf 131407277777095) (lf 3416479)) (node (node (lf 1946378253) (lf 1153057309057876060) (lf 1946378253) (lf 1946378253)) (lf 12953575599) (lf 62129856897071) (lf 138550948364346)) (node (node (lf 1008911880453079192) (lf 8707754992490189996044) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 7449731087) (lf 16443547861) (lf 6862999529118679597084)) (node (node (lf 1417261) (lf 140748226822176) (lf 1417261) (lf 1417261)) (lf 123160269340830) (lf 70927023841377) (lf 1135017068803883052))) (node (node (node (lf 945853788618670227) (lf 1112477078286237708) (lf 945853788618670227) (lf 945853788618670227)) (lf 1126004372998078618) (lf 66528037642341) (lf 123155772080156)) (node (node (lf 88521223397517) (lf 122054918258696) (lf 88521223397517) (lf 88521223397517)) (lf 106115557171361) (lf 70926084202577) (lf 15034122336)) (node (node (lf 125905692598437) (lf 103363622961166) (lf 125905692598437) (lf 125905692598437)) (lf 14430134419) (lf 1153058410315284712) (lf 1135017067730141212)) (node (node (lf 7449468943) (lf 122056797306916) (lf 7449468943) (lf 7449468943)) (lf 8657838173) (lf 70926620958785) (lf 1026937275756085306)))) (node (node (node (node (lf 4764852231) (lf 9372062987713613070400) (lf 4764852231) (lf 4764852231)) (node (lf 1098979476296319140) (lf 127556637229126) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1153045214430625952) (lf 9482761497348356702400)) (node (node (lf 204809) (lf 11006271524) (lf 204809) (lf 204809)) (lf 68723570810909) (lf 9150666052579048063176) (lf 98967589650476)) (node (node (lf 122606352326807) (lf 8781343810401557757964) (lf 122606352326807) (lf 122606352326807)) (lf 114912455614601) (lf 111830139851395718072385586) (lf 139654083887216)) (node (node (lf 15503515811) (lf 114359544709146) (lf 15503515811) (lf 15503515811)) (lf 8120967193) (lf 141304224719085) (lf 8412490009113151242280))) (node (node (node (lf 110511187370119) (lf 1080990367828803686) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515577) (lf 129757271130206) (lf 1515577) (lf 1515577)) (lf 134706081079461) (lf 3391845)) (node (node (lf 102814874558611) (lf 15839158380) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808194401697964) (lf 16175177957) (lf 13423247412)) (node (node (lf 123705863954589) (lf 122055186694156) (lf 123705863954589) (lf 123705863954589)) (lf 1941725) (lf 2007157) (lf 1117009266021957656)) (node (node (lf 128105521160329) (lf 9445777885523826507802) (lf 128105521160329) (lf 128105521160329)) (lf 1135030266232471708) (lf 141304358887615) (lf 9150666016837537234984))) (node (node (node (lf 1171471) (lf 9372026976508780085344) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 9445777909713082318918) (lf 12416524441) (lf 12416524441)) (lf 131407143297191) (lf 94568200896536)) (node (node (lf 51129237069837) (lf 7674476113383164837896) (lf 51129237069837) (lf 51129237069837)) (lf 12819325087) (lf 140203907735727) (lf 131954281152576)) (node (node (lf 11208532131) (lf 8191345237617185357836) (lf 11208532131) (lf 11208532131)) (lf 7516856398) (lf 991351) (lf 9297969746852769595420)) (node (node (lf 4094009357) (lf 9445624766435030515744) (lf 4094009357) (lf 4094009357)) (lf 1843297) (lf 70927023808577) (lf 7084387492795500675124))) (node (node (node (lf 3489890328) (lf 936847138179645452) (lf 3489890328) (lf 3489890328)) (lf 35738222026781) (lf 504460889471877160) (lf 138548935098396)) (node (node (lf 121508719730843) (lf 140746616209416) (lf 121508719730843) (lf 121508719730843)) (lf 869299194305118368) (lf 70926084153425) (lf 16913170556)) (node (node (lf 99517413499013) (lf 122055320911886) (lf 99517413499013) (lf 99517413499013)) (lf 134155184283858) (lf 1153058410315186360) (lf 1135023664799907868)) (node (node (lf 130854635823270) (lf 140748495257636) (lf 130854635823270) (lf 130854635823270)) (lf 70925010313249) (lf 141304359002305) (lf 1008916280579457088))))))
set_option maxRecDepth 524288 in
private def p19801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4a5c2cad5008d2e0e0de8046970310cc25d4b7f8b7a0f5205bc06f01b602da5bec23d01230234048801296f712a419b4b798a6e111a5bbc3e107692dd6015801296e705740024b7187120e8a5b7c24b008d2db60fb81cf82ba073a21bc161086d2dae0f1805896d314cc5854b6782be004a5b2c5bd0c3501660788058967b0ea419b4b1f87522c7a589c44d06212be61c4865495b3115c27244538036018221bc43708a610a2031c01b03ee018a54bc01b00c52a16018806a8e77162c17082748caf115c18c4655803e0c3a322c03100c916e60438a968ae3009454245638a562cf22b0c34506bd0e7e1cf873a88a3158c228455f8abe15c210ac5610b71081610282148c7b082c58946378c7a18da314c63d0c51190632286408c8f195c32a463f8cae18fa28fc6470a3d2b4607b80c494f30d4453c4ac18aca2b4255fc56915812a461bb8ad88c9b098455f46318ad21932302c6050c612a1e2b38a86951715945454a898aca2a2253ac56515211cfe2b2873e8b8f159c2e34277841609da2e7c5670b9d17262b385c88afb15942be45798aca15e22bbc5650aed17362b385cc80ef083c03b421d84120872231c56908c529ce2b48a7488c315a423044658ad21192538c56b14e51ec62b58a70872715ac1c943978ad60e5a297c52f15f1125e24b87b096c7078c2548a8296c3027c5afc01b00712bae2048aea96bb0e241874b5b82360f5a041c01f007200ec0308063061e020c16881ab832206aa5acc1e700ad2d5e01c8061013204440a8424b804e092a5aac1e300ad2d4e200835a849700a411e41ab807600e412581aa80a3027c01c404f809e001c0284b518b2a0eda0c7c1bb0479061e0c7800b030d2d3e01781f900cd2d36093823c9697000c05c4633821619aa0dfc1bf04790886110863d0c652d2612c82fe968f005c0de818e968704ac5a14995932a249448880d5129526564ca80d101d626b24cac9d901be26525a2c1d71505243600e890c968703145a0c00d00c926de4db895f01c224624dbc0dd01ea26da59fc5bf03f6139a486c0a1007103a648680e901a603b448b490d967e03d4070890c967f24a406e8996967b14c423184ea872b15ac293839496771b9436e85dd0dc12ce6054822703fd2cde07780f312b52cd60aa815104b60c02599c25b008d2cc60078188965f003c0c24b2d87f20ed256fc08715bd2cae17f823301552ca607a8058964f0ccc5414b2581ea0152591c09d00f52c8630d861504ba0bfa58fc06f01711cce39982870e692c760cb81fe84eb082c13a4b1b84c608f258cc12315ef103c57b4b178b8a0f6258ac5bd09cd2c4e2c482749623096c17f4b0f87ca0eda586c02500cd2c2e2b583949613015c4ac4b0788060d92582c5bd080e0f62581c40506c92c06200836495ff00940324afd8ad6159c1ee4afb8ad6159c1ea4af9845a14e42304af78b7a0f6257ac1fd09d52bce17a82fd04792bc6107820d00252bbe1fa840313cd2bb62de861495d7048c1eb4ae986ba2b9e19883b495cb2b8c57283e907ea299a572cae314c60f845324ae387d610041fb8a6095c3038c02a4adf8096012412f80a895bb0474090823c95b7097c0564ad9811e0e4a31cc56705c218e22e5c5670b952b5e13081c495ab082412a821c84e7082c1394ad39246037c4e6427385be09ca2bdc5650af5196e49e80d7134115fe2b2857e8c93192432d4a7d8aca29f2568c26314f92b3e16d8605060d2b3604380a884d703ac4d04207840e02cc1354acb840e09aa564c56504c215e2563c233060d2b160a583048cbb01bc05b463b8c7618f432c46358cba18d2561c2e303f92b060cd846295770b5c55d4aa98aca09845544abf8aca125c2bc4abd8aca2aa255dc19703f92ae629985ac956f0b94272463184b2188e16d8300835706ac11086310c4518be07989168c4318843174ab58ace161c2e34ab384120acc12885550439192632e86488c4f19143134ab18412094410e462b8c56192a557c0db12192ab62aa85ac955715942a982570af1193621284628c57195c31546398b16172a312c6390c9a1892554c54d0af12a9e29a823c954b156410f4aa38416159c2c5853c843f082410f4aa183b607744a1420393f6078c4964201840208c41014a9f810a02aa54ec08b015506960af81a48b67046408a80c9041609d4295823c8437082410d45af8b66148c2d747b18aca153c39f4449841609ca221c5650f610c262b4819f084e1182057c4430a4a1122053c0af0452029a182c309044a0c1254dc81710be17d44314871903221bc2ec88709533097c0e24a97815a049411e4a9584b20714549c23106012a4612e857e951f1594130857e870b096412f815686fb0df42938384951b148c299837a838f083c04687be8387070c11381c68e7f09842be473d8e7a1cfa545c2630afd1ec6131857c8f571ec43d683990f551cf639e873b87321cea544c54f0aed2a1e04983d305ce0e4c29985ca950b0194033804b0092024c171825f0f7d2a0e21684b6950306a401d4a7f803a00ea53ec54d0af529ee25484b68c6319743184a79803e018a53bc1bd009521b6051823c8f7f15a40cd823c82fb05b40be801288cf159c27081a108cd1ef63df886d08f21ef23dfc46b08de1efa53ac19b08c129ce0cd848f0626118a538c08b072529be0b481750025) (ReplayFast.packedGroup 6 0x92c0244425884a12145394ca389f60d7a650c1d700b500e600e803886230d141884c9f869213d41b04bc381ce2f0a64ec11b01f2031264dcaff182e2c3264cc34b181d325e1a48c28992b033463f4c9386fa19d2648c34506b9323e1a3835c96af006c5ab4c8d868e0f8c1ae4c25868e3092645c09b026a00dc644c0a70cc92f560678bd497a7026c0738bd2990f0d24642c4f106bd320e1d3834d066d320600e8b5c98ff027c5e943e787ce31f61d383ca98f70d2c5f5462b874e2f3a181c141060515162a2862b0ca52d9e01a8b6696bb0d345ae4c05811602a231dc5810c7630122ccc5830b31265606b80db12c503a6074899498f30a5c259859698ef150c23d8c75849a157a099c09302650bbe12485410502160c177863b8c76165a2a2c545040931ce305825d14f931c62a6857696970b942e641d185ba139a0e6c1d1039a0cd45a54c6f85ca2fea636c2530ab205ec10f4657863a195a12bc55304ae15f2311c25d0c06188a595c25b028e2caa568c11716822b422a8c551088531ae2e0812507b131a61be86f698cf1bc45458a8f009d319612f823c856b0ad41824be1874e2f82631c01518913186276856098bf0fd41b0449b8092126c0234c5d836a116c0d24c5b8062004a62cc21703760612089c3550225315e0188645062e04441c383ca8437095410d4c558056012a629c40306b520162f288049663001c5984c51863e313e0158318989b02641ef8156989701c408a80c49893040402e4c478366057c0c24c45887e10e429e4c4387c60d8a620c2fb0a3118b61a4862c987f0954055406186a201825a8c34906bd2b7e0c4818702c2086429e40b983c209a405c800303a503b607683e7074e2d424e2cadf15fd1956200835c80c3007c32a8061070e2712540c01b15010c4600e8310987b10ec2684c3b871601d41bc4c398b4613425dcc033177130de09580ca986b021c1eb44538696114a619c031062d0c0e12d83029863022c5854c2f800e2ef2616c34b185130ae1a28c2988060d72613c011031530961f8835c984702743324c2184fa1af260fc3510ca9044e089845283cb079402d4c1b88da1bb2420c2e70b990e7e1c9839e8f531b1436f827b0da51e9642087a908e21e923e8c7d30fa211dc3ea4bd9868e304a503c45709ca07f401883930635084e10988a08f97082c1048a068f93041416147c18f821f3c3e3827b0f951f063e087c9050e1f0a3e0c28105261f02505c089010a004a504c1050b4a0efa503c10505f616941604a05811e004a499c55b043d0b2e499843312d906be1658191035d1fd614f82850fe921261f48363868e0d8a329c54517b1188631086588c6b18d4329484188fa11cc42048478ad2159c271473d81de01521cfc73d073e21241cd884c873f0e7c1ce88469073092c02647a38f4620e441b847b108520e623c847d10711e8e3d387a908ee1e8a500c4a706920cda257c4af066d271608883d692eb25d4502833d12660ce45cd8a0692eb306c50589c506960d1c1a289751412280460ec1230c89282e201835d183a282c5034c1d8662039c1da40d5875203545964c1b9416303c50341e983d2015a505c33f14160d045aa89329833007c1884c1785c607fa60ac0fb01892a5e2ca83b8816f0ea405b42d1822e01920d5c11715fd020600d8a9700c200ec01c82d1010206aa609c3e906b9074e25481d2982300741874c0f87ea0d72123c0df00a906be12381ae8c4b17342e382250a4615ea230c49d0e7d0bc60d08460833b004c578819d047906be0d7862505e13036003800f0319302e0fd812100d13026190802b0cad301e0188066980b176416682ee98071484296838098030aec56a4835906a1ea43d2846d0f4520d6600847b08ea20d2600c84108de20e25ffca8306660d7a5fec34b06bd2fee2c385ca961f0e9c5874bf9869213d41af462d87f613dc1ad46278c4e18b25fbc0df17eb0ea41da4bf38aca12825f8cab3030d2fbe06b805497db048c032442f83ba10ba5f5c3fd06b910be27d84a9085e12da5f4c12307b12f9e12a80a880a300740284be5825a01925f1c01f06a201825f0c38907952f7e2de84e297bb2bfc1718b0c97b704bc57f4bb781922edc0624571805615c25ecc2450abd2f5e0fb8a7897ab01bc5914bd380f6000401c42e18b160b842e44bd182562bfa56fcadf009115c618b8571063106fe0db81be979f0d4c19b4bcd81d601525e5c1f903f608f25e4c12d178f04bc11e4bc586ee2c2a5e1c3e717112f061c68378977f05c40094b4d805a00bc11e412982522d325dec00f03152eee1c78378977300d411e479d8f3a11f43ea4bb785be18f25dac25501592ece0508b5e97630f941d94baf80de035c03d4ba38aa62e8a5c1c01717052eb62a9821c869f0e241a74bab82462bfa5d4cb4f15ba2bfa1a7c34f089a0c32279c185031210fc10e44818ade13cc2404ba7802201b40c2821100f92e960ed8b6d89562db256cc50115b12e8e12b857a974300440c44b9f84ae0872321c1d700ad18fe321863f08692e7616e863c8cbb035c32e4b9b81e201525ccc1db00ad2e5e0888afe972b167c29e4b9388960c422e7c2e10b16173a5c8c42508c12e3e2fd85ac80c70d5c0314b8d80ca00b411e4b8b8ab62b525c4c3a7076921b6052886c970f0e4404b4b77874e2dda589c357003e)) (q (ReplayFast.packedGroup 6 0xc445441398c260c12076c0391275028616d85cc8073034c09c80a1007206c41a480ed13aa0d042b641b1814200e40d8456d97a628e20d8cc29190a2752076cc8711f900e601c80ed17b2273a076c8e7007203b40d889c91902273a0d8c3cb185100e647380a1036200e401880ed13822cb4542812b132622a41c383cf07a60d044e683f50e0a0ea41d083b309da13f42b6858f0c2a275a01cc03913920d146088387068a15841ae84fd07be2dfc4eb4039938a00e46148345144a2c140958666938b13f458141b1814200644e280311992335c57880ed11520e1c1c88341139a0fd41d0856d07ea303c382833109da13ec27e83b313a2275c2c78595031e16f430b89c705f206c24e2c8e7138a01444e449c5868227141a28bd314352716486809b981e286a01ccbd3013600e450d48e791ce2714076c03101da22a24e2c9c511cd0cce1c38332938b30ac47840a193a6028464b8a48814323ec4e980a108062434510803111520e1c1d148a9862e0c6c22b832e914b117c18d489b868a303a447c09f074521ee0b084288e0b0fd41b2463f8b861632228c0110319108623781cf884218fc2284139928604e464389448273248c4a18c2b12722c1c61284ed09f613f449f8941128e115c5ef40ed870e100c19940d382721c144608015161a2bfc0fa811101a621ec0e788a481a723044548b0d03ea2bfc44d80d302560d0445d80ed116d034e0f0889b111e034c0e6c269039921ee1a081eb116e017407e80b7111d1c1643d813982721c1449d4999816e289a3d5c1cf13e51c164e587051452272c1a08bc3144d1c165e88bd5133d12660af818a866702741d141b1979601ac0d28bc6827300941998aef002a04e40d889c90f5627041f8809913321c1424c4999804a00543d589c107e202644e48345112e2bfc5a78bdd138a021c192823d04c6096c4ee84ed09fa275c4cc84998932273a4cccaff02222f444cc8993016e27324eec35b10920fd420089cf139a275c28389988fdb044405b47ab965a2c32329c3a9140112661f48b7087e301245c1832486c714dc22041b189320d8c27d84fd13da0fc45868aff03ea27e404389dd039e06c21f8c163138a01140d8c03715fe021c1cb80a9068208fc12a826307e2105c1be87ab036218a4328884d0ca61fb24f6c36309fa13b424c8be517a202a4382826304b627b42de86171332163c2018bd513420eee07383ba93db2f544d549998b7a101c30e436393320f2c1a0836293332f442018667068a0d6a382cb0d17ca2f6c59c466797aa267224cc015004a011c02483251706126424e899913da2bfc0498b9708661c54382839d0ccd2e5e61289f693db009400a8049008e0c944eec015004a2f7457881be933300540128af1133126c6038801293332f6c5f281be91a30824106818a87970d141a38a1c86c70d6c1b183fd146504e65778333027227741a288d113da0fa41c4834113d20e9c5cb83ca91a32f4457f899902220d0405b89e882730ccc5778139184a28fa09ccbe517b6338409c81bf1856234209cc025002a011c57f811117a202646148403068a04e406789b099c72f945a24ce1864a271266fc209041a14a429c84410315337611b822701512d160dc81b304792cb60fa81ce95df0ccc49c83451852248a1d2c08704790cce01283a519be005457f8b0d15e215c41908aef03ea0ccc0e789c0866707d400a89f9039e100c27d835b06622cb41998b44965b01740668341165a27d24fcc1f513f2073e25481dd039d314e66e89411812314a593c4a7096d0e9666f8aff074a2bbe4e98bd5134e04ac51f8bc3068228da05cc3a901c202e2541c4fb09e2291a1d2cb0d15fe044466889c506422f740128aef17a22f941d28993016e0d044e643a5874a13ec5ea89a4874b100c04e8bd5074626941c3842d09522a0c25a83a5193e0c6c0f0858f0ada15bc4d481a109c2266c4d584dd047a0be430b4aef802e2bbc4e889cf09f62122577caef09f628f45e1834114692bbe2018bd510920d6c51e89a3164e075c0f0805d01fa284a1f8c3f115dd337e4a1892319be314e4a284f10692314a66fc923128630244a08cdd89f62c1a66dc2dd03fd3366008818499af04bc0fd8a84968304ac5a080ca99ab07ec097806a831f06d40c74cd380e2032a0d2c4590349305e3228c17180d2716012801513893346012801715e1333e01280310655265e06b80e301e2265a5dfc183177d2e860048ba0999b0824106818c97cb00b45f24ccb8ace15ac09183dc999315a42b580310635331e08b80c693b303c407789d899730d2465c49ef87c60fec4f74cc58ad20c6a661c32500952f3e1d384ab179d3306104820b058932fe107820b0191299e1f8840514cd32f60958064997706e4023436387e20d8a65cc4f706bd32de1a48c0e996b155410e4cb3824601a2658c217030d32be07c8276971b2b745c64cad8ad6024c11e4c79857e02f41634bf38ad22fca635c5b70e3d18ee2ec863a8a8b151c63c42ef8bd60bba122c2450a892e1e2078c6a95f30d4457c403380662e1a181c2d90605311e00b8c4698330d4460c4a0988222822600c11b15ed2c7e06d8b1e95831824560493384aa24ca548c555180119362b58a908a9f153c3264cab89da2ff2654c7230dca17ac392465586961952653c1bd009d2ade55b84e2994b) (q (ReplayFast.packedGroup 6 0x31f61c483e118f91e2e079878a99f7043c0634cf980560c64212804a97b72f6c5fe4cdb997a04ac5a0802f19b601a225cc59503c212e267bc12b07b12d962078b6499eb096c0554cf3804a01aa213c19f084e118a313c2050c4e06b240fccf3103e204c2f18862903f17842fc881e99e717d42f985db102d0226043808900c924464a580db122133c657286f699df174c3714ced80ce0b8c0324bbd802e2ef40264ce1802e06241298b45049626c262dc377011e01da5f5c2db05aa16325eac03106312dd61348b1e91730d0c43c833f11712d1e2bd84a095cf2ff444548c597de223244bc20d041e316a07dc0fb197d1d8645f8343112e21e43b0873700ad1d861a180ff03da1d8443c88b9973622ca44bc8bf068621e439e88a68d871b3c36182870e191dc636586bf04f61b623b0c20b041216a408282c48e6f076c450473583da0afa399c3fd15ce2faa393c1ed08762d1a35ec6bd0d920a1c3714661802a0dfe106820f16e903fe07f88b919c20f7c64740ff81fe225c29482230a7608bc1bf80a9184503fe67088970456088c2038307118a02743308ce1112e088c11780a901fd0ef63b882870ec103fe10582090e4e229c1de82c101fe1cca1dec3bd197e1cce5ea888c8e4f082c10482ed0e661cd439b8285077a1c9a330c897044608bc10480a9013a1982670cce110f233ae570889699d3078c45f4ca1857e03346504ce78d9e1b0c13d86dc99cb19bc336827b0ce133861a0889711660ff4294853b07061bda66bc61f0c3615d42e0823c990b16544cc48e784aa239a55cc12b07ad2a9e09580c486c313ec1b044b783ba12da199c321066630ca4d6c0d7135906761638c790211047608e819c94cf149c55c4a2580862892532c0cb018a03e413a4a6389da0d7a530c3fd14cd0ffe1ff8a60907f29945e18a628a5714ac55347a7819604323d2c7a5108620fc23a87a68aaf19ec33885e30d0111162ab837b0a6e1112581c18717422c0a626c0b700de0ea40888c4d00f53156015831f062d213642685e71095312604f87388b6716cc0624b0f81ea164c587482d864e12923ffc82d0bde1ffa5afc321062d04de09b8b5e8a5b14b41bd4c1585b6139a608c209041a06125efc31f18a92f765cd8a0297b729e426b8c18978f032403a853c8f3308243cc4b3b8696328a0d2c02f034916d62da8b3b0bbe179438549b381ea03744d94975886610b44ba4ba786aa0cda5cbc00f001601225b8c55915a90ba608c82e8967314cc2d54b2d801a0c5a593cbb907220c6a583c0ef14a12c0e15480c895ff13f45fe4a97881a0dba277c43309de2c9a53bc5650ace1872512caf110d927b60ac808702a92776149869e9333129c27884b891cb104c1b745558c7a1cec30d443d864231521f8c43d0aaa061a01eccc9119500e601c8053133200f44fd8aa111c900f64cc803911ca075c57089d307e223ec04f8055173600f406b8a37034e269c4f689dc87e326645168bab07e228fc04c80a307d20e8c0ce8389144127b60048ba693332d5401c419d804a03b400b8bab199233440ce48f1804a03b45d448e580ae00e245dc9dd133d1eae07d80c68f170e9c54b415385f603e40a942a585aa0a9431e464988f61e2a232c1a108c90856324821483630d240d8479984a208f2329c01714ed136600c8b02839b00c418c80b5980e068460b4039839a02d401c84d915a2267a0e6c65309b207340038019016a1eac03341cd816a194c3cc81cd00d21eae0fa87aa839b02d401c84d91606283c3cc8653068201a40fa8a2701c207840e64799822213641a080b51331194e05a8a2c89b302d449d44af813e036c03d435b88122c5a0dfc4df09c212820d8c4a709b102d601c89ed037e194c0d88ad1068222ec1a08ad1016a194a0d8c35b0f320d1c1f481b1074e212425783b283630d0401b888f070e0e240d88a1a8f330d045688a33085e268a1adc34115a202d601b8123183a0c9c05a83f506fa208c207879906b613f41d489aa8f330cc41a283b30b22289205ac34115a2268450d834509520df404f806f0f320cdc05a807a8ca72b441a089a7146e10be1fa80db15d10ea61d480db076906fe01c89ed037e10bc47888fd15a20d04472865311e9280658583dc91e32eac1a08ad1117722ec64689a30ca6290245dca33134228e41d58a00885f06fc47d8bab0682292451f8bcf146d06fe59681bf15a20d0447288f5075210bc01888f1068a2dea217cbed11ee0d1c5bd41bf98162d3c00a802515fe04742178341191a22dc459886d037e2c1c023442f9756009445d88b910da06fc1f88a3d085e27da596c8fb06822bfc0d58a37022202dc4d341bf90da06fc0234b0d946a286c2268a38960f22dc4598a35168a10bc4fa4b0383d6312257bc3190c8a116c090811d13f306fc436804e93db00e44a189f906920d1c4a2893f024627b449e870509fa2bdc4a349ed93da251c577c4fd160127e601c894313f2304c49f49f993f2303c49e49f993f232144a249f993da251c27e8b5293db048c58249dd822e30524e2c5590439239e5c5821d0aaa0efa0cecc070c8a048456e819d0342199e326831a87e30094076801707e2011c66486450366334456e40ed802e029465d40d385ae0c0201cc0d30072199c07648a98b2a12a425d4667939623cc1a08bd3144d15b6253862a8363) (ReplayFast.packedGroup 6 0xa8c15880ab0f6a0ec41da80a88787005c598804a876b05340a082f310da0bec06380b387b202ca1d8c0ab0f6a086c15982b105462ed40a6814105e60bec06383d90f3202ce2b2856b0782224c46c80b307850b3e46d8941035224b210fc68d0ce902ae61f82cf04360abc055893302be005c0c440ab84360acc15784d10156183c158834304aa08c41da84ed05460cfc10f85050a060c1c0a080c707610f6e06d83da87630ec41e180b30cea1a341edc0d712cd02ce1ed84a3016619dc2f4867e89471b5c2f486ce87b71a142f4868a878719f436a80b30d110ec61d883db07861bf21edc68d0dfe19dc2f4867c876326f438289b4843f086c15982af04aa02ac05484d106763102055c21b04aa0acc15784d104620ed4167850d0a1e14041838141015621ac499833f043e148c2e483d919e102ae12a83b1002e02aa1d8c21b05660abc12a823109a2143418381410a02143c1da82cf1266087c19f85270a46154c2e480ab0086128c22d8c3107b633c2167c255059e0ec449942cf84360acc15784d103360cfc1678c3f036e01143078a350de2306c37542cf84360ac41678674876b05343098306859f086c15982af09a208c412a82cf060e184c34642cf84360acc0a6868c8437095429082cf04360ec60d980aa859f2acc12a8bad0761081e167820687632e2c37f82550a4208c417f814d17161bdc34182550a4208c418085d105fe05041da8b8b07621b343cd87f9059e02cc1468583159618dc32c821d0a7e1662366c6830762095429082310602174417f8141076a2e2c2a087970d9a11ec3d0828d01d51e865c58255138a1fda366c5d10762150463a864b0c8e1b342ccc28d0b311e5e3cb87a1059e02cc1468583178a1662341c52104aa08c417f8147171619d2126c67f0d02174c33e41ad849a06440d645218d062e2c2908305028e19d23cac5e90bae1e52290c2550412148411a8af301511e062348463106904e60a681388e0f1e143c0847b0e911a0e12a88ff019a148416c83b517162acc34680c7019a239c341468d91de1bfa341c0eb01b226821e3c0ef01d50f0e4dc856f13790f061e383c30d1a0f0434143c5936e284a1e1c3c3078a1c1a290c2550a421e6249bc06503f9246e12a88fe914b00d445247918bd21e42488c91b129a03844b048ff829a02a2435c15f031118be317886b01e226b2435c62f1221183e3078aaa90d3037407a89b88e0725340788a50878f1c3c38183c70d091ef621d84a48f6b159c16d87988e2f11d438b471988e61c62290c521043918be07780d90c5d0e5e1cb87bd10d61ed443448ef87621bda42ac2d504e91dfe0178064876b095416a821d0a4609d20ccc59501e61dfa0cac199032903ae0758a1310aa28441da8c8d141d0ed60758a1310aa28441d383e1076a03c44d5485586721fbe507897701d71fbc07588ff141903ae07589c7183a1fbc4c388ee8fdf1fbc49b805713ae21524dfca0f12ef2f6450947ef81d6271c1a08a11137e25dc5d58ad10fde284a4dfc33d141e0d2c1a08c0f142103ae0758a11137e283c5188c2881d703ac4df8a0e88bb137c0ff40eb87fa1174075893688bb32644bb835908b928ee1fe80eb81d62ba2518c359069625dc4ffc33f0071275e5cd833f142126fe57089ab867a24da4cdc3511725261e5b0897691ff01444774867956e2fea3f7ccff13351f3e0128b4f0092012c676808918c91eee1a58be3183e0f0c1ae4195832a004a2afc54308ee157a3dcc0db18991ede3f7827b10291ed623987b8872f0e5c3da87b708da1eea3dac47b08ea219a1cbc47d08e211dc3da43158c9a004c18a8095072d09a650b8269137d1f1e08f812516890a6616c83008037006c51d8341128e006c51d8057067e0a6200dc01b0f9e290a00dc7c711fe27fc00d48ff93ae23fc19e8a3118f60ff44c383a917a226aa47fc9d717a623fa4ffc7c7067a28c45d58c99130d1f3e5e189d7074e1f1c5bb80db13562b444c38355066e12a41a18a4a803723fc3e38bd313ae31fc06680db01e626ac50b811b15a2031426c898700da006c4ff47c79736251a3e1c1fb00d50a660f18a4a85230a4414c82a105361fa214cc2910f9e0a7c3e14291852a0a6414887c6978b18d456547df8412094c11e428b853a0a2c3ef4aa19542080a3f2c27d052e0a3c3f240ad844e08dc056485583be21524f7c5df1a0906960da81a485df0ff44f742c985920bba2b8c8970ae110a621c842886b704941ad408f811e2f1246ac76111a9020e1a8808295bf234456f47ff8ffe20c263ec4db07a912be03784ae98270d3463e4b93803e16f45c984e296e70d2c6094859869a304a42bcb4f18162e3242ac1e3142911761a180388853058422e8428901f2adc0fe401b80362dca406c15119ea0552289c3230a262392405c80b101a203c2f78858901b17542f1880c9017215440585d910ad12c635686b109621aaa688cb0b0a6e118a412c37d015e0b2c4124d0f80120034025400b801e002c0254d0d99da07fa685c53b1615341e0fe887385ae0b8c0ab48719952342c43888731a0d342e2ed85e30baa20723d8c5370f61342619e833b03e521ce2fa85df10e5341e2ed85d3103521ce2f588729a0b174c2ee88149a0708bc29d8392926b096406942cb859610b421889349a0304445f14cff87c20ea267ec37d0dcd)))) (q (q (ReplayFast.packedGroup 6 0x46c063464b841e01d46224115822a334a323c4ff0035039634e80e50d151906328863109c5182e2b485650f49151e30583ae8a771a3c29d86ee8a8b1bb434784730ddd14ee23e86f08a3b08c42318ab68967171427340ab8a7602ac49e443584b22b3a0b2c1650966151c23d8c770c9e192c3208647086a14742a2469d93b21a2c07989288d2b27341fa89ca8d1b039c49e400b8372005c027800b04aa0612345c68b01c6039c4a5468b93b22492013c027136108ae12d82d7045608f404583dc8d130b6416b80688d0f096418042af84a20abc17f468597720c6a313c0d7122d152e5a6806a82cf152c0b386268d07094415783008cb315a40d0823c8ca3138c0d084e68c6f109c00946298a02138a309c9750d5516c642d885d0bd620422b7c2fb16c91566550805681af035c29d455390c621942f5881681af015c06b833f0aa50d9627683648aa7078c4d3453b81ae03c44d045398b461434268453587ea327a25bc25104b2062a1dcc4a9096d0cd6079859507720cd425a452f874e16445d84311846208940e2403b874e2e9a00ec01d007611cc18841cb80de00140e58b1e8a5301841ef8c908a1f0e2c18d450599da04c222fc03508be0c6225dc017037a10f225cca0b0151124e25484b8892313c462f447f8b3a14f2226c417083e111e2818b14888317ec5fd442b82822b321d7c25d0af10e961718b7c84570b8c1d242058a920a4c102422385762ab210fc5ff05660c02109c553173d083605e8272812b025450241b79416010a014c1b70052009c4fc41b78092012c0db886c84170d2c1a4890a83e3027c33241eb88ee1bc2083c0f116ed03fe105820f186d03ee1d383e3076d020e6518082808303ec020888a81f703ec2ac404180822d8443a404181f622b43b08107114203fc45e84fb002e12b408185390a5210b42208cdf106e010457840ff820e228400b80fb115a1d8407f820d041206f41c081850856075c10f834109b222cc45488a681f70cf443c8ceb067a21e40f588b301f623120f5c33d173621e20f0c323152d041e08381d702c6078445680ff0ec212b401c843311160d2c254835d06be12ec19b85ed075e006c0f887cb1165078608381d70add0776218879e820f22e445f81630a7214a40f58879088e077410484330f8a058c2548b810426163c07581e1020e33020f5cb59117d0786294853b06f61f6a081c22b117e088c45e810303ae113445081e303c221e4075801903d6124c608444d8a6a08ae11188bd095a143c24842238206075c30985b10e6e077c256876108d208b41158223041a082c10488ad01d6141428881ff118611340e28875030a061c00384bd057e3304183813d00d6018c445444d88d2184c2568761115a141429785b10206075c39b84ed002e31446088ccd089a069c215847e8c2716c467481028b6311a431486130c6e040c0eb822d0446078443c88a101d616c40e2833d18c603fc456463791aa0cf444346298a6a184e1a188788a6b14d445f45b18a7214a41048441030d14d60ee81028a1310245f441038ade040a0d6c541035a174c314865118e91136461844d115507ae00c81eb19990e0600b88d0848b09ec1224103870222b43b084ad0a2e142413c85350a5214ec0818613116616c41c181988c270d0465f888d01b218da081c381115a1d8425685170a12230c07f80cd0c2622cc081863780b621e2309cc850ec1142645680ff01d61f2c17d88b30a12230c456876104160824160858f13311426080805910f10e061c085050a110e0645f8381117a15bc2768bff115915be19e821e8ab300e4284c4ad09231d8445643bf8d321a542368692870313b41c08ae70a02142401c43818a1222b21bac6c704f61b5a10fc05710f1086e200801a81671c2c38685d30e1d017647a80f111b5010e61f891b0086086c15882a3056609545f3814105e60bec5528c6d0306017410f803f0165087e1df855907020dd45df405d86fa082412a821b05460ac45f3814105e6010c552818300ba246c17d82af18c631b4159801b043e22dc49e824b009618dc3bc8613092228d42b7867c8c6f035c06389a0816708240258d0f0052092c06187b5016518d638b871a8c27184c3c985ed0f1d184e2f987908c1f174c34e459985ae0c1a296c93d0a43076c4fa44a385b6172a103c2db0c060c1a067c997040e245c06789288087010c61f43b1928e16444a1404384360abc02189330ab60ec412a8209076a02a4179852d10d90ed600b83b48087095402180a8840f039c557404384360ac4159814d043e010a055c0db121d010e10d80ab040e0ec4021893d09b2128a021c21b00860abc35240ab876202ac10d8be7029a0ac4159821f146d128e0ee89f4840f246c10d82af0d4e086c15882b3043e017402183b10156086c15882b30dd219cc37982070282128c25986f889470ec405580e313d1081e15882a304f2081c25980c700a6128a103c7150da21a1c2f485410b06081c31a8598894726544dd405d8aa6086c12a84a30af5010e021821b055e1a9a021cc3f123614841d880ab04360abc158804300ba28dc0f1893c8a43086c15882b3043d128e17d80a88763246c61f821b05620acc1df8933055e005c1d883b5836621aa1d8c21b05620acc15182090f6a2f9c0a082f310da0bec3d580b28157082412a821b0566) (ReplayFast.packedGroup 6 0x24e2470c05712a9229e02b8938883b0c1420e88a691ab015c4a448c3885e267245cc01b144e2c3c51447bb81e21eea45bc8a5047922d620a837d19e103ee2c980fa8c8f191c5fe45218a42015a459c901193224f2458c98d1932295a457c63109d1226e1148392906f05ec407c1ed10b2140c2d18641058e0afc2dd8cae8f770f945c441a1881e140c58a85bd11c20684683476f97ea24623a7c24b00e6004a2b7c2fb0829070628185a30add06560ca81c08e9b07b4658474b92e225f45ba80ea87f71ee41d482fb07f6006a38cc4170d2f0df457288228c6b038448a40838be61dba030c083000a22bc34b80410e322e644f988f112f6018457c8a2880c3001434b80410e3222bc5cc89f311e225ec03086348e33001457089ca8d2f001402888f28d271e4c56d465b824a2c5a31ac005144e2e6c041c005010517f639d84e68ac32c9450745398bfa2fea294c80f09c906a60d489fa881318d423e8718878f0abc17f825d068b062c213839686171d343a584770e9d09b634b869308ee1a620fac10f01ca324a0d3c5bd08160f620adc2310c622ada041c3431275007646a8a44800b014400e800511850076002801d06b222e200ec33f02b607d444d801d0812058c1a288b5146e22c4041401d8a52158400e8409116601541e384ed00aa03340f684d114fe069c581865a83eb226c00288f482b7056c0fa83c70a5107d60fa84ad068a0d6401c898683eb056c06687610a5210241ac830b1136252c0f681f50ac213b400e84d10b4614e44be88b701c6035c4318b031896331c136818e8a73006c27f8a34803b102421d801d146907d600288b300b900160028b550a5100160fa800506b22f6c47741f5867e056c002852901de03c448d8005081228d421d80eb03da14e44bb415b80aa14a2068c0f1160d02c66868066800b001448b835911de001619f890b0a5210243dd81bd002e0d1421d80d1003e015402b80cd03ae2e840c4815b000a29e45f18c1903ea0444058844b06be13b406284e513510346294895f0f761d8406880eb0e7a14a2068c409037a10ec2808bf30a520c2c0f6872710f20aec58180d110c623c448440d18a5222cc09a80d100a91eee41b833f148a20dc483833f1492158427f801b13261eec51f4907906e0d6419f88ee906f241c41b890b8a522e6c51b48378a52242c41b895f973628e2485c529115b2e6c51a48379136158427f801b106e22b2483c30b1856218c483889b1471241e3b08529120e24265cd897c920f10244788c61108d238628184e28a5330ac29448818b86158a42cc1ed132114a645988590a520c2c4318b7300c224fa42cc859095a22cc1ac803912012166294835911660cfc4844529916624f464c8051116614a4185886308120d1460788831102241c47888e08a5314a445988590f36158242cc8b3128514a64cb895f1166242c45988590a5225aa4cbc95f17ae22cc48049958012309a4afc0510616218c19f88b3068a26544cb8bab12bd265e45988da932b3234459893c9327340458249918a0630e23e1c2e70f85222e14986be8813102444588b31321222e204830b111622cc4c9805111b5264e5d58bd9127d264648087bb0a5224fa204c40911660cfc44d852d8a5a015a4c3cc0f12f9257e607895e921300e448445598b36185a204c8b30ab10186204806092ef32e400d494b807226424a3c0750195249639d80c6923713d42b049178f7614a451f48ab91560d7247fcc87130923be01c898291670d0445948e780e62d1246ac4fb09ea2922459c89b11aa12b41ac8039116625f246ccb311985235644d8343146d2346194868e918b0ea45ba87b907f603ac17d801a91871eec29488f6917f13ec51b48bd8b8a04941ee48b98072238a459c529115b1eec51948ab87be2d5a454c30505da1b62453c76b05db006c17680ea9143009c11e4893811e032a446c09507b9222e6158862910b16f420b4863910a2d54431488785de27aa442c9d310c60cfc3fb487983da30f243ac0731889218e431892290d71cf4075463381d218ca433c41f07ad219621384ea90c70d044e4834506b21a541ae48378a06266a41ac8670c5107660ec8b6c902f2f242a547f992461fde5cd89cc8fb7166c5ca448582c206320cdc19b090a18c23e5c03912fd1f162ec85df0e410a6e14f829b0d610a1614382850cfd1b16369867b050a1b120cfc19f0346004a241c4830c611c4e389847b0e3509ae3d186310f49016e06b805a81a31f14068826a8f8b2b4c4c947b585260812310cbc31109165e0cb84e484872f7449742058a920814310859682cf090c0b347ab9576139a3d0c5870a9a2e3a3cfc11b0c5d1e6e27889448f3307dc4bd479796ea267a3c9c229046e071216ec2dd126d1cce2198a2c845f08bc399445d85ca117210fc2db043d0a2e14b828a8f23098c54e442b84b610aa103c25d040d06960fc81a48ecf00d462e45478a9a151a104c20919c11cde53b8cd6807f00fc512473384522c9a38bc0e70e650f3e16a825105460c02098c3cf02611bfe155873a8b5715342c385aa8dfb0b5c60a46d785ae07f21e8c3d10c7109061138a92840b09041024569886a09642cc84ea847309ec50b42358ad208d411c856715e91b460b7817f00251b361148ac68d3b00ac5af43bd877a09ec14987668d170df41bc464f81f2)) (q (ReplayFast.packedGroup 6 0x1d7c31781d1038f0ef407540858342140c0428a9904be0c4411680e0810b140c0d08245108e0b740a082f505fa19143b28bb9010a17fc35e408583b6140c12282f502822cac0e38713010a010a0e3c1db0eca1d6c0e342dd83b6140c0d0824505ba04340a4813b074a0efe54887f4874b140c30f861b042616fc2dd899514c90b760ed81a105ba167c56a87f485bb12b428181a1048a211c5b283bf074a0b74197800d0c9a0c5a1d2c61f13da20743c888a485bb050c06281c6848b039408786790d2619ec334847911f227445e98a348343140c42381db0342167c2cd8205002e00ac023804903660df412287e30a520c4c0dc8cb5002e211c21484cf06fe063429e801106f1091628181a10b36076c10280170056011c0dc8cb512d6167c024846101ca043c12285ff0e060bfa122c5d102c619e433d86710cfa19b433784770489083635d894a83d71bbc0f586ea840b0df419786e6838f18bc4c941a18a06211c0ed84d1041a005c0158047009206e40d9837f14de05a40b982050fc614a40e381a102ae054417a8597004e04320d0c50303b606e40d98529038e06841ef82dd029e043405f83750ead0b7630387aa838f0b8c0e3420583b605cc0b4801706fe06cc0dc850301ca043c16e83a508c2148c4b582051692180c381c2d709cd08162e881db02c612b410243a58c3e18542df8b4885bb140c423844d082e0e942de87e4841b076c28184d1108e265c16e820d02e605d43c983110e0604343ac822d07a51d6656b820e8e0712b40ac83bf0b2d08361978703021a0b744cb81db0a06211c22f820f042630bc106813d05ea180c38a420d8a06211c4cb82dd021a117c107821302ae0834300420f8c3e185409e873b0196334c1078af28e070b744cb8503108e12b40ac815105ea0bf41df84b7865e117c4c843bf997e0efa16ec1db0a061344197845f05ba05a40b98175038a2b5c25b86170e7618061ba80ea85bb140c4cb832f08be103c0ed84d103ae1c0c09f814b0eb221841098601185e0dd416e84e690c30cbc3d187f08e070cbc42389930c5e034465f8c4b0f462bcc300814f09ce0b8c08b81fc81a30344381481d8c36187c2df8b1a88a30024228481583b6133c409cba101951fd626781868fd710a41c0853d12d6251a3b2c4ad0ec221fc5cd88d281e7283c5098c431316191c52840d181a203cc4b0475d917224ea13dc76d0eca09ec3ae47e186fe1df6423859f0b3625ac5e34553821a140c0ed84c71742032c39d83d915ca154c00d477b898e061a3a3c37d0fe21dec3be847b0e8d11d65078b01142d0a3623a87f50fc20a343f547c58be617e440e478996ce1e1e065873b12d6139c13881fc8ebf00ac2b58017189617f44ca8b4505c6244406345fd818a03245b38ac30bf91d6e62580c50b2e26523acc3df0ead074639d81d108911d5e5078c8f14251d564b78b9b14d116c62d8875510c217d440a47558bde17b42f388128e23015c4b744758eee1d8c143875a877f1d844488a0f16ea234a1dec3bd0eae1d7c1408758839f0efc23d84750e21064e0c981ce8dab1b5439082810dc11a6e65487c519de1b8214cc1510532056234cc56b0206053c43983cf0c7e14f2307c69b0c1e1a62134c6690cf219bc33e867f0d0211ec13447498cde19f433f82c90ce11c1e015894c835b1d243c387850f121c1c0d68754929b136c44bca87063521ce1c5831b09b60f721e0c8730a06076c21488970c0a04f427583d914e20f023dbcae50f6d0f061e08ae50d86284a44bc157041a0b9c1ba88968f2b1bcc37885d30de90a1633f87950ced037650b80dd0509154e2a989ef10c21764409456b8ad6331244bc5b5142d1fee66482348b6b16d465447f180ae25023f3c057129915662ac8b950c2d1aee35d828318411aee35d828f0d911f8e44b88f08f6f1f8c3db87fa8fc71f8c14982870fe11f8e3f182810fcd256e36f86e10bb61b9249bc2e301962446138896a8e2b24dc27347138da213421e9c22702be03840c5426d84da1c4c23e84790e2904ce656813307a61942434cb4f17191af632881fd09cd0dd635e837505020a4c35d48118c3e16ec5ca40df922221a44d780df14a118d631a8a0e8fe70cbc22f40e18f2603840e242858cda0a14337458385ea034c60a42058cda19bc33f8671077a160c10247e985c617143f242e385ce0b8c2734597908e1a1c17e8af301c31efc2cb40dd81ba03844b340dd81ea03744de4635936618d44ad478d8b7a103c30e4649903e2a6c42d85df10210386070892086170c2c3c6847d0c911e363c784790f191f96271831307b91f0607780f312cd0a2e3f287c105161fa414187f28fcb0bac3f287c0932f03940878993865e19ca4c8ccad17720c5a443ca61110d076e1a181da931b0d1c1f7835c930f29346468a1292ef0c9c3b848e39932238a4b5c73b03a209d24afc503167e2c82134c5d304d124c62948237072622920edc33f03b5090e1738bfa83b724c40ed824292971a7c350827b0d4524c60ed852d973224ea0edc33f03b6252c29689309297076c5cd892c83b72e640ed491b8e12179c38541db927a32340ed894b1236307449f491b806224fc4918cbd1235252e64c89008a0b1414032491b81aa243a0edc06103b6246602b80611271245e1ec873b19f5242e1768670920f309450e41db83b6) (q (ReplayFast.packedGroup 6 0x2ac409c413b830a098412c813990e2185c00d4119899a01da079c0e9038d022e2e9885e810b032c08a8119168901de045802b0ad6076c00b808501e60684109822d196a0874293855b098e01dc087810d027205ac0098027041202ec09d81cf028e2b141ec839e8277136c2e286668273076c0458017010a03cc0d084c700ee043c015822d196a084c0238147027605242a94077805608b410e8527196a084c00b820d02d6004c09c807718b608cc18d801b0602136c34d413982d600ac1168cb5042615ac104823902720f3c16c80c684731c1c492420d805608b465a83b50426005c0238ba1041a18bc1e883a4841b16cc56680c4834303cc04581db010a06840c38a8f041a043c08684c303b6005c0c68011030e06e40158239039e051c1808beb158a21541e0804884731c1c39d80ca841b130c0ed8017031a00441da818703b606e410683050c0a0c045f588550b6618bc12680dc841b13b40ed81390e76083423a41a1898e03ca09cc69b034103ce045802b03b6005c04280f3042608b465a821d09a2148c0b9813912d6011c136810f0292051c3aa85b101d61b542f985e90e3908b600b81b904aa011a09cc21303ae05cc13680d10e8d03ce045802b0ad6076c00b808501e613440c680110272043c08687e304be1e2209cc1db030e13445548bb70c5e0744335867b0cf219b433e866f003617cc23b828314a22ba450740f383b6022c00b808501e606e40b4822d02720434267802701d609c41ba422d860a160c3434139845a18bc0e8867b0ce204e42fa85ef0aae19f43d0867e845b076c0b481b9002e00ac2b5802706fe2d1413882e3018d04e650b87c119c903ce0eb81db0116005c0158085008e2a2c13687f0811703cc261808b0eca0c44070822701e6021409c810f021a097c322822d070905e64ad81790bea178c391422d83fa139c29c8587079a29941978b2c8273022c18880f30c7a04e20facb37141d05e638d85df0e3d04e60458765062203841298085151e2a5409c862f0cf619c433e866d0cde17d411c41398116076c3b2831101c2094c07984cf08a22eda079c08501162a3c54a83bf01e503ee35189dd0d6103ce09c810d021e03ec276808501160c4454a879303b61d943fd84c701e6032c0048011031a1fcc3ef40f38176046c08b80f306ea094c0b581791772004a09cc0fb010a022c5478a9503b61d9425681a10d361cec09c862f12161d220d0ca170f820684338867f02e60a4c33641398272031a0d0ca170f820506338867f052e19aa09cc31103b61fec26380c9001200440c68253096d03ee0458765062203841298261044e021454a80eb06ea1cec13a84e710e214cc29181fd0f820e0c018806504e602f433a40c38e3a1c6c2f586de811702140ed808b034203ec54584c3045a2cac0a08139166a08cc16d82d5008607d44ca80c2845b076c04280fb1516022c0d0822d021a04ec1c08ba1077e032a16ec6cf0dba0a04386422d81f6076c042808b03420e040c38ba104260e9431780c50192050c39d85b505b903ee04581db01f608b4134c4c517e108b607d81db010a022c0d0822d021a04f4263818717420f3c065422d81f6076c042808b04d208b43bd83d1842609441e7830105b607d2134c1db010a022c16c830104a21dea0fac62f04d103ee0ed8085011607d408684c301f60e040c38ba10196084c1dfc73b039f1a6c00d40fb83b60214045810d098603340d080bd0236131c0c3821301d61b5400d869b09b6073c07d430b8d4617ac35841f58116130c0ed8085011606840ac814f03ea084c1c08ba1074a18bc06483d106150e9633886690cf219fc33e866b0bd605921c0c4c701150c2e34d82dd8f82285a0fac1db0ef6022a0d0c30501ca043c33886690cf20bb407584c30cfe0a4c33682130cfa17ac23d89f08117021404581a103ea2cac0a0814d04b6160c59a41f58342076c16e83bf0342021404582dd0276191408681db09a20cbc0fa825502fe2a7c3c4427192d6162c13886510a550b760d08085151609b406886710cf619f42fa801a8343021404581db03420b74086813d06160a9440a430b84821344185868304a2160a185c995185e032c4b5858b05aa1c5216ec1a1010a29d413680d1132508b606280c7079e26520d0c0850116076c0d0810d045a097c3fa8aad099e1624409425f85c6046c08b8bfb048b194456184e6845b068408680850116076c26881d7065e07d410987a30e2221c439d86cb0fce1bcc14086d883eb117c4ca8c2f062e07d4322878683eb045c5618a8709cd03ee075801b146a28ac07d8a3c83430214045814f02b210543cf899281170c14072810f0cd219e433d867108f20bb44e8408583b6140c42381a1010a005c01581f504be06cc022831701163014116837f15e508b604281a10a06076c0fa825f008a00ac18b8c050116313c116859f0b36110c3c6896b0c9a340c3df82e30f4e140c0ed801708521f843178672845b140c2688b650c9a29ba0fac08503b6005c0d08503108e0e040fa80a3045a2bcc0218498845b140c0d081db010a07d4423822d021a052409d83a50b3e166c3f5422d83b6021428181a103ea02941c08429045a167c65a877d0886061c31781d706161fc2116c02b0702140c4238b65045a084c38986170c9a16fc452886c845b005c42387e30702) (ReplayFast.packedGroup 6 0x2fec29c84410bfe06fc40881bb031e0e3c3424035802614040ed8343095a21e419f80350ec221fc2b088d2806b004c28081db0876115c31488790e762adc4238035045e16f40c784a11746188c3004035802614040ed843b187a115c31488790e762adc4238429034216ec0d68529036a00d445284a10c9a188c3898375137d06b622b8031034a0c6c3268a6f094215d42b9823d071e14f20d0c457156e172c29985231262115c55b8031034a0c6c503864d045229bc5a3419d8bd6006a0a4c0ed002e13ca054c3eb080228a201fc6fd0d7900ce36586d90de60b243784013867e076c01f8205002621640198149083e02a4149830705b60b641ec40a983b6216420f801703da3334015856b085202a42e281a1033a14f41c583d4833b07b410c85a7057e0b7c1ec40a983b6216420f80a90372005c0f68ccd076a00ac2b58429047a0e44117819d0b4e1674144853c833b31f426840a983b6005c015874d0151049614988590b320a4c42c81ed02c6061c5d08aab15660a8c158834309a2032456780cf035900ce0ed8205002e00fc0f68013199a0ed442c802b0ad610a40a4837d052207040a2812510da08f40ce811f00660044039818d052e2acc1588698824b171409281a10a7a0e2c1ee41a18b3a09bc31f419d802e07b466683b5005615ac214886d047a047c019801100e6063429e814f0b3a0a6a0a4c1db002600fc42c88b4828b08642d3855c82871b7438585f50e1104ce171813306f101de03b823904e60ffc4f140958a662a341cf401383b610fc102802b0ad6005c01f84bf09922bc4009819d0286113420f85bd0ca205142be81190dfa08ac04a87e517922b0a0a2c013040a06740ed803f097e132400b802b15e2050c20f843f05f2068408c4143887e00ac2b5801703da10a40a186fd0146051402480470fca05f45a285c310e9050e015856b002e050c0bd817d057e0b1c0a4813f00921f943f488e71545050e015856b002e012c02387e9028621b43f283cd114907060dc821705ee0294132419d840a004c26484bf03b610fc01f81c104fe15f40ce86fd15da0c1a144c39100e61a2a0cec1db09920d0c21f81ed08520a240bd819c851300ac00b80a9808e02a41c88c3484ff076c01f82050026070400b802b09920d0c21f81ed085206e410b8b33033b0b1c15f837d033a04241ec8c3b1545070600b802b15e215ac0e0865b04fe2a242e18c45071622941eb886d0512047c5a2823d05ee0992009c03f053a004c2b784168027076c21f82ef040a15f425f829d0dfa005c0158af1099215ac18583070c2a004c2dd82dc8617076c21f82ef007e15f425f829d09920bec57282a68147028c0218c4710d90a9e17d82a685df0a7401f825d05f20bdc177408b90b6022c42e42ef95ca106c26484bf054f006c1be884d109d0a760ed8205002e00ac57884c9097e10fc2b5829d0afa0a9c20a8617002616ec2df82dd86fa00440af8c45177608f2153c1db087e0a742be84bf0992187c57282a18b62006a14ec2050056076c14e80ed082d0a760ed82050992005c25f843f053a068430f429d83b6081401f81ed0992085c15f8225097e0d0c015856b002e18e435e87e3033a191214dc2a70c7d0a5e42384d10b4e11fa14ac2e30b8a0f72061c0c3052a17bc2fa8720852b1b842f386e2852709643a6429195562a3c0c3428f8bf217cc3704289842e05c40c18b7c850717b43e2427f897e19441ec84e717d22b0a13ec0cf0ced09ce1f983e513c1097e37986e90be21b6211cc40505de0fbc4f340838472020c3c785f70ed9020e2fc808284731e143c185f50ed508765558ac9030d083e324801a841b0c2c35741c586221e4c0e287bf032e13aa009c5bb0b7e31145dc801300e60ddc45b41c787b6189c5cd8920817b071c05e41cf8dba1c242f1870e838f061438f85d70e3906162f985e10e4502fe384870b08fa1a4205ec91b0e1900fe1a1803e80ef221c41f89e4807f01dc25f807703b610fc05f802b0ad602f455886fd030a071c051803f00822d1201fc0170056012c015856b007e133462341c783b600ac00b856b008e05b40208b45004e04343178c928343110c0158497008d01d603a864b0b76156204ac02b0ad6005c026831702da02545a24185802e0bfc5888cba827b1edc07541198c3e221430b40bf80ee12fc05f40c1851603aa05fc1db00ee10fc0608119017a1bf43b2810f021a2ac409d813d01f619140a080ca817b030442381db00ee043426480eb017a084c0c280bf0c9616342dd86d5003606842f385f50dc5068636f86d305021c720c2c077017a076c0c180c1021a043c5df8031030a046c3c4418583b601dc05e8bbf006210fc10e8225044e084c07580c1021a13240878141108e032c09f820f15ca0b7205ec0eb00ee030408684c902320a2c05e80bf0c8a24dc0a0c73b0d7904e613080e0818301dc26481db023201dc21f80c1156203ac09c829b0d8e0a8434f41398cda19ac14e867e81f7002466c40c180ee132403b80fb16e2076c0c18119030a03ac0a080e5029e18bc09c80c10bf9061608c818501d503ee08c8077099203ec0754185830a068414a82890d910686350827f0d450616337866b04fa19c209dc31104b2038207dc29101f619c4147866c827310fc08b8cc70992312c062873b04e20024008813b0426))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee0d681db00160d0c2668847002619042e1815b067e018409180fb00ca215c0068255042e2994086814e81f703ec53282770e6a0a2c0ef88d482eb04e40ed818309a205d40b9831103820f4c56b41838272004c030854f06860cfc06182648273076c009806101c204e446884c703031bac0c38aab0de2044e23d8a1e81c312fc54481c0806725245cd8a4c8017004c0ed80610066140c00581d703de07b407080170226060437e818301662d241e388e08307004c1928182841b30bc4ca818b0c6e057c2944183830200cc28181db0016044c37e81ed028207bc0758847067e038400b818302d205cc5a28027021a0a320c1c1db03da060c1578b1117790606009832503b6038401981810a06211c00b87ce8303004c0198503041a0c940c0420d844a16fc28e86170a4a15f20c0c0610026076c00581ef03ae07b40198503022603ac423833f01c2005c0a0818102d205cc5a28027021a18bc1de41818302067e109837483031e8c470417784620b6c16b88ae8227076c009800b03da03840c0817701d6044c0cf8325009e1bcc35f8b11050e0b54365419f8066076c00580e102ee044c00983250307140c00980610306182c467418385fa0bd40ed80170026092c66141138026002c0ed81ed01d606040b184ad06ea1cec192822e81c3076c00581ed0066140c0c1831102e604ec07080eb04c2044c30b418383b6002c0f781d70066140c0c1819e83471bf442382fd10d1067e009832900c21a3c37786eb08f223820c1c1db0026002c0f681ef00c2060407583290de61afc14f829c82db0ca409cc6eb0d1e1bbc23c8a1e82271cec1ba4035988e08e2005c1db0066140c26888470026056c06985bb188a00d40058075802e06e40b6874f1689002e009832503b600d40198503108e1344009815b002e012c005824a806b004c019850309a2034c1a1833f00c20ca41028075006a180c09d81df0f3a1f4a01ac07500c2004c019850309a20cfc0ed82050652034c01a817b0a76084c01ac01300c21cec01a407580c2004c019850309a20cfc102832901a601d4301813b0a7501d600980610412004c019850309a2076c0ad88370066140c09c81db00c2004c268833f040a0ca406985bb02b6211c1a18439041a09ac3d281830346067c2708075022504e6019850309a2004c0ad813900660184009850309a20cfc102832901a616ec0ad8343041a076c2688183108e004c030821909ca120c0d1819f0c96044e13b82c3019a019c089421989c21512106c1db0026140c268815b101d044e02a895311ba240c08989128413286448389c880670cfc0194089804a01946768017045208ec044809102d22dba092caab064a2a3c5458bbc80670d0c01940b391e2131c42340338066075c00989188067076c019801700260184059821904fd02ce13c84d1006600dc00981db00c202cc31c84db0412083420d8077060a15a4092420d8c72082425185230a660b6c2b384d104ca05ac3028b45022a0e0c571820d05620b2433a419388da064a106c2c502961bda104c2a31556099410681df0586033414e416b802e2362059c0610026076c1da8017057e0a2414d8aab02d608d40598aab04ca09cc0ef82f30562082412682c981ae254406d8912857f018400981db04ca0a4434d42a385161cd450789890c8e293a14ec05512710a6e0c68abb10c90a265d08b310c6e1b5c27541df83be03aa13cc1db0066005c00981ad04f2159c13fc3250f9d09e600980d28167106c03b80b3034106b60308013035909ce35786b10ba61aca026c325009908e63188238809b005c41c804d04a22cba0efc1df127108e625f8528843b004c19241c99272286c5e689c8835b286450f864712f1068652c8959179a277a069c4bf0c8100ce19f8013065a034c0ed81a10686004c0308033035a18e416d84a30a6207240f6868704821e041378a5e8393134426f86b50d4a072436541ad81a605963ca801a8067034c256803303b6034c1a1801300c205940eb81ed0f2a08720b2c061002606840d680d302ca08e40ed4165838a1bcc37887950db21a940b288d084df255452b8a5b161e293a0e2c2530389099652c8b9b12b1087652c89591652285a069c013065a2aac0ed81a10686004c03080d30c7208740eb81ed0c4608fe1ba88d4832326245078c991499034e0ed81a10026058c25684d3047e09741d7853f0a4a0a440f68a950482034c23186eb11a21ad40c884210dd908fe0ed8aab0473058c256822f8de61afc37a86d90b0217643da421d955608740c385230622172a0d6c83b100206b42ec883c84571bd411589ef1009068625f81a0806718e401981350e3108ae41988310ba620ba10cc8c911963234466420594a6295c6468a5a8343004c19481a1038100d615f828b0069070637986f10dde179c00d41a1834213040ed843f0af208fc1d78aab00260ca403084ad03821bcc36c86bf0e3209e415f8549026a18e431d86f48343076c21f83af1556004c1948061034207b40e0c6f30db2222c01a41a183b610fc1d78aab002601843208639034106b652a8a59191a29720d0c1a1057e00d20d0caab075e0a2a01ac987141d004e0ed8013006a010422b86290b0e140455b8847087610a40d0822f0b7a063c2508ba30a9a30bc287853c8343140422b8ab70c52211c21d8ad90852) (ReplayFast.packedGroup 6 0x18400984ad004e002c01a85a30a0603841a1813b0b42163c075804d064a07aa09dc083095a01840098027001600d42cf873e82271dcc13d84770ee9030625680610026009c00580350a06020c06080e1065207ac50f40c186221e4c2fd826115ae1efc0cb84e88107038408980830182076c01a8503095a018400980270016168c1a181df0b3e23840128017170a0d12041c4ad00c2004c013800b03b600d428180e101060302089c0e1095a01840098027001600d42d1850303b617ec060801709c6109c109818a8183018400980350a0603840b6404d94a6296c4aa8a57074e0f8c07a83b6806b0d0c01a403d860a09640228298806b0cfc0ed84ad00c2004c013800b007a00d4264804d098601d637e884711e201d201ac03d095a018400980270016076c01a804d002e132408981b3018213140a282b30536159c09d8434828b131449a86050ac62ab414d413b802e169c2ce82b305e612140b041138992130c041c4cf02c901360308013095a009c005803d0a8e0ca437884c90dd6044c34784c3027500d6030801302ea12b40308013004e002c0ed803d006a005c02680830366030426282b3031a0c945cb8719029a1a5a060c259018207b449a868705b6068427440c1828a0acc37e8300810701340ed8061002612b4013800b007a00d400d8269002e151c0b281ed048209bc1cb834508c614c4556404d80c2004c2568027001600f425e8177018100d62a384ad004e0ca437880350dd6013446882590f260c443df86ed08da287a026c47b1162294a01ac329097a081401a819b0a7500f61a1833f0106038425680610026009c00581db0302005c0268bab004a060c66a8a1f03122f945a2803d10fa2f3444e418989860e5c21384cf0311013625680610026009c00584c30099068655f85250a6216b2026c013064a03840ed8013095a0184013800b009a2af455482250e9a1e8435e418181c212b40308013004e0604005404d809a1b620c1caab15521fd20c0c4c306521b640b68aa9009b1bc437781eb0099020e1a180610026020c2568027001616a40bac1df114d020e04184ad00c2004c01384c30015020e0418061002612b4013800b082a2aa4132816b95ca050a0a2c18d084e14a2041c1db002612b403080270016020c26280e102d60ca40c0868e8107038425680610026009c00581db068605140ba81830106067432884e308c61494298833f0b5906765fd82e703270b940344083868607b419f859d030e068420d82231606033c041418383b612b40308013004e002c55587f482eb076c0708343095a01840098027001605b40b281d702ea09b44704175802e2aac55e8c2f04c6011a0a2c0e1095a0184009802703b605140ba884711e20ca40d6417581c2004c0ed806102da05940eb88a682cb005c5d08b31076a18dc2944145895a0184009802718e2002a070c4ad00c2004c01384c90015031e37a80c70c91030625e80c081a705e400d40c7903e179440140c197f61902026c5f514bd00d637786f108e21bb2013c761118d002e00981db00c2002c01380350a0616f437e86410ca2138c1a1833f10b21344213846303ae14c435e827516322d24157818b021e005c196828d11a900d606080270016076c01a804d004a2eac66a8075860a0a4c183404d80260c940ed8013004e030400b8035009a131c53a806106860cfc03a830503420a4c1e18307159e0b5416c829b0562093406380ce80eb00d406081db0026002c0138017009a131c1da84ed14ea01841e181b900ea1e542b385c510da329203aca5517fa263a026c6fd09a21a0c0f68687041900d60ed80c1004e002c00980d3099a159c2e285c3188a01d4070803517560c1c12d804c81c301d400b8171036e0132060c0c100260cb40138a7503b6058c25684d303821bc437581650a86137c26d86b503261bb2060c1db0026009c21f8329075e12fc0e040278016004c0ed80270a0616f45b2861b0c2e190432884e3080e095c1a1885908c6149419284430e7e2ef44cb402783b603040c181b30372002c0a2833f1756107c0128cd5004e03841a1801300c22bec0ba84df102d05d620f8325034204941154145843a076c0c18061002603841a180270182002c19f84c7052206740a281c5034105860ba853c828b131c148833f03660d0c0ef814502c208cc2e288bd161614dc34d8c6708c61bac376846d14bd058611a87c7036606e400b81fd047a05d444081610a7906763eb87cd033a1f520a2c37d0289058643d816109b622320c1c21d0305071620f825e8307076c06080e1004e131c1e1402783b603040058847004e009466a8ce300260384060832503b6004c03081c4804f018400981db01c20d0c268800b0182211c19f81ed0306171439d8325002e07140b48b45004e05ea0e2c125035b1e8c50f41838026194427186bd08c608cc14a853716150386009832501c105d60dc81b3168a1f1c125886d071a01cc04b40c180260cb419f801300c20d0c06081c88273218c4ed40c1835a03040ba8139098e002c09183111996060c0e2825309be152a0c1c1db181a2fb20bdc10d006618bc3b1877705021da20adc123140103ee6178bec818312fc0ed800b035a0cfc00980610c82056c1a184cd0b86060c09180fb02f62fb40068a6504ee1cd4060418383421bbc36c85ef0de5)) (q (ReplayFast.packedGroup 6 0x1fd203ac00b03b600cc21d804d10b2140401a86fd067e30f403982ff16920abc12e8c2f082e020c4af4073801614040268013095a01840138033034600d2026c00b0a0200cc01a86fd03b6004c2568061004e10ec03a804d0602096412e815e809b004c2568061004e002c0ed843b006a00cc28086fd108e0cfc0d2834310f20a4c15c8307047a312c572813a806b002c019833f03b610ec039803510b2022401281bd009a1e840414089802612b4030802700e600d400585010066211c0ed843b10b22cfc19f804d099e08243d081a5086e02240dd818f15ba00b4035832708ce127a044c7a11662020e0df8066809b01cc267804c80ef063c0168a6e809b002c0ed801300c20d0c21d803510b2077c28080730b3625ac2e884d3009a1abc35186b30d421ab435582490abe0b342c28214809b002c01a81db08762164089403580e6002c019801300c21404423833f03b60d0c026814300ee04e420d819d006a043c072841c806b140401a820e809b013403980330016004c280833f033a0c9c20a80c700350136039800b009a004c0308501067e0d0c245808303be1e8458484cf0fa61f642f187cc8107002c03981db087607b4060407383b6002c0198013095a01840138501108e0cfc0d28c3d01062cfc03980b3023215d4044823c80e7002c280808303b6004c039861f064e1ef40dd811e80e7002c280803301062cfc0ed8c3d03ae21e421b8013095a01840138847034a0d0c2ba8573064e235411e802d023e186c2aa85bb0a7a01cc3688770823f00cc00984ad00c2009c0058501108e0cfc42b8416812f11240bd408383b600cc005850110f2025c61e8013095a0184013833f0106009405980770272106c17687c30b962a34403408383b6002c2808c3d03ae004c030833f06862c241938082812f076c0058501187a075c00980610686025c4388b08812f002c314848b0a02076c61e801300c20cfc1a181d71612020e57284150ffd00fe01f81850e36177438f403f8e1e1c2c2ed87088067002c280816100661bf40ed8061002612b4013843b007e16f404b862306020964128825b0f7a30bc04140978b7a140442386fd086e10ec0f6887905260a5c0998307030e30340c7838d00e6047c1eb814d012d058600585010066034c0b085ff007d058606980330016140401f82db17f5057e19387bc803b2a0c00e414595120a420a1ccd111e104ce128821e81c30fd457440d383b6002c280806100260d0c43c817481072e0c1934033867e0184009800b03b610ec1a1803310b205d2019c0610026076c00583430a0200cc0de808301a6077c07081330286161c2d684cf07e1050e53380130016140435e823316160a52099c0610026002c1a185010106034c0ef80c316110386572841502862c22069c00b03b610ec01981bd0a02020c250845900c2004c1a18bf3002e12b401381ed10f21c9c2ce874d15be0aec5d0837d160604cc16480d301c208f458b83df02770b2402a89510752244a069cae5082a1de2041c00b03b610ec2808033037a005c5d18c2f0316057c294848b0ca500d621d850103da030443c4033867e002c280803303b6004c193843b094a06ec01a80610686077c09d816111a900ce041800b0a02034c2de8651088e00d42ba813b158600cc30483d880670d0c00980610065034e01a808300160184009834301a6006c0b285c30a0205140618aad03be1cec4bb88d482cb1404314848d02f1034e01a81db0016004c21d850101a620b40a2c34300c2004c08987a103ae1cec5d1823e8067084c1ba803281a7002c28080d30106002c28080130d7a08941198295072a15ea041c33f006a01840098191010605140b0c1db002605840b9897682c3076c00581b500c2004c01a834303be1404294848f0d49020e0b08083006a002c280859b12d505160a281db001610ec28080131059020e0b080610026002c01a8191028a140404181790c72161c55687a9051e10540a1416180c2004c0ed800b006a06440a2843b0a0230f406180830c2e1cec1ba81731059051619f800b00c2004c0a28501006a1e840b0859b032225ac109897682c32b94041814f882a073a0a2c00b0a02004c0308035067e06440a285750276067a0a2cba315ca020c20a83750c72073a09fc213132a1ea40a080c9019604fc67385f90bc21b920a0c62f021a155a09dc14103a208cc138411383b6002c1a185010026018461e833f0f4218a424581df0d4900d60ed800b00c2004c21b843b0a0212b401381ed10f20cfc42c8847052e00d4060800b00260c9c0ed85010f7a0d0c2568061004e0df4070818f0b8a05e413240e180e62f02060cba314fa06ec0c3403583b6002c21d8859067e01840098501006a020c20a816a8107295452c8c99131d00d6005850103b621e421d8859009a123401a404d8a0220d201ac00b0a02076c21d81ed10b20cfc43c8343030e2e8415d82a90192013401a841b00ee09f2026c243048900d60a78ac102a9002e0308013006a140c25680270016168402685470c1a0c9407081eb0dd2294c1fa8a56809b076c02684ad00c2004c01380c1006a140c42388f10016168c07080830b3625ac1a181df0276168419288e10fa205cc019810f01ca044a026c061002600d428184ad004e002c2cf85a1009a16f435e851d0a6e0dec19286e6809b) (q (ReplayFast.packedGroup 6 0x28dc51c89a109e2113c037882910960e641cd885300fa01ec24e849501b21ebc0b3885081cb039462f84f109aa2cf44d3409b8696026a072c8c51351035e50d899d16ea1ee4061c2fb01d5026e0028a211946287a041c01b018e020c2568761001602245d5809b01860cfc013834917f2303c51a409b800a25e41a5833f0135030e015856b081e030a041c0c70112006c041800514422eac4c1834b12862304207804100ae0d7c02a80ef01ae2854600820115422e1c06f801d0ece21b2041c0c701122eac0028b55120224e40418bfc81bf046c0a940c78112031c00d8343081e0d0451380df02020bec05f81550fda267a06fca0f01b728b41a08a270f2e103c1a080f702360f640aa85ff01b5037607b80db86fa0662069c321087a00a462780d18b820bd4246861c817b03dc08d80bd0189031e060833f0025030e190869d189e0e441c5845508b62bcc3ed8736818324ec5aa8a2c817f046c07c8154817b023c1eb40b39282251449f834f1271028e5e7893e8137001404d406b804a0c846648af680c301845208a330a6a28f2030c3e9109201ac08b806109ea28d41d489a480c3018451c406b86fa1914035832508ca209c0838b0c811300fc19f8089007e00d601a8bd9148232dc5194089807e00d45178a29179e0cfc5134027804e261201fc089007e2f6451640a1946e2e6c4a14089807e02245ec8341144e0e9c01c897b06aa2dea04bc3410f16289a041c4fb0105022e0028938811300fc5ec8b551275021651a8c091471020e4a08c090f3501de5b088de80eb04743224073813e027447440718062305c05a866716cd01860198b76809b173c1604045804a012201fca29007e28fc51e8b3b0f9500fe5148a3f007e25fc0228c87148101160028a1d18122d8447b4043802a0c842b8403f80be1f2a01ec0e301ce2592019c0d712ca036c48f4013944e2e6c49d4011802228a4005803d00230cfc0088033179e289a008c0330022174400584f7002617340508ab5169600fc0908a850c4a0c9c42188450bd6200a009c013006500fe2e68b4b024233ca019c00b131a28ba008c3430066174402080110a5a27ca019c343006500f665c8a408067002c2e884ad0ec2004465c89fd17322512013cc991471004e27b8c6a80230d0c19f8011007a07b4019843b0016006c55a8043007e05e40a58ab3054a004c0fa80eb0d8a13dc013404384022ad42a685ad0b1231cc2b28141022a0ba40c78044807b00cc008843b00162ad420a80c1007900ce0058011008607b42658ab5003600cc0bc854d155216b42c48045827e03aa021c00b00222ad402285470085011600d8ab5028a05e2019c4150a8e00fa009c67d0cf6176c3404011867e00440098c3d001607bc43c801b014203ac3ae802709ee1c7438f85930b6e28ca013c94514722c3c52040138016006c061862515ca053a008c33f0686002c01380a10022004c0198043882a00f601f801a80670ebc21f84d103ae229c07580050eb9009e0088013009a009c2668aab0016058c256860105c20494194822e80230d0c0098045006600ac00880ed15ca105418080eb04660b5401e81730d8500f600b804700861b0a008c033002e00ac0058013008a29d4268856b19f203b420a8011084a00f4180831b05aa1934042810c8023134400b800b0142004c0a48047002205c40a383030146031416a806101b900ce0058013008a29d454a803300e209b2019c0a1003600cc068824c80e301140098a950482002c1008a7501422e44038832f0f4a1ad437786ed09ae29b2038c60f0066093420480d080c30a1431a83c501be0fbc27f808a808b004c02285650ace21c444488d7164a285a022c013009a0184015801700e205a40b981b90366105409e807305be055c0228c4f062a0c5a038c00b00e200dc100813515ca10542d886b90dba1a4405f81ae80e72284224407195122a3c55580170056062c18485770afe0c6c293889a80c3009c0b1800b095a01842e685c7044a148c2bc406195560cbc117404d89a210fc00d8577018500ce0a580bc804f030c00d4013867e07b4268843f00260ebc5728415054d004e0f684d1087e15dc57284150541002e0ed80130016018421d83430a0200cc19f80350106009c42c81df1632034c31e84cf168218ca013c0350066004c030833f068601340ef807102720c14176841f004e01cc095891680e7042c07484cf0ea1009e026800b03b6004c2568061004e00cc03883050a0200d40418847067e06941a18be5047a01cc0128bd1045a112408580f280e704e419388a880e301cc2678073006600d45d5804d0016140404181db002612b40308027108e0cfc1a1832700ea1a1c03b818f00e2025a03ac01303b6002c0198501006a2eac21d83270f7a2e8c07d4073806600d45d5800b03b6004c0308343009a077c2808083087630f406083270f7a1f543e981bb06021f342fa8b08809b002c2808033006a020c00984ad00c2009c423833f03b6069421b843b03da0a5c026807500e5020e0fd84b280eb04b41c6886680e710ec11e818f0e9901360ed800b087610dc00984ad00c2009c28081ed00660a5c43c8035108e06945d58123064e03043de849f037601342e284e1102d013627383dd03f60e3432c4035801614040ed843b006a1bf4026885900ea01cc17f825904a2) (ReplayFast.packedGroup 6 0x4203ec4f513a1017662d8b66807f0c4c1ea403586262dfa013c0350682009c47a8359007e00e401388e2807f009c47a802706b2002c65b88fc806b009c46d8035004e2d5447d4035867e0174013c035004e006c577835916c223ba013c027068200fa030c09f191100fe1ac8035007e00d40138061160a04441ac803900fa2d541ac845311dd01f6229890080c3020c1ac803500720114030805506ba01f409b89d5190e274a03ec35900f9020e013834106b200d401f8359006a00e40138083160a3004088808909da0d7c198834b120219744b840898b7a0d6c35e408386b200e40308055019a020c03ec8ff11dd01864a28c87128500d619f8027806a0d64013803900c227345d9897c80c30d6401c8c990e2e25ca01ac03500c2009e1a18026806b00d40028a1b183a2d844be4035811200d403e8c0e806b00d4044c089012e303c1ac8331069623bc1fa8705076613b427e858f0b2a006c0618b64812f0d6401c80968113009c1ac800b000a022404bc045181d02265688c1d1185009e1ac8027011224f404b80391165025e1ac800b012d02261ac80890136002c5aa8a36813728e41a48c291399022651d87f880fb0d641a583470f9500d61ac800b00fa303a013c02700360d6401a893d193218b4480894500d7002c01c4035804e006c1ac8b9b006a00e451b8aff12f900d6013801b06b2002c65c8a38804f009c0358359006901f61a48347148101ae1ac8027001601ac04b893c80d7009c03e85a305f6103c1ac800b173628e41a4805506be02ac2768b5b00d61e4430f407d81d60d64013800b00fa022404bccb7128901f6075873d1279009e03083590072103c01382fb017e025c64a807d02a9025e4be8901048e25c2013c35900720284643802718021d2c0868082811303d40704083869622aa03ec11108a501ee04f866280bb236c02e8054802b327400a4075875a02aa037c0b5063501361d68359009901ae20780de80c30d6401f404d87fa1a52022c34b014900a60958644803b02b42dc4015824601940068be51682299439d853302b5004e0028a1a802300541a180150016004c5d580250022040c2768029008a01bc03a806b003a0184026406f805200540098bab002213b41e5806f0a1a2d4c00d406f805200540058013175600940378061016501be19f8014808b00a40098bab002213b4022804d909224fa022c0110026013403a80eb005213b4022404d8052013400880150a1a006c0098bab079613b45a9404d802a002c0098bab01660054005802900260044075802509da026c022c0ef175621240f289f68053004c0088103127621ac014807500d6191400e81ab0222289c05b899e8053004c5d58a29002a002c517835300222864014850d003616dc1c480a90f760e8c5138099008a0f2400483ab117500a650c8015001628bc0098bab14520d3c51540158072004e009801500fa00440378029002213b403d4029802601f41a1801109da28b401484d913e61ccc1dc4029945a00440758097145200a406d8516805303ac5168341144e004428385af0051004e03e804d00260044286821b06c9004e026833f00fa004c0268a270022143400d83f7001628bc49d8bf7133e03e4100879906fa03c43a9404d802213b406080c701060304009807d002213b403d8c090a2e190c02640838182004427680830e0a25f2041c0890181004e00980830016004427680b8810700442768083018e004427680d903d203aa041c0eb127607a4516407d81a20d0c05e807d01a2002c105808281a3034405e807d002213b406384d918c6075c06c897514f5034605e807d01a20d0448089411676250a068c0bd01d6004427680d101a603665fe898281a702f406980d7967625f2069c42d002213b419a40d1948a124c51a40c797fa240205ec07d12760d0c03e893b145602f40758341144e00442768a2d085a0cd205ec01109da13641a18c6313e628b40eb873314f501f605e807d018e0cfc0448908818f02f403e801100ae32ac0f188ee80fb031c19f807c818f00442768b63145902f64c08089145502e65fe835f014b0d244c2409b802e330c0d98c9a809b1044190810514120bec2d2869d189e0dcc3e482c7090e11542ad8aa30c310076008801d0b4a0bec50481050822040c5d58159180602942a889331752013430c4045804a126c1928044811332ac008408394c60042037c02b064210f42448318803b146c0058518802301bc19f8010802703ac39e893a802301bc1a1801300de00740088bab0016020c00e806f00222eac00987050caa25f2041c4f7004d01f65cd8a2680f700145fe897880df01bc00e807b0caa23ba03dc06f15de0072037c01d145a03041a08a270b2201bc26c8c6313e6075c2548b8080df03041a08a2d003a174450785af0682289c014c0b901ba267a00ec01b01060d0c044840f0106005400e806f0cc200ac190843d063215ac014406f8112020c20780bd00de0d040638bab12fa25c41fd874a803b01bc041834101122eac00e897c80df02242078083002a01bc330802b0ad6034c03d402981a200a203dc0830682031c1a5801d146a22fc1af401d81060d04044837d018e1bec00e8c0100f613ec21789a680f710bc4d2406f818e020c1a0808906fa103c01b80bd0136035c234834b081e306460f899b01ca)))) (q (q (ReplayFast.packedGroup 6 0x17e035802b80060282002c0030009009e18e81cc803f078c0634005800a0282009c0a7002500461558b4102110016060803917360d0c021400380060cec0084003800a00ac0448002800b009c031801f000a017c5aa8063803e026202fcb9b14d500ae00f80050055007e0058011067a007a02cc52716710136195836e803f2d8400f403b8a4e2de200fc01f11f62d5401d401f807600445aa8339012e000c026840d144228dc1a8801f061e015c1c38b5b0396269a026c063147e2be402c403b9286236c008802706fa01344a0893d095210b401d808300be24fa013c33900232d8400880038006001401389d480bf017c00d406d813e23aa013c07f067a002c013806c8107164427c84b480ff000c041406d8006248a013c003004d00fe01f84e280ab033c649403d819e01b2001c003068601fc0428005007a015403f8099800a2512042c33f000501fe005800280db042464940358a16102c1b7850b0b7a102c01a84e280bf142c042404986fa0122026c3230dcd00ae5b088fc8007000c1a0800315c2036a001cae1000a000c4a28005067a030a001cae100be035c570805f06fa00ac1fc833d009a027407383bb164601fc2c7859500da000c10887ef01fa031406487290856099c63c81d703a5022e19e804480bf24f404e83f900862f0c1dd83a3127e0ec41c3805e810b16f420583d906de19445bf831f09c6024c688405f88162dfa002c08500be001404183391399021602f8ae101be038406b405f875a0df40fb84d300be026a026c3a9017101260538c2280570cf4063402796aa274a009c37d0cc90016002833b16c200460088044800b001419e8026800b01240028b6111f500160458b9b009204d402f8005002625a401584bb009900ae0248013026a017c0028017004e134c01580848117009c0248063867228da024cb550092129c009862b127d012609a805f16aa034a015c31f005631546288bdf01b20122013c027018e017c09a805301a6004c2b680bc804f022c021401380260cf404c4013802604d402f8b9b00c5004e00980268133004c068408b96aa031a009c05f026a004c044c33d00210056014801481030d345f0402781a22d8419c88f48027018c0098089004e0eb40408010804f06f400b84d300221034191851317be0ce4653802701322ebc4d040898082004c00b806309a6028c008808916d60cec045408980560222051c01109a6028c19c831f06fa08040fb87dc81470ce451a8b131435022e5108b1314890216042896c80c7022c020801300c612ec015801709a60044044c31f18aa31445ef80ed152e0e443df833b170e1452031c0df075a02240318081881a144c066801a80c72f5c059405996d62882013c11b0149004e0028013174a2702009c923000b004c002805900c611a41ab80a3004e2e6447688a3113e0202051c0a301bd018e01380a91732018c47640a98386037c49f82cf128224b41f084310152104c240801a81531ecc22287ac804f009c0548ba5020e27da054cba513e9009e1ab80df127e0e9c1f0833715f2129c49c894318aa0c7c1c380a9004e0f2202cc059000a004c055808b17361482055c40d03c2144c19d84ed003602ac05f80cd87ee31a205fc9f5146e079c27740ab81be24b41d88943094e10cc25a4059800a004c02c80ab174a2e6c4fa40ab928224b454088da80b302ac5d289f50676080c02c40ab92822c4c49c831f06762092054c51111c902965ad80dd07b101de16586f8800b01dc0558ba5000901de009807717322e6c054407781be02941ab81f7095607645e7815d03aa2cf43f780bf04ce193c066401396c201dc0098b9911d9004e19c801280170cec00540e18682037e06d893c811302244a040dd85c2224a06dc339008503663d88a7281a701dc06980d7867a0302069c93d00ef01dc491833d010501de1a0807681a32d840224077867201da002c005124d03360028914818f001451640c3800a28ba060c005144d02fe002895c817b001451440b9800a267a059c005129d02ae00289c28153001450140a5800a24ba050c00512f501de002890500ee0ce4008409b84021ada04bc31f19f9022e5b088da81132c4c49c40859626255a041c005139501f61a08042808b00144794043800a24ea013c5b70035004e002801113950016009804300fa01141ac800b004e26140418403000a0ccc5114043992e010c013808906b200443fb404380860d0c0094043804e0214021840300fa0ccc0454043810a009c1ac801100fa218c0218922810b325c022802706b200444b9407d80fa021404483590026002c0418bcd1471022619f8012810b01f41ac801300160d0c4a2407d992e0d64013801100fa2d42041c3590026002c0414045985a0d64009800b008a020e013801113a901166168083004e011443184bb00fa2ff2022cc2d008a020c5cc89c0808b020c00983431245004e009804506b200e46168982809b2be44ab40458026009c1ac801113a5004e5aa804506b2022402680390e2e11a40138013010a25f4015832109e2025c18c404586b202240268039004e0d640088863181227344ea8045092101361ac80390112013438b808906b200e406b8a34809b0d640138011139a01344b989d106960d8204bc44b03ee06c2044c341004e0224629808a8113248c041c02706b2) (ReplayFast.packedGroup 6 0x17cc1b386a880970084031401186da1a92001c09d00060042023c025015e05f400b80148063005c01840338066018a022c09b060d00e6020808f195a0192019c33900430cec010402b96ee1dba010c33d0042000c01f8963000225a401283e101320ea448e4021807200040108001004a01940888099000602dc4d1402180720cf41d383e1004a019404c81110066304c29782c9004200ac039403396ee00e2010c2c9038e00cc015802111c900e600084ad004a026401c801f00b500e625680391279010e36080790cc900fe00f80568077008c20c40318062005200fc01f00730cf4042401f8072078c00f8339007228dc01d8a3f00062f34021403b820e00e601d80390086000c000893d127e009404c807516ed00e601d8135127a000401280d5121e00e449f805316ed00ee19c801e806f08a40468087012200540b481948053005c0148027001900660128066801b00640064015802a003201ac04f001900c60dc800c805306f400640278646003200bc01700190096012800c80230044087401d8bf616aa00cc025009500560128046801f29dc40e400581c61a32000c09d00320274005800f003a0054002800100c601fc02280370052009c0498393007614dc1c3811103860bc402689d1148e28f451a835307cd00a6000801500dd003e0318339000200c404c8003067a003a00ec0630002007400a80a30001005600280631a12018c005833d0002001401880630cae02bc5508613015e00dc0e18a4513f6017c0ee400b8676018a002c063067600040188063000a195c0134005800a018c19c800a800b018c19c833d006e00040028015006202640074021804201fa00ac07f002a008626e801d86d2025a00ac0310072000c01a836700290066001800a801f003c49e8bef1341003e03a8b77095e268a005c03706fa0182002c0010062018c047807f006e022c03780a30106017458e8005001e026400580ad0726008404f833906d200fc4568940801f0004041822700c6022c018808f00fe2c7402e80a300de0114088833906d2003c1c98527004215f41cb8028801f018c00083390106089c0228089006e0104001801d06fa07c2002c01900e2003c002400180a2000450d809d8672018a009c841169601a2000c09d000202741d680370152004c50e40a9875a018c4868023139d0276001809d00a2287204ec09d014f0cf4031409d99022e6c49c40019786272444c8895000101ce1a98072802b027400a406f80de005201ac0350029009e0138014814b02c400a4005800a0052038c071002900460088014814702d400a40a18a0a005204dc689002902661688014812f2f5400a408f99da0052045c1cd0029022666480148107305c00a40818252005203fcc07002901ce62b801480db2d3c00a406b96860052012c025002901a6034801480cb019400a406780ce0052018c0310029013600680a70099017e0d48a4480bb026c00a402f802a00bc0cb806680b30fb41f0892880a71a34491404d813e00fa024c5b1050601242f885e910310126141881b0bee21ba022c645002900fe022803f0e5a11e43a040458e8a1cbc2378742807f11ac239872a805b0054016812700c900f631088828053022451a4023867a008a009c00d013e000c0094023800600f4003c007001f336c00a4007802a000c02f8bd10672002c0248006801700a400a4007802a000c005802300a60114026808f154e017c19c810f008604ac06582ab17a2029c01f81f901322bf407f805919ee117402e832b17ca32f45e58b0b000e003c62c803b0cbe12c4039405d814e003404f873080b3000c05383cd06ce0dac3ec87310fa61f5c2ea806c809b0054029805f001604ac0018ab907ba0d9c5a08b430dfe010c3524023802a017c19c8bd1001a000c0118ab9014e0df41b38c488047005402f833917a2003404c8003070e023c553804d01fa24ac0118928809b0054022812b01962a9c01f81fb00be0ce404c800304ea1cec182833d151a33dc495836b1015011600a812b00d1010e4e981e3124500fe1568b9c807332f400a402b863e003200ac01501060ce4015401581020052006c03900ae00340f188fa806b00d41b78ccf0656019c032803f09c2225a01ac40b0a1600d402640398116236a006c33b0089001660b805d00dd000e006800500060d0c00acb9b00fd000e002801500fe000c02b8005002a078c03f4015867a0052006c00501060014006834100fd0056002802a801b2d54002833f000500160028be5081a307400a800d02460f6402183d6800b3074002803915d600540068be500872da404b40398a12001200acb871966048c3bf81ff001b00e45f6802d006200345d5812300162c64665806b081a302c1eb8be90b860cf400a82771a16215c0218059127a236c257890e80b330c454e880d021a016412d82551941010e0a8815705ee043201cc33f067200e200fc01f008501c600c8070813b00c43228c3319da024c098409b846e00b405840998256069a04bc5c9025e064a037c03100dd022605b89a481030cf4015402387ee223a010c52706c500061c4834d07c20e9c5ae830d01020f241d083a307660004010802305a616042a0824f19060dc411084230a3d01f6570807d0009021601c802a8007000c4c14083800625f203fc0031201018e00289ff0055)) (q (ReplayFast.packedGroup 4 0x5200dc09d002e00940328109019e028401b801f0cd5000e001801a80270274025806300260cf44914013801600fa008c09d0045001e00380628007018c00180078676007a001c09d00c60084053801d0022018c2e88003000e00ec0008013008500ee04e833b0b5d001e04e80070216014a001c01d002200ec02480030002004e0128019011e004a024c09d00a200ec03185d100a6106431c833b058207cc0bf816f174605cc10b804909720da403d801480a702740294051813a00ec2e882bd00a2014e035805480a331bc1218068808b0274649403b813a018c2e8803b013a0df438086db0bca1bda021c09d0ba2010c20c80450dca1b8c2eb86dc808b011439285f10e1d01162ec85e50e19010e04e800300d6033c34086710bb219fa00ec01100c6174415a809b060a011434182b704ba096c00e804f013a0df42e8841900860a12027c09d0046018a00ec09d00460274022825b04ba1b3420c80950945004e04e80630ba210640098c6f0b96137c291836f003a0122026c09d019d007601385768023018c00e86b3009a1a8c2f185e50d5a0044354404d803a1acc01980630ba2011412e86a50d5e176c2ee86ad06da1aa200ec063003a1ab41b486a4803b0274031833b009a1a8c2fa85ef0d5e0074358404d8066018c10386af0d4a) (q (ReplayFast.packedGroup 3 0x11c03b400f80420004005802f002600c412c80af0596003a00dc03301be0134015400d803621da001c0030042000400f8011001a208c308842b105600d439c802f04b20e7401c88208043019400fc0010049007601380628037027401e4019813a0162009c0410101004604e837c800b001436d400f800a2022006c7fd000b004c03e809d002600141be8c8a800b0cf419d8005013a0df400f81f30d4d001604e8013026a0044014801b002e006400f801d001a0014022400d813a000c1be802d004a0194009813505d6043c05d86a700da142c00b802500820af45378015001a0d9c007401d804a023c0528b1d19ba) (ReplayFast.packedGroup 1 0xe015c02780a7127e00cc00c80010042000c00d801d002200cc006800908560012004c0010016003c00a8009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19801 : (runProg 6 (evenMask 217) (s19801,get4 s19801 0) p19801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h72 h74 h85 h88 h98 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u149 := (R Z3517 u193 193)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s19801 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5711 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z7535,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u44 Z2452 44),Z3296⟩,⟨⟨(R u27 Z518 27),Z6078,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1504,(R (R Z2673 u36 36) u180 180),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z711,(R (R Z6889 u24 24) u88 88),Z711,Z711⟩,(R Z1654 u88 88),Z2886,(R (R (R Z4875 u8 8) u42 42) u72 72)⟩,⟨⟨Z927,(R (R Z7114 u24 24) u88 88),Z927,Z927⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R u57 Z3106 57),Z5172⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5753 u36 36) u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1377 27),(R (R Z7657 u24 24) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2490 57),Z3339⟩,⟨⟨(R u44 Z583 44),(R (R Z6354 u24 24) u88 88),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1520,Z2695,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z758,Z6931,Z758,Z758⟩,Z1854,(R u121 Z2930 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z7337 u24 24) u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z3198,(R Z5354 u42 42)⟩⟩,⟨⟨⟨Z177,(R Z5780 u36 36),Z177,Z177⟩,⟨(R u27 Z1395 27),(R (R Z7680 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2588 u98 98),Z3780⟩,⟨⟨Z656,(R (R Z6484 u24 24) u88 88),Z656,Z656⟩,Z1549,Z2792,(R (R (R Z4829 u8 8) u42 42) u72 72)⟩,⟨⟨Z809,(R (R Z6978 u24 24) u88 88),Z809,Z809⟩,(R u102 (R u101 Z1940 101) 102),(R u57 Z2947 57),Z5042⟩,⟨⟨(R Z1037 u88 88),(R (R Z7399 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2388,Z3247,Z5431⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z5850,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u91 Z1429 91),Z7803,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2642,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z681,Z6725,Z681,Z681⟩,(R u91 Z1592 91),Z2850,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z7023,(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R (R Z2035 u8 8) u38 38) u168 168),(R u57 (R u27 Z3012 27) 57),Z5127⟩,⟨⟨(R u21 Z1104 21),Z7462,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u44 Z2436 44),Z3272,(R Z5588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5719 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7557,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2465,Z3302⟩,⟨⟨(R u91 Z546 91),Z6100,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1508,Z2680,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R Z719 u74 74),Z6898,(R Z719 u74 74),(R Z719 u74 74)⟩,(R Z1658 u88 88),Z2891,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z932,Z7119,Z932,Z932⟩,(R u44 Z2175 44),(R u121 Z3138 121),Z5177⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5757 u36 36) u42 42),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1381 91),(R (R Z7662 u24 24) u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2537 u97 97) u117 117),Z3515⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z6452 u24 24) u88 88),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1533,(R u37 (R u21 Z2710 21) 37),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z764,Z6940,Z764,Z764⟩,(R Z1867 u98 98),(R u121 Z2934 121),(R Z4912 u42 42)⟩,⟨⟨Z1005,(R (R Z7341 u24 24) u88 88),Z1005,Z1005⟩,(R u37 Z2285 37),Z3204,(R Z5379 u36 36)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5793 u42 42),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1401 27),(R (R Z7685 u24 24) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2593 u98 98),Z3858⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6572,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u27 Z1554 27),(R u102 Z2796 102),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z816,Z6983,Z816,Z816⟩,(R u37 Z1961 37),(R u57 Z2953 57),Z5081⟩,⟨⟨(R u21 Z1044 21),(R (R Z7425 u24 24) u88 88),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z2403 u175 175),Z3259,Z5443⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5854,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u21 Z1455 21),Z7839,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2647,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z685,Z6790,Z685,Z685⟩,Z1603,(R Z2857 u103 103),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨Z910,Z7028,Z910,Z910⟩,(R u102 Z2049 102),(R u121 (R u91 Z3040 91) 121),(R Z5138 u36 36)⟩,⟨⟨Z1115,Z7476,Z1115,Z1115⟩,(R u44 Z2440 44),Z3276,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5734,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R (R Z7637 u24 24) u88 88),Z1307,Z1307⟩,Z2477,Z3309⟩,⟨⟨(R u91 Z555 91),Z6262,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1512,Z2685,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z724,Z6921,Z724,Z724⟩,(R (R (R Z1788 u33 33) u36 36) u163 163),Z2899,(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z7160,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2214,Z3172,Z5188⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5772 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1387 91),(R (R Z7666 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u34 Z2557 34),Z3572⟩,⟨⟨Z619,(R (R Z6469 u24 24) u88 88),Z619,Z619⟩,Z1538,Z2764,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z773,Z6953,Z773,Z773⟩,(R u37 Z1879 37),(R u121 Z2939 121),(R Z4956 u36 36)⟩,⟨⟨(R Z1015 u24 24),Z7367,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z2345,Z3209,(R Z5387 u42 42)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5803 u42 42),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1421 91),Z7719,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2616,Z3864⟩,⟨⟨Z673,Z6590,Z673,Z673⟩,(R u27 Z1570 27),(R Z2801 u117 117),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z7003,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z1971 37),(R u121 Z2975 121),Z5091⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R Z7430 u24 24) u88 88),(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,Z2418,Z3264,(R Z5467 u36 36)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5870,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1489,Z2652,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u10 Z689 10),(R (R Z6820 u24 24) u88 88),(R u10 Z689 10),(R u10 Z689 10)⟩,(R Z1631 u24 24),Z2862,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨Z918,(R (R Z7056 u24 24) u88 88),Z918,Z918⟩,(R (R (R Z2086 u33 33) u42 42) u169 169),Z3074,Z5146⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z7485,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,Z2444,Z3280,Z5656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5747,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1351,(R (R Z7652 u24 24) u88 88),Z1351,Z1351⟩,(R Z2484 u108 108),Z3313⟩,⟨⟨Z565,(R (R Z6303 u24 24) u88 88),Z565,Z565⟩,Z1516,Z2689,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z753,Z6927,Z753,Z753⟩,(R (R Z1814 u97 97) u103 103),(R Z2910 u88 88),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z7304,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2229 44),Z3181,(R (R Z5268 u36 36) u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R Z5776 u36 36),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1391 91),(R (R Z7676 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2574,Z3616⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z6474 u24 24) u88 88),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,Z1542,(R (R Z2777 u38 38) u182 182),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z6973 u24 24) u88 88),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,(R u102 (R u101 Z1933 101) 102),(R u121 Z2943 121),(R (R Z5012 u36 36) u42 42)⟩,⟨⟨Z1029,Z7384,Z1029,Z1029⟩,(R (R (R Z2354 u38 38) u42 42) u174 174),Z3233,Z5405⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R Z5816 u42 42),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1425 91),Z7786,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2627,Z3879⟩,⟨⟨(R u10 Z677 10),Z6688,(R u10 Z677 10),(R u10 Z677 10)⟩,(R u91 Z1585 91),(R Z2829 u183 183),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z829 u72 72),Z7008,(R Z829 u72 72),(R Z829 u72 72)⟩,Z2011,(R u121 Z2981 121),Z5116⟩,⟨⟨(R u21 Z1100 21),Z7438,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R (R Z2432 u103 103) u109 109),Z3268,(R Z5472 u36 36)⟩⟩,⟨⟨⟨(R u10 Z471 10),(R (R Z6054 u24 24) u88 88),(R u10 Z471 10),(R u10 Z471 10)⟩,Z1500,Z2660,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z700,(R (R Z6825 u24 24) u88 88),Z700,Z700⟩,Z1645,Z2870,(R (R (R Z4870 u8 8) u42 42) u72 72)⟩,⟨⟨Z923,(R (R Z7109 u24 24) u88 88),Z923,Z923⟩,(R (R Z2112 u97 97) u109 109),Z3100,(R Z5158 u42 42)⟩,⟨⟨Z1193,(R (R Z7508 u24 24) u88 88),Z1193,Z1193⟩,(R u44 Z2448 44),Z3284,(R Z5677 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5713 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z7540,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R u44 Z2453 44),Z3297⟩,⟨⟨(R u27 Z522 27),Z6080,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1505,Z2675,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z712,Z6892,Z712,Z712⟩,Z1655,Z2887,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z929,(R (R Z7115 u24 24) u88 88),Z929,Z929⟩,(R (R Z2168 u74 74) u98 98),(R u57 Z3112 57),Z5174⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5754 u36 36) u42 42),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1378 91),(R (R Z7658 u24 24) u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2499 57),Z3508⟩,⟨⟨Z596,(R (R Z6355 u24 24) u88 88),Z596,Z596⟩,Z1527,Z2697,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z759,(R (R Z6934 u24 24) u88 88),Z759,Z759⟩,Z1863,(R u121 Z2931 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z7338 u24 24) u88 88),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z3199,(R Z5376 u36 36)⟩⟩,⟨⟨⟨Z182,(R Z5783 u36 36),Z182,Z182⟩,⟨(R u27 Z1396 27),(R (R Z7681 u24 24) u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2590 u98 98),Z3786⟩,⟨⟨(R Z665 u69 69),(R (R Z6486 u24 24) u88 88),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1550,(R u102 Z2793 102),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z810,(R (R Z6979 u24 24) u88 88),Z810,Z810⟩,(R u102 (R u101 Z1941 101) 102),(R u57 Z2948 57),Z5043⟩,⟨⟨(R Z1038 u88 88),Z7403,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2389,Z3251,Z5432⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z5851,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u91 Z1430 91),Z7807,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2644,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z682 10),(R (R Z6736 u24 24) u88 88),(R u10 Z682 10),(R u10 Z682 10)⟩,(R u91 Z1596 91),(R (R Z2853 u103 103) u117 117),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z883,Z7024,Z883,Z883⟩,(R (R (R Z2036 u8 8) u36 36) u168 168),(R u57 (R u27 Z3014 27) 57),(R Z5128 u36 36)⟩,⟨⟨(R u21 Z1105 21),Z7463,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2437,Z3273,Z5591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5721 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7561,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2469,Z3303⟩,⟨⟨(R u91 Z548 91),(R (R Z6122 u24 24) u88 88),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1509,Z2681,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z721,Z6899,Z721,Z721⟩,Z1765,Z2893,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z933,Z7122,Z933,Z933⟩,Z2207,(R u121 Z3144 121),Z5179⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5758 u36 36) u42 42),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1383 91),(R (R Z7663 u24 24) u88 88),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2541,Z3564⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z6458 u24 24) u88 88),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1534,(R u37 (R u21 Z2716 21) 37),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z765,Z6945,Z765,Z765⟩,(R (R Z1868 u98 98) u108 108),(R u121 Z2935 121),Z4946⟩,⟨⟨(R Z1011 u24 24),(R (R Z7342 u24 24) u88 88),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u37 Z2291 37),Z3205,(R Z5382 u42 42)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5798 u42 42),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z1402 27),(R (R Z7686 u24 24) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2594,Z3859⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6580,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u27 Z1558 27),Z2797,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨⟨Z819,Z6986,Z819,Z819⟩,(R u37 Z1962 37),(R u57 Z2955 57),Z5082⟩,⟨⟨(R u21 Z1047 21),(R (R Z7426 u24 24) u88 88),(R u21 Z1047 21),(R u21 Z1047 21)⟩,(R Z2404 u175 175),Z3260,Z5452⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z5857,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1470,Z7840,Z1470,Z1470⟩,Z2648,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z686,Z6792,Z686,Z686⟩,Z1606,(R (R Z2858 u103 103) u117 117),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨⟨Z911,Z7029,Z911,Z911⟩,(R u102 Z2051 102),(R u121 (R u91 Z3041 91) 121),Z5141⟩,⟨⟨Z1138,Z7478,Z1138,Z1138⟩,(R u44 Z2441 44),Z3277,(R Z5615 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5735,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u10 Z1324 10),(R (R Z7638 u24 24) u88 88),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2481,Z3310⟩,⟨⟨(R u91 Z557 91),Z6276,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1513,Z2686,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z739,Z6923,Z739,Z739⟩,Z1799,Z2902,(R (R Z4890 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7295 u24 24) u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2219 u108 108),Z3174,Z5190⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5773 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1388 91),(R (R Z7673 u24 24) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u34 Z2560 34),Z3579⟩,⟨⟨Z621,(R (R Z6470 u24 24) u88 88),Z621,Z621⟩,Z1539,Z2771,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z776,Z6955,Z776,Z776⟩,(R u37 Z1880 37),(R u121 Z2940 121),Z4980⟩,⟨⟨Z1018,Z7371,Z1018,Z1018⟩,(R (R (R Z2350 u38 38) u42 42) u174 174),Z3210,Z5397⟩⟩,⟨⟨⟨Z247,(R Z5811 u42 42),Z247,Z247⟩,⟨(R u91 Z1422 91),Z7772,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2621,Z3873⟩,⟨⟨Z674,Z6606,Z674,Z674⟩,(R u27 Z1572 27),Z2806,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨Z826,Z7004,Z826,Z826⟩,(R u37 Z1972 37),(R u121 Z2976 121),(R Z5106 u42 42)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R Z7431 u24 24) u88 88),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,Z2427,Z3265,(R Z5469 u36 36)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5871,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1494 u85 85),Z2654,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z690 10),(R (R Z6821 u24 24) u88 88),(R u10 Z690 10),(R u10 Z690 10)⟩,Z1635,Z2864,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨Z920,(R (R Z7070 u24 24) u88 88),Z920,Z920⟩,(R u121 Z2093 121),Z3089,(R Z5151 u36 36)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R (R Z7504 u24 24) u88 88),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,Z2445,Z3281,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5748,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1354 u74 74),(R (R Z7654 u24 24) u88 88),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2485,Z3314⟩,⟨⟨(R u10 Z576 10),(R (R Z6304 u24 24) u88 88),(R u10 Z576 10),(R u10 Z576 10)⟩,Z1517,Z2692,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z754,Z6928,Z754,Z754⟩,(R (R Z1817 u97 97) u103 103),(R Z2911 u88 88),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R Z7332 u24 24) u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2230 44),Z3186,(R Z5282 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z5777 u36 36),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1392 91),(R (R Z7677 u24 24) u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2580,Z3619⟩,⟨⟨Z645,(R (R Z6476 u24 24) u88 88),Z645,Z645⟩,Z1545,(R (R Z2778 u38 38) u182 182),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z804,(R (R Z6974 u24 24) u88 88),Z804,Z804⟩,(R u102 (R u101 Z1934 101) 102),(R u121 Z2944 121),(R Z5021 u42 42)⟩,⟨⟨Z1030,Z7385,Z1030,Z1030⟩,(R (R (R Z2355 u38 38) u42 42) u174 174),Z3239,Z5408⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),Z5847,(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨(R u91 Z1426 91),Z7787,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2630,Z3880⟩,⟨⟨(R u10 Z678 10),(R (R Z6719 u24 24) u88 88),(R u10 Z678 10),(R u10 Z678 10)⟩,(R u91 Z1586 91),Z2837,(R (R (R Z4850 u8 8) u42 42) u72 72)⟩,⟨⟨Z830,Z7010,Z830,Z830⟩,(R (R (R Z2032 u36 36) u38 38) u168 168),(R u121 Z2982 121),(R Z5117 u36 36)⟩,⟨⟨(R u21 Z1101 21),Z7453,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2433 u103 103),Z3269,(R Z5475 u42 42)⟩⟩,⟨⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z6056 u24 24) u88 88),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,Z1501,Z2662,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z701,(R (R Z6826 u24 24) u88 88),Z701,Z701⟩,Z1648,Z2871,(R (R (R Z4872 u8 8) u42 42) u72 72)⟩,⟨⟨Z924,(R (R Z7110 u24 24) u88 88),Z924,Z924⟩,(R (R Z2164 u98 98) u108 108),(R Z3101 u108 108),(R Z5159 u42 42)⟩,⟨⟨Z1194,(R (R Z7509 u24 24) u88 88),Z1194,Z1194⟩,Z2449,Z3291,Z5691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R Z5714 u36 36),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7542,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2455,Z3299⟩,⟨⟨(R u91 Z541 91),Z6084,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1506,Z2677,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z713,Z6893,Z713,Z713⟩,(R Z1656 u88 88),Z2888,(R (R Z4877 u8 8) u72 72)⟩,⟨⟨Z930,(R (R Z7116 u24 24) u88 88),Z930,Z930⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R u57 Z3118 57),Z5175⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5755 u36 36) u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1379 91),(R (R Z7659 u24 24) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2516 121),Z3510⟩,⟨⟨Z608,(R (R Z6356 u24 24) u88 88),Z608,Z608⟩,Z1530,Z2699,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z760,Z6935,Z760,Z760⟩,(R (R Z1865 u98 98) u108 108),(R u121 Z2932 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7339 u24 24) u88 88),Z985,Z985⟩,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z3200,(R Z5377 u36 36)⟩⟩,⟨⟨⟨Z187,(R Z5784 u36 36),Z187,Z187⟩,⟨(R u27 Z1398 27),(R (R Z7682 u24 24) u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2591 u98 98),Z3830⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6490 u24 24) u88 88),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1551,Z2794,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z813,(R (R Z6980 u24 24) u88 88),Z813,Z813⟩,(R u37 Z1959 37),(R u57 Z2950 57),Z5047⟩,⟨⟨(R Z1040 u88 88),Z7407,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2392,Z3257,Z5437⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5852,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1446,Z7811,Z1446,Z1446⟩,Z2645,(R (R (R Z4742 u8 8) u42 42) u72 72)⟩,⟨⟨(R u10 Z683 10),(R (R Z6767 u24 24) u88 88),(R u10 Z683 10),(R u10 Z683 10)⟩,(R u91 Z1597 91),(R (R Z2855 u103 103) u117 117),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z896,Z7025,Z896,Z896⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R u121 (R u91 Z3029 91) 121),Z5134⟩,⟨⟨Z1112,Z7467,Z1112,Z1112⟩,Z2438,Z3274,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5723 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7634 u24 24) u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2470,Z3306⟩,⟨⟨(R u91 Z550 91),(R (R Z6246 u24 24) u88 88),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1510,Z2682,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R Z722 u74 74),Z6917,(R Z722 u74 74),(R Z722 u74 74)⟩,(R (R (R Z1786 u33 33) u36 36) u163 163),Z2896,(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z934,Z7141,Z934,Z934⟩,Z2209,(R (R Z3155 u109 109) u117 117),Z5180⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5770 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1384 91),(R (R Z7664 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u34 Z2553 34),Z3568⟩,⟨⟨(R Z616 u108 108),(R (R Z6462 u24 24) u88 88),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1536,Z2753,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z768,(R (R Z6947 u24 24) u88 88),Z768,Z768⟩,(R Z1869 u108 108),(R u121 Z2937 121),Z4947⟩,⟨⟨Z1013,Z7347,Z1013,Z1013⟩,Z2329,Z3207,(R Z5383 u42 42)⟩⟩,⟨⟨⟨Z191,(R Z5799 u42 42),Z191,Z191⟩,⟨(R u27 Z1403 27),Z7699,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2600,Z3861⟩,⟨⟨Z671,Z6584,Z671,Z671⟩,(R u27 Z1560 27),(R u102 Z2798 102),(R (R (R Z4840 u8 8) u42 42) u72 72)⟩,⟨⟨Z822,Z6988,Z822,Z822⟩,(R u37 Z1969 37),(R u121 Z2973 121),Z5084⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R Z7428 u24 24) u88 88),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,Z2414,Z3262,(R Z5454 u36 36)⟩⟩,⟨⟨⟨Z406,Z5863,Z406,Z406⟩,⟨Z1476,Z7851,Z1476,Z1476⟩,Z2649,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z687,(R (R Z6794 u24 24) u88 88),Z687,Z687⟩,Z1622,Z2859,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨⟨Z913,Z7031,Z913,Z913⟩,Z2054,Z3052,Z5144⟩,⟨⟨Z1139,Z7480,Z1139,Z1139⟩,(R u44 Z2442 44),Z3278,(R Z5618 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5736,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1329,(R (R Z7640 u24 24) u88 88),Z1329,Z1329⟩,(R Z2482 u108 108),Z3311⟩,⟨⟨(R u91 Z558 91),(R (R Z6301 u24 24) u88 88),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1514,Z2687,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z751,Z6924,Z751,Z751⟩,Z1811,(R Z2907 u88 88),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z7296,(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z2220 u108 108),Z3178,Z5191⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5774 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1389 91),(R (R Z7674 u24 24) u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2563,Z3589⟩,⟨⟨Z622,(R (R Z6471 u24 24) u88 88),Z622,Z622⟩,Z1540,(R (R Z2774 u38 38) u182 182),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z777,Z6956,Z777,Z777⟩,(R u37 Z1885 37),(R u121 Z2941 121),Z4991⟩,⟨⟨Z1019,Z7376,Z1019,Z1019⟩,(R (R (R Z2351 u38 38) u42 42) u174 174),Z3211,Z5403⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R Z5812 u42 42),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1423 91),Z7775,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2623,Z3874⟩,⟨⟨Z675,Z6618,Z675,Z675⟩,(R u91 Z1580 91),Z2807,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z7005,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z1973 37),(R u121 Z2979 121),Z5108⟩,⟨⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R Z7432 u24 24) u88 88),(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,(R (R Z2429 u103 103) u109 109),Z3266,(R Z5470 u36 36)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z5982 u24 24) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1495 u85 85),Z2656,(R (R (R Z4759 u8 8) u42 42) u72 72)⟩,⟨⟨Z691,(R (R Z6823 u24 24) u88 88),Z691,Z691⟩,Z1642,Z2865,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨Z921,Z7091,Z921,Z921⟩,(R u121 Z2100 121),Z3096,(R Z5154 u36 36)⟩,⟨⟨Z1148,(R (R Z7506 u24 24) u88 88),Z1148,Z1148⟩,(R u44 Z2446 44),Z3282,(R Z5670 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1356 u74 74),(R (R Z7655 u24 24) u88 88),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R Z2486 u108 108),Z3315⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z6316,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1518,Z2693,(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z755,Z6929,Z755,Z755⟩,Z1850,(R u57 Z2923 57),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R Z7334 u24 24) u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 Z2233 44),Z3193,(R Z5317 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z5778 u36 36),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1393 91),(R (R Z7678 u24 24) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2582,Z3620⟩,⟨⟨Z647,(R (R Z6478 u24 24) u88 88),Z647,Z647⟩,Z1546,Z2790,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z806,(R (R Z6976 u24 24) u88 88),Z806,Z806⟩,(R u102 (R u101 Z1935 101) 102),(R u121 Z2945 121),(R Z5022 u42 42)⟩,⟨⟨Z1031,Z7387,Z1031,Z1031⟩,Z2371,Z3245,Z5409⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5848,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1427 91),Z7790,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2632,Z3881⟩,⟨⟨Z679,Z6722,Z679,Z679⟩,(R u91 Z1590 91),Z2839,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7011,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z2998,Z5123⟩,⟨⟨(R u21 Z1102 21),Z7458,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R (R Z2434 u103 103) u109 109),Z3270,(R (R Z5542 u36 36) u42 42)⟩⟩,⟨⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z6068,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,Z1502,Z2665,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z705,(R (R Z6827 u24 24) u88 88),Z705,Z705⟩,Z1651,Z2873,(R (R (R Z4873 u8 8) u42 42) u72 72)⟩,⟨⟨Z925,(R (R Z7112 u24 24) u88 88),Z925,Z925⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z3102 u108 108),(R Z5162 u42 42)⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R (R Z7510 u24 24) u88 88),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2450,Z3293,(R (R Z5708 u36 36) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5718 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7553,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2464,Z3300⟩,⟨⟨(R u91 Z544 91),Z6090,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1507,Z2678,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z717,Z6895,Z717,Z717⟩,(R Z1657 u88 88),Z2890,(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z931,(R (R Z7117 u24 24) u88 88),Z931,Z931⟩,Z2170,(R u121 Z3132 121),Z5176⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5756 u36 36) u42 42),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1380 91),(R (R Z7661 u24 24) u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2529 121),Z3512⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z6450 u24 24) u88 88),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1532,(R u37 Z2703 37),(R (R (R Z4804 u8 8) u42 42) u72 72)⟩,⟨⟨Z761,Z6938,Z761,Z761⟩,(R (R Z1866 u98 98) u108 108),(R u121 Z2933 121),Z4910⟩,⟨⟨Z989,(R (R Z7340 u24 24) u88 88),Z989,Z989⟩,(R u37 Z2278 37),Z3202,(R Z5378 u36 36)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5789 u42 42),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1399 27),(R (R Z7683 u24 24) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2592 u98 98),Z3841⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6570,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1552,(R u102 Z2795 102),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z815,(R (R Z6981 u24 24) u88 88),Z815,Z815⟩,(R u37 Z1960 37),(R u57 Z2951 57),(R Z5079 u42 42)⟩,⟨⟨(R Z1041 u88 88),(R (R Z7423 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2401,Z3258,Z5441⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5853,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1447,Z7836,Z1447,Z1447⟩,Z2646,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u10 Z684 10),(R (R Z6781 u24 24) u88 88),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u91 Z1598 91),(R (R Z2856 u103 103) u117 117),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72)⟩,⟨⟨Z898,Z7026,Z898,Z898⟩,(R u102 Z2048 102),(R u121 (R u91 Z3038 91) 121),Z5136⟩,⟨⟨Z1114,Z7474,Z1114,Z1114⟩,Z2439,Z3275,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5724 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7635 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2471,Z3308⟩,⟨⟨(R u91 Z554 91),(R (R Z6248 u24 24) u88 88),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1511,Z2683,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z723 u74 74),(R (R Z6920 u24 24) u88 88),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R (R Z1787 u33 33) u36 36) u163 163),Z2897,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z935,Z7144,Z935,Z935⟩,Z2211,Z3158,Z5187⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5771 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1385 91),(R (R Z7665 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2554,Z3570⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z6464 u24 24) u88 88),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1537,Z2755,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z770,Z6951,Z770,Z770⟩,(R (R Z1870 u98 98) u108 108),(R u121 Z2938 121),Z4948⟩,⟨⟨(R Z1014 u24 24),Z7349,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2332,Z3208,(R Z5386 u42 42)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5800 u42 42),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1404 27),Z7701,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2613,Z3862⟩,⟨⟨(R u10 Z672 10),Z6588,(R u10 Z672 10),(R u10 Z672 10)⟩,(R u27 Z1565 27),(R u102 Z2799 102),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z7001,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 Z1970 37),(R u121 Z2974 121),Z5085⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R Z7429 u24 24) u88 88),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,Z2415,Z3263,Z5462⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z5869,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1477,Z2651,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u10 Z688 10),(R (R Z6818 u24 24) u88 88),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1629,Z2861,(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨Z914,Z7033,Z914,Z914⟩,(R (R Z2062 u72 72) u103 103),(R u44 Z3069 44),Z5145⟩,⟨⟨Z1140,Z7482,Z1140,Z1140⟩,Z2443,Z3279,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1344,(R (R Z7642 u24 24) u88 88),Z1344,Z1344⟩,(R Z2483 u108 108),Z3312⟩,⟨⟨Z560,(R (R Z6302 u24 24) u88 88),Z560,Z560⟩,Z1515,Z2688,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z752,Z6926,Z752,Z752⟩,(R (R Z1813 u97 97) u103 103),(R Z2909 u88 88),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z7301,(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2221 u108 108),Z3180,(R Z5199 u42 42)⟩⟩,⟨⟨⟨Z141,(R Z5775 u36 36),Z141,Z141⟩,⟨(R u91 Z1390 91),(R (R Z7675 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2571,Z3596⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R (R Z6472 u24 24) u88 88),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,Z1541,(R (R Z2776 u38 38) u182 182),(R (R (R Z4817 u8 8) u42 42) u72 72)⟩,⟨⟨Z790,(R (R Z6971 u24 24) u88 88),Z790,Z790⟩,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R u121 Z2942 121),Z5010⟩,⟨⟨Z1025,Z7383,Z1025,Z1025⟩,(R (R Z2353 u38 38) u174 174),Z3219,Z5404⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R Z5813 u42 42),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1424 91),Z7783,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2626,Z3875⟩,⟨⟨(R u10 Z676 10),Z6672,(R u10 Z676 10),(R u10 Z676 10)⟩,(R u91 Z1584 91),Z2813,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),Z7006,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z1974 37),(R u121 Z2980 121),Z5115⟩,⟨⟨Z1095,(R (R Z7433 u24 24) u88 88),Z1095,Z1095⟩,(R (R Z2430 u103 103) u109 109),Z3267,(R Z5471 u36 36)⟩⟩,⟨⟨⟨(R Z455 u74 74),Z6044,(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1499 u85 85),Z2658,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z699,(R (R Z6824 u24 24) u88 88),Z699,Z699⟩,Z1644,Z2867,(R (R (R Z4869 u8 8) u42 42) u72 72)⟩,⟨⟨Z922,(R (R Z7107 u24 24) u88 88),Z922,Z922⟩,(R u121 Z2106 121),(R Z3099 u108 108),(R Z5155 u36 36)⟩,⟨⟨(R u21 Z1164 21),(R (R Z7507 u24 24) u88 88),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u44 Z2447 44),Z3283,(R Z5674 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5751,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1357 u74 74),(R (R Z7656 u24 24) u88 88),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R Z2487 u108 108),Z3316⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z6353 u24 24) u88 88),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1519,Z2694,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z757,Z6930,Z757,Z757⟩,Z1851,(R u57 Z2929 57),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z7335 u24 24) u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2242 44),Z3195,Z5321⟩⟩,⟨⟨⟨Z176,(R Z5779 u36 36),Z176,Z176⟩,⟨Z1394,(R (R Z7679 u24 24) u88 88),Z1394,Z1394⟩,Z2585,Z3776⟩,⟨⟨Z650,(R (R Z6482 u24 24) u88 88),Z650,Z650⟩,Z1548,(R u102 Z2791 102),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨Z807,(R (R Z6977 u24 24) u88 88),Z807,Z807⟩,(R u102 (R u101 Z1939 101) 102),Z2946,(R Z5026 u42 42)⟩,⟨⟨Z1035,Z7394,Z1035,Z1035⟩,(R Z2378 u109 109),Z3246,Z5412⟩⟩,⟨⟨⟨Z300,Z5849,Z300,Z300⟩,⟨(R u91 Z1428 91),Z7793,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2639,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z680,Z6723,Z680,Z680⟩,(R u91 Z1591 91),Z2841,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z7022,(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R u57 (R u27 Z3003 27) 57),Z5125⟩,⟨⟨(R u21 Z1103 21),Z7460,(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2435,Z3271,Z5587⟩⟩,⟨⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z6070,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,Z1503,(R (R Z2670 u36 36) u180 180),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z707,(R (R Z6828 u24 24) u88 88),Z707,Z707⟩,(R Z1653 u88 88),Z2876,(R (R (R Z4874 u8 8) u42 42) u72 72)⟩,⟨⟨Z926,(R (R Z7113 u24 24) u88 88),Z926,Z926⟩,(R (R Z2166 u74 74) u108 108),(R Z3103 u108 108),(R Z5163 u42 42)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R (R Z7511 u24 24) u88 88),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2451,Z3294,(R Z5710 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19801 ok19801)
