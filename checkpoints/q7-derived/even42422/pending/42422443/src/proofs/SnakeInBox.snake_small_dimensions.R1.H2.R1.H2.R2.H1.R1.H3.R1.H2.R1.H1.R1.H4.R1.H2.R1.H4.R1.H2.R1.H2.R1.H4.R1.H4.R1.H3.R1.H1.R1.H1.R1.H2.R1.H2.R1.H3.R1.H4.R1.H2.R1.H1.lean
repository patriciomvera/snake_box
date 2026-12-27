import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s10076 : Store4 := (node (node (node (node (node (lf 1138823) (lf 778331) (lf 1466496) (lf 1138823)) (node (lf 855771350710796430) (lf 132507057627309) (lf 1343642) (lf 855771350710796430)) (node (lf 9224227824150620029082) (lf 70927023841401) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925339) (lf 1117009268907638868) (lf 1925339) (lf 1925339))) (node (node (lf 92919001391241) (lf 140202699579551) (lf 130851816931438) (lf 92919001391241)) (node (lf 11342766217) (lf 1974385) (lf 14899773534) (lf 11342766217)) (node (lf 17114325151) (lf 70926084087873) (lf 17114325151) (lf 17114325151)) (node (lf 16040730831) (lf 95669055520814) (lf 16040730831) (lf 16040730831))) (node (node (lf 13959831694) (lf 15369543845) (lf 1062958372838277190) (lf 13959831694)) (node (lf 130854635823246) (lf 2056403) (lf 936857587298205766) (lf 130854635823246)) (node (lf 8486430125394151096454) (lf 3318163) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506252353681) (lf 1117024658647875696) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 14429642887) (lf 16712081577) (lf 1605780) (lf 14429642887)) (node (lf 1564851) (lf 9372081034554964132026) (lf 1564851) (lf 1564851)) (node (lf 13490495625) (lf 107215270019136) (lf 13490495625) (lf 13490495625)) (node (lf 14430036119) (lf 135805524836460) (lf 14430036119) (lf 14430036119)))) (node (node (node (lf 1335443) (lf 16846119067) (lf 12013830272) (lf 1335443)) (node (lf 15235063971) (lf 69826572574823) (lf 14899429470) (lf 15235063971)) (node (lf 106115557138605) (lf 70927023808609) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906480325) (lf 1035951072684589152) (lf 15906480325) (lf 15906480325))) (node (node (lf 900812294652559497) (lf 8657838175) (lf 1605768) (lf 900812294652559497)) (node (lf 19999309870) (lf 7584211025) (lf 114362497499206) (lf 19999309870)) (node (lf 12953551032) (lf 3162411) (lf 12953551032) (lf 12953551032)) (node (lf 13893165199) (lf 136350985748600) (lf 13893165199) (lf 13893165199))) (node (node (lf 14161240211) (lf 16040911047) (lf 1071986462813962348) (lf 14161240211)) (node (lf 1482931) (lf 16980549845) (lf 114362363674704) (lf 1482931)) (node (lf 13490512069) (lf 3309933) (lf 13490512069) (lf 13490512069)) (node (lf 8855446076609906966672) (lf 1144050654458658936) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 10268876937) (lf 7449976939) (lf 15838904428) (lf 10268876937)) (node (lf 1564823) (lf 139105000128748) (lf 1564823) (lf 1564823)) (node (lf 1646729) (lf 900827139535339566) (lf 1646729) (lf 1646729)) (node (lf 16711950551) (lf 98417297702926) (lf 16711950551) (lf 16711950551)))) (node (node (node (lf 9597689991) (lf 1567320846489043028) (lf 1071971072536854608) (lf 9597689991)) (node (lf 1026919682362613922) (lf 140203907735759) (lf 13288898630) (lf 1026919682362613922)) (node (lf 1135012671898730668) (lf 70926889590897) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7449747535) (lf 1144037463741677664) (lf 7449747535) (lf 7449747535))) (node (node (lf 148439304617999) (lf 15369789603) (lf 15838806124) (lf 148439304617999)) (node (lf 385039) (lf 16175194349) (lf 130855843250256) (lf 385039)) (node (lf 1859779) (lf 3309873) (lf 1859779) (lf 1859779)) (node (lf 1513271052884099144) (lf 1116988374764159022) (lf 1513271052884099144) (lf 1513271052884099144))) (node (node (lf 954862087250813074) (lf 16175128805) (lf 13154500622) (lf 954862087250813074)) (node (lf 103916265447573) (lf 2089207) (lf 8781713142954398154832) (lf 103916265447573)) (node (lf 114912455614601) (lf 3187075) (lf 114912455614601) (lf 114912455614601)) (node (lf 14295916741) (lf 1116988376643207214) (lf 14295916741) (lf 14295916741))) (node (node (lf 981871590588432522) (lf 16040943843) (lf 114362363838544) (lf 981871590588432522)) (node (lf 12416622761) (lf 2089087) (lf 12416622761) (lf 12416622761)) (node (lf 1679555) (lf 1080971124630487086) (lf 1679555) (lf 1679555)) (node (lf 16711852185) (lf 1466516) (lf 16711852185) (lf 16711852185)))) (node (node (node (lf 10134610055) (lf 140202833862875) (lf 1062927586512699406) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 9372026984762366017742) (lf 1343616) (lf 8486285992611741450374)) (node (lf 12819325087) (lf 70926889394241) (lf 12819325087) (lf 12819325087)) (node (lf 6375989263) (lf 1144046259834699888) (lf 6375989263) (lf 6375989263))) (node (node (lf 7600842271574581174410) (lf 15369789605) (lf 108862658117702) (lf 7600842271574581174410)) (node (lf 131404458745999) (lf 132507124990160) (lf 14899216478) (lf 131404458745999)) (node (lf 1026937276964839618) (lf 3211601) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132506252353741) (lf 1135012668878323776) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 14429659287) (lf 16175112393) (lf 1071964472984059918) (lf 14429659287)) (node (lf 1515699) (lf 17114833147) (lf 1515699) (lf 1515699)) (node (lf 14027399365) (lf 138551552508028) (lf 14027399365) (lf 14027399365)) (node (lf 16443416725) (lf 12013830280) (lf 16443416725) (lf 16443416725))) (node (node (lf 105014032031887) (lf 1639378441600868458) (lf 1071971070456479824) (lf 105014032031887)) (node (lf 16711688377) (lf 1148555360443678942) (lf 16711688377) (lf 16711688377)) (node (lf 1695939) (lf 1135014321366990912) (lf 1695939) (lf 1695939)) (node (lf 1117015867253227672) (lf 1605811) (lf 1117015867253227672) (lf 1117015867253227672))))) (node (node (node (node (lf 1204359) (lf 16846151899) (lf 13154803876) (lf 1204359)) (node (lf 999903581552459926) (lf 9298240007368016167116) (lf 1540250) (lf 999903581552459926)) (node (lf 1126004372998078618) (lf 70927023841377) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8634058124478226382986) (lf 1135023667417153620) (lf 8634058124478226382986) (lf 8634058124478226382986))) (node (node (lf 900803498022609030) (lf 140202699514015) (lf 1261704) (lf 900803498022609030)) (node (lf 101716168319113) (lf 70926084202605) (lf 15839297644) (lf 101716168319113)) (node (lf 106115624304824) (lf 3162383) (lf 106115624304824) (lf 106115624304824)) (node (lf 14027448463) (lf 105564660170816) (lf 14027448463) (lf 14027448463))) (node (node (lf 13959831688) (lf 130307497435301) (lf 1071965572093034566) (lf 13959831688)) (node (lf 1071961176664227982) (lf 2056371) (lf 999907982081507398) (lf 1071961176664227982)) (node (lf 8486466154191170060422) (lf 3178861) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855446076609906966728) (lf 1135039057157390448) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 10268893333) (lf 1080990369708572840) (lf 13288767558) (lf 10268893333)) (node (lf 1466535) (lf 8658067565) (lf 1466535) (lf 1466535)) (node (lf 13490495625) (lf 123158389948512) (lf 13490495625) (lf 13490495625)) (node (lf 9076798001593970114710) (lf 130853897306222) (lf 9076798001593970114710) (lf 9076798001593970114710)))) (node (node (node (lf 1597587) (lf 1024091) (lf 135802975191110) (lf 1597587)) (node (lf 1017911383462019235) (lf 110620845065368920025317422) (lf 15838953580) (lf 1017911383462019235)) (node (lf 139101174472877) (lf 70927023808577) (lf 139101174472877) (lf 139101174472877)) (node (lf 1695823) (lf 1080987068958376032) (lf 1695823) (lf 1695823))) (node (node (lf 1171595) (lf 8657838161) (lf 13288669254) (lf 1171595)) (node (lf 130304812884133) (lf 8657969261) (lf 129755660517446) (lf 130304812884133)) (node (lf 1614019) (lf 3195179) (lf 1614019) (lf 1614019)) (node (lf 14966972559) (lf 138550009004156) (lf 14966972559) (lf 14966972559))) (node (node (lf 117110136316053) (lf 16040911015) (lf 9933275150) (lf 117110136316053)) (node (lf 1532083) (lf 16980549813) (lf 1071978770259099742) (lf 1532083)) (node (lf 13490512069) (lf 3211631) (lf 13490512069) (lf 13490512069)) (node (lf 14430150867) (lf 1144052853481914492) (lf 14430150867) (lf 14430150867))) (node (node (lf 12416393365) (lf 893035) (lf 15973122158) (lf 12416393365)) (node (lf 2023575) (lf 139105000128700) (lf 2023575) (lf 2023575)) (node (lf 876623) (lf 963877534318641198) (lf 876623) (lf 876623)) (node (lf 16711868569) (lf 107764153171982) (lf 16711868569) (lf 16711868569)))) (node (node (node (lf 10134560903) (lf 1826911) (lf 129754385612908) (lf 10134560903)) (node (lf 11745435815) (lf 140203907735727) (lf 13959987280) (lf 11745435815)) (node (lf 12953575599) (lf 70926889590881) (lf 12953575599) (lf 12953575599)) (node (lf 5436465167) (lf 1135033563021803622) (lf 5436465167) (lf 5436465167))) (node (node (lf 87420906365063) (lf 8634112179769926238370) (lf 15973023854) (lf 87420906365063)) (node (lf 909359) (lf 132507192107217) (lf 13959692368) (lf 909359)) (node (lf 954875284611965122) (lf 3350935) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1513271053890756686) (lf 1008911879311720512) (lf 1513271053890756686) (lf 1513271053890756686))) (node (node (lf 116560313360530) (lf 15504023721) (lf 114358739402766) (lf 116560313360530)) (node (lf 103915996881045) (lf 2023655) (lf 103915996881045) (lf 103915996881045)) (node (lf 1646791) (lf 3219847) (lf 1646791) (lf 1646791)) (node (lf 14295916693) (lf 1144009974407479342) (lf 14295916693) (lf 14295916693))) (node (node (lf 981886983751221386) (lf 16846282987) (lf 130855038255214) (lf 981886983751221386)) (node (lf 12416622745) (lf 140204578824415) (lf 12416622745) (lf 12416622745)) (node (lf 1794253) (lf 1144021519413788718) (lf 1794253) (lf 1794253)) (node (lf 16711950537) (lf 130853897404526) (lf 16711950537) (lf 16711950537)))) (node (node (node (lf 11208351879) (lf 140202833862815) (lf 1212552) (lf 11208351879)) (node (lf 1384489) (lf 8855513644349823500462) (lf 1605820) (lf 1384489)) (node (lf 17114325179) (lf 70926621089889) (lf 17114325179) (lf 17114325179)) (node (lf 7449731087) (lf 1135043458626453624) (lf 7449731087) (lf 7449731087))) (node (node (lf 7600842271574514024582) (lf 15906676933) (lf 108864805601350) (lf 7600842271574514024582)) (node (lf 104465350049934) (lf 2023669) (lf 130857722298476) (lf 104465350049934)) (node (lf 56630687899719) (lf 3293521) (lf 56630687899719) (lf 56630687899719)) (node (lf 132505178579089) (lf 1144019868133081152) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 10671546515) (lf 16175112361) (lf 1261716) (lf 10671546515)) (node (lf 1564857) (lf 17114816747) (lf 1564857) (lf 1564857)) (node (lf 14027399365) (lf 139651064135806) (lf 14027399365) (lf 14027399365)) (node (lf 1098995421161226388) (lf 13154803848) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 122606218076303) (lf 1639378441600868452) (lf 1071978767037874270) (lf 122606218076303)) (node (lf 12416524441) (lf 1148555360443678910) (lf 12416524441) (lf 12416524441)) (node (lf 1794255) (lf 1144021520621748288) (lf 1794255) (lf 1794255)) (node (lf 1117010369560772760) (lf 2023620) (lf 1117010369560772760) (lf 1117010369560772760))))) (node (node (node (node (lf 1335431) (lf 14967070875) (lf 108863664980038) (lf 1335431)) (node (lf 999903581552427150) (lf 8855504637150434525356) (lf 1605786) (lf 999903581552427150)) (node (lf 106115557187757) (lf 70927023841345) (lf 106115557187757) (lf 106115557187757)) (node (lf 14027432133) (lf 1008923977362178134) (lf 14027432133) (lf 14027432133))) (node (node (lf 900812294115631238) (lf 9371954918371161129118) (lf 1343624) (lf 900812294115631238)) (node (lf 11342749833) (lf 70926084202577) (lf 15973515374) (lf 11342749833)) (node (lf 12953567420) (lf 3211535) (lf 12953567420) (lf 12953567420)) (node (lf 14966972615) (lf 123156846215264) (lf 14966972615) (lf 14966972615))) (node (node (lf 10403094675) (lf 1892455) (lf 114358337142864) (lf 10403094675)) (node (lf 167133283991592) (lf 9224480056518695862450) (lf 1062958376864809030) (lf 167133283991592)) (node (lf 8486466157489704943750) (lf 3195245) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8265082710607389065360) (lf 1144046256412147824) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 10268893321) (lf 1117019166727536808) (lf 13959856208) (lf 10268893321)) (node (lf 1466519) (lf 139105067180221) (lf 1466519) (lf 1466519)) (node (lf 1712329) (lf 136352529481848) (lf 1712329) (lf 1712329)) (node (lf 16711868629) (lf 12013600896) (lf 16711868629) (lf 16711868629)))) (node (node (node (lf 1597603) (lf 794709) (lf 114362364092496) (lf 1597603)) (node (lf 810742502202319010) (lf 140203907735787) (lf 15973171310) (lf 810742502202319010)) (node (lf 139100905971885) (lf 70927023743041) (lf 139100905971885) (lf 139100905971885)) (node (lf 5436465223) (lf 1117015865977405536) (lf 5436465223) (lf 5436465223))) (node (node (lf 1269899) (lf 15101321425) (lf 13959757904) (lf 1269899)) (node (lf 15839109284) (lf 7584194641) (lf 130855172161606) (lf 15839109284)) (node (lf 1630403) (lf 3326251) (lf 1630403) (lf 1630403)) (node (lf 16040714383) (lf 139649520631934) (lf 16040714383) (lf 16040714383))) (node (node (lf 98966248267922) (lf 131407143297191) (lf 1071938084704993294) (lf 98966248267922)) (node (lf 1466531) (lf 16443416757) (lf 1071986466840494188) (lf 1466531)) (node (lf 110514274869385) (lf 3285391) (lf 110514274869385) (lf 110514274869385)) (node (lf 8043744303020015894674) (lf 864786797510000686) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 12416393353) (lf 909419) (lf 1212544) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 139105000063164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 181426532859982) (lf 1008913530592428078) (lf 181426532859982) (lf 181426532859982)) (node (lf 16711950549) (lf 936847138313863182) (lf 16711950549) (lf 16711950549)))) (node (node (node (lf 11208302727) (lf 69825498701855) (lf 9530572814) (lf 11208302727)) (node (lf 15503532199) (lf 140203773485231) (lf 15839035500) (lf 15503532199)) (node (lf 12953575583) (lf 70926889590849) (lf 12953575583) (lf 12953575583)) (node (lf 6375989319) (lf 1117024662070427760) (lf 6375989319) (lf 6375989319))) (node (node (lf 7600770206283894702214) (lf 1876069) (lf 1114240) (lf 7600770206283894702214)) (node (lf 7449468943) (lf 16175194321) (lf 129757271130206) (lf 7449468943)) (node (lf 1026932878649893058) (lf 3195211) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709085556937) (lf 1080969473349779520) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 116560313385109) (lf 16712081639) (lf 129751902421006) (lf 116560313385109)) (node (lf 134702859460757) (lf 2023639) (lf 134702859460757) (lf 134702859460757)) (node (lf 13490512009) (lf 13087637648) (lf 13490512009) (lf 13490512009)) (node (lf 16443416773) (lf 98415821258766) (lf 16443416773) (lf 16443416773))) (node (node (lf 8043618172539877081226) (lf 1941613) (lf 1071965572898340934) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 140204578824383) (lf 12953526441) (lf 12953526441)) (node (lf 1925325) (lf 1008913531800387648) (lf 1925325) (lf 1925325)) (node (lf 16711950489) (lf 1466522) (lf 16711950489) (lf 16711950489)))) (node (node (node (lf 13355835527) (lf 140202699612375) (lf 11007066248) (lf 13355835527)) (node (lf 92919941079177) (lf 9372026984762365821102) (lf 13289160774) (lf 92919941079177)) (node (lf 12819226783) (lf 70926621089857) (lf 12819226783) (lf 12819226783)) (node (lf 14027448519) (lf 1144050657881211000) (lf 14027448519) (lf 14027448519))) (node (node (lf 114908697059465) (lf 15906676901) (lf 129755526529132) (lf 114908697059465)) (node (lf 130854635823270) (lf 2056437) (lf 936857585150722118) (lf 130854635823270)) (node (lf 8486466157489772093634) (lf 3277149) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506252353737) (lf 1135030261064368224) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 14429642899) (lf 16711983273) (lf 1343636) (lf 14429642899)) (node (lf 1515687) (lf 17114816731) (lf 1515687) (lf 1515687)) (node (lf 114912455598217) (lf 878297595452440606) (lf 114912455598217) (lf 114912455598217)) (node (lf 1761367) (lf 108863664750662) (lf 1761367) (lf 1761367))) (node (node (lf 122606218043535) (lf 132507057823917) (lf 1071986463619268716) (lf 122606218043535)) (node (lf 105016045559963) (lf 1148555360443547838) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794243) (lf 1008916280780783688) (lf 1794243) (lf 1794243)) (node (lf 1117015867253129368) (lf 16577511494) (lf 1117015867253129368) (lf 1117015867253129368))))) (node (node (node (node (lf 1597575) (lf 14698569883) (lf 114361223118928) (lf 1597575)) (node (lf 11208532131) (lf 9298226494919463764140) (lf 13959905360) (lf 11208532131)) (node (lf 103916399665325) (lf 70927023808625) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906513101) (lf 1135024766928781398) (lf 15906513101) (lf 15906513101))) (node (node (lf 900812294652502150) (lf 6510338129) (lf 1540232) (lf 900812294652502150)) (node (lf 12416524425) (lf 8657969263) (lf 1605760) (lf 12416524425)) (node (lf 12953567416) (lf 3293455) (lf 12953567416) (lf 12953567416)) (node (lf 16040714439) (lf 131952939237488) (lf 16040714439) (lf 16040714439))) (node (node (lf 14161191059) (lf 16040911075) (lf 1062971566977810526) (lf 14161191059)) (node (lf 167133284139054) (lf 16980582645) (lf 1071965576119566406) (lf 167133284139054)) (node (lf 1646665) (lf 3260781) (lf 1646665) (lf 1646665)) (node (lf 8855378520966094717072) (lf 1135043455203901560) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 101715094446217) (lf 1117024664285675688) (lf 14899380318) (lf 101715094446217)) (node (lf 1564839) (lf 139104664527037) (lf 1564839) (lf 1564839)) (node (lf 14027399305) (lf 139651064365182) (lf 14027399305) (lf 14027399305)) (node (lf 14430150809) (lf 12013649934) (lf 14430150809) (lf 14430150809)))) (node (node (node (lf 873787397950750854) (lf 1024097) (lf 1062963873282097232) (lf 873787397950750854)) (node (lf 1026915284316102818) (lf 132507192058031) (lf 1605796) (lf 1026915284316102818)) (node (lf 1135012671898730676) (lf 70927023611969) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6376005711) (lf 1135030264486920288) (lf 6376005711) (lf 6376005711))) (node (node (lf 1171471) (lf 15504023779) (lf 14899282014) (lf 1171471)) (node (lf 1433647) (lf 8657969233) (lf 13288603718) (lf 1433647)) (node (lf 1728707) (lf 3178801) (lf 1728707) (lf 1728707)) (node (lf 1712209) (lf 1080959577745129518) (lf 1712209) (lf 1712209))) (node (node (lf 116558434312338) (lf 9076870067985174806694) (lf 10335928334) (lf 116558434312338)) (node (lf 1466515) (lf 2040055) (lf 129755526463596) (lf 1466515)) (node (lf 14027399367) (lf 3342703) (lf 14027399367) (lf 14027399367)) (node (lf 1744981) (lf 1008901985586118702) (lf 1744981) (lf 1744981))) (node (node (lf 837756402512576650) (lf 16040960235) (lf 129753379143788) (lf 837756402512576650)) (node (lf 12953526453) (lf 139104597409980) (lf 12953526453) (lf 12953526453)) (node (lf 1695949) (lf 1035935128356700206) (lf 1695949) (lf 1695949)) (node (lf 15101239449) (lf 1071955127135223822) (lf 15101239449) (lf 15101239449)))) (node (node (node (lf 13355786375) (lf 105785658228184424664186958) (lf 107761670094862) (lf 13355786375)) (node (lf 15503581351) (lf 140203773255855) (lf 15973253230) (lf 15503581351)) (node (lf 17114341567) (lf 70926889525313) (lf 17114341567) (lf 17114341567)) (node (lf 5302181903) (lf 1135039060579942512) (lf 5302181903) (lf 5302181903))) (node (node (lf 7600842263877932630150) (lf 15369789637) (lf 13154680968) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 16175177937) (lf 130856782774366) (lf 131403384938639)) (node (lf 1026937276696404162) (lf 3178833) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132505178579145) (lf 1116998270368809024) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 10671562903) (lf 16712081637) (lf 130851414065166) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 2039993) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13490512009) (lf 136352529252472) (lf 13490512009) (lf 13490512009)) (node (lf 14295802005) (lf 1466504) (lf 14295802005) (lf 14295802005))) (node (node (lf 87421577519247) (lf 1639371844329750628) (lf 999913476418420816) (lf 87421577519247)) (node (lf 12953526425) (lf 140203773386943) (lf 12953526425) (lf 12953526425)) (node (lf 1679499) (lf 1116999922857476160) (lf 1679499) (lf 1679499)) (node (lf 1117015867253227720) (lf 2023578) (lf 1117015867253227720) (lf 1117015867253227720)))) (node (node (node (lf 13356032135) (lf 140202699612319) (lf 114359142514768) (lf 13356032135)) (node (lf 11342766245) (lf 9372022478413690945710) (lf 13960249424) (lf 11342766245)) (node (lf 17114325167) (lf 70926620958785) (lf 17114325167) (lf 17114325167)) (node (lf 14966989007) (lf 1144052856904466556) (lf 14966989007) (lf 14966989007))) (node (node (lf 9731948680) (lf 16443547845) (lf 130855038156910) (lf 9731948680)) (node (lf 130853629116558) (lf 2056439) (lf 129753378979948) (lf 130853629116558)) (node (lf 7896134315035445444742) (lf 3162463) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132505178546321) (lf 1144037460319125600) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 14429708439) (lf 16712081609) (lf 1540244) (lf 14429708439)) (node (lf 1515671) (lf 17114816699) (lf 1515671) (lf 1515671)) (node (lf 1646789) (lf 107214062059566) (lf 1646789) (lf 1646789)) (node (lf 14967038151) (lf 114361222889552) (lf 14967038151) (lf 14967038151))) (node (node (lf 122608365592719) (lf 139104396091565) (lf 129752305238124) (lf 122608365592719)) (node (lf 138001394393243) (lf 1148553160883421374) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925315) (lf 1135017070347386952) (lf 1925315) (lf 1925315)) (node (lf 1117015867118911640) (lf 16577822828) (lf 1117015867118911640) (lf 1117015867118911640))))))
set_option maxRecDepth 524288 in
private def p10076 : Prog := (q (q (ReplayFast.packedGroup 6 0x6bc072804101c6038405d83a1015a03340648401063e0ec412b809086a30f9c0c9847303650bc605982f085ff06b4269850300710bc605883ee81cb0fe40c4806b07e1033e15782ad0825032e07080e50196033c03785310a690a8e06680c90a1d08b6008822c81ff011407f807284d3075c131c15f026d04e60c48138845b04ac27f41cd82c213420e1c53100e505a60b2819f045a070a04cc1690399023606480cd0119006e00d8098840b0b8c1024143802e050a0a9c15304c50816151826880070814001429f80d2092a054c01d0352050429d809701510a2e16781fc84f3045c17f426984d209e2136c2f1053d092e0b484e081470324066809080eb091403a409d81460274076405780ae03b20e2c16900c901d61368074828b06a40a2409984960262054c351038a14ea03dc26d016602a203ac0b30515000e03d84d3000601d20a2c2d305aa00740a24435845610d22a2c2d3028914d606780cb00e5016e02d80570099149610485248a6706ac01d450785aa017c0764271832600c20d2c03d0349022613880888a0b0f241dd8315079513e602b808489e70294014447b89e60a6223cc22b036511de0a6813488eb057429a406580ca009a239c33706460d020efc1df02a604f2142c01d05090b360978504829300740a4415b82b6090429a4297829a04ca14ac32b0a5d05ae058816a81af0a5414b818280970b3402580d6889b03d4278442183e201321f9c11f05fd0d3e08f833c865b0d0429980c4847f05fc14f419d81ea049a054c28b033a02a20e6c06900510676196834e82a306740a8801702810696008823e832b089c0c781b2831700b410480ff0a0d055e16d8536812b055c23c809508ea065c226818b007a10820c5c1a50316055c23c809508ea065423d822d09f106960ab8479030a11ca04ac15708f20fcc0d2847b033211342108151007a02520d2c3530841012602481cc829304b40a481a482af063423a8193089a00740d7818f02ae11da2a1c14b048511de23b819108f507de0ce819f03c5016602c81f6827b069c09e45078a0e01ca0d8c191055206c22a0c21b00bb048417f400f80ba003a29fc2d305a20a6229ec2ad0365071608e80bc81a3068c0e2406780ce03440264529829214a229dc01d03520d3229cc2e3094514de16f82fa8a6b061409a433d85b20bf20e1c2b7030e070a08cc1190471084619e821083ab08ec0ea453386460cba298c2050109148e0b1852280d7057c035452f84d602a204ac1a9002e050404a813e86a7005c0968155034901b600b806c850b054c1a94157825a0a1208cc11900e501b60ab835280cb01b403280ec81af03cc06b452d8572099a03ec07d00fe03b2295c1ab030514a60c4806b83ae04ca002c0050121018e035806301d90d4e0d3835284c7092413145238312148a293c04d059a013a121c1890485011e02381cc89bf066c26f4525840e0b12121c2430269148e11d81348a43052c09a451f823e0bea142c153034904e611d81d70271075613782b1050907460e881d50589144e0eb85128a3b053400b802284f70b8c155827a8a37000c011413d849204f2289c161026508ce17182ab04f105b6135816c811302241194239808a01c2119c239048e08ca270c0a5004d0d4e124814086a306a400e8034868302c401840958022025202cc2d500b106960d284e0867f06ac2894333834e0d02196c333065905b61a9816c866b0d4419f416d866a05b227dc1970061138e09584fa89ab0b44271406f805a01ba039c02d00e501d60168074828b04b40a2413d825a04f2269c02b09a500ee015803a85f30b4417c42fb85a20bea038c02d00e1073609781cc826704ac09942ff85a20bfa06bc0c901ad093e169824e828704b40a1413f825a04fa119c131046504e60958138826f04ac09b408b819a022a01cc02b007100d60158034847f00ac26a41e385aa078a01bc1ad006d08de11b823f05891466009801501d900de015801b016e00da28bc12b030a04ca289c02b040a01ec2894515845a070a09ac12b0269040606581008a2701c400180348a230b7417e450f8482024212cc2590121023e002808e8a1b001c0c14345868a0d4c19c450b84e609c416245098256058409a45078016060a282c1310589140e00880428a03075c02744ff819e033400743418492052c0a0433186820cc227ec0a700ce009a1a4c34106910b7e148828d0305046e168811b05bd0bf616882fc89f7058409b44f982ca071227bc353068913d608b80f9024d03a6074812689a301a401142a7855e0aac15384d089e7047c14d44f1822e049a277c0df01b600b4015808085bf0b7c17e44ed822e1362000c02b000213ae013803e8207032c08144e981960b4416f82c489cf0b6417444e580d2009a081c2df02050bbe056810901210bb609d843a818309ac13c40bf817e039c0604099810e0262094c2ef057a0bb2092c12901b60492271c11705f913860ef813e828304b40a0434d805600da04ac02b006a00dc012802300be047407d809486530d44194433d869a0cf2195c3530655137e05a803089bb068415a81c689b709b405980a889b303dc093427784d609da26bc0a5004905ae018816b01510c8e1a8832289ab068c01b409585a6025407641038236040a080c11b05be0402269c1ad007501660f1805903fd) (q (ReplayFast.packedGroup 6 0x354274407382fa002c039811b00e1032606c831506160e7a046c08d01d2037c000808702520434059830b06c102ce06482cb016604341b340e981ea002c02982c90002037c04382e9020a0b6407780e906e90236043800106ee023406f812b025e04a407d82c903b6042408240fb81be04a407d8109821a0d9207dc00b00a603d2046c0ef071a0b4416c80fb011a0b34164820d070103ee190831f072903be077839106160e32077c31f061e0e72074c30906f5039e095812d05c61312061c0df025614e2030c2c709cd01361c7820d070500ee0f6804e801b059406140018002037c043817f026204ac0038179025a03bc09380e70226045c08a829d00760184127837106e60dbc14482ab0999000600080ef0a050006095800702f2002c000803b022a049c26c80e880030034092808702460424085804d008200040e080fa824704ac1af8061056a01041aa400d8246001c07c850302f20d34130825504ae037c095800d024a13c411f806105de0d7a091c0f90a06095412f80df02fa04ac097800702f204b404184f1024e08fc08a82b900760704030822502820da41ae837306de0db41b582150276130a026c12b00160d5c1ac830108c20d6c276804c8237086c08d4105801601340f7805281f703ec082839106020e3a082c30906260e7a07dc39b073a0c0c1c640f582561182077c12b001603dc074c0ef009a118206fc12b09360fec06f823d091d037e09583f9026a123a06ec319060a0e4205fc0bf07360c7c1c740d9873a0c141cd40cd8256126a05fc31506320e32059c2d105b20b32030c0b300c102f605e830d062e0e7a05ec399060a0e5a058c1970455021e09584a68107037c074408184de068404340618162116202bc14b027900ce07d80568013045408980388007138c29b4001822e049c07a800309b2002401981bf0002020403084d504f20b6c14982df04e2001c2754081822e048c26c8003024e03d407c8009006606fc0008081043a07040fe4081810205fc0ab4081837e03340038081004e0af401f841304e20bea040c1c1037e033400581ff009a1432019c117024e03740018043008200cc13c80bd07cd00ce14982fe8013000c0bb817102e605d40dd8281017e010417f82b8800704940828117024e037c2778151051a000c04080d90016087c0668040800705441498117024e13bc07a80df09b20494082812305a200cc00482fd043e000c04182df0016013422d40838376010c07a80dd011a0712004c291051a0b7417980090105054608b812701f21364091827905f615040a88221057a002c0ad400980e6062c00481bb0502010c0568259004d054616d82dd022e049c27782790446054205fc29304f2033415c82810a5602fa0adc04d0a1a07e20a8c183019a0a0415c412381de042409140978532025c14e414183c607dc112409385aa0a2a02bc09300ad036e06f80db010904d609a80ab050d04d617282e70599036608a8084819b067c0dd818281230904131401f803e09340a0408785660a7202dc42300b6122c291848480b71204242815b00b6121a03ec2a90395019e100827b05c608a4108834680b709d402d823508b609a4242405b8902122c156827706860ca426d8485091a0904156848308b6034c0d783f707ea09dc0b583430692113c194833b032a108c244852f015e0bfc02d807f013a0244004808700ce01f2030c1170a21015e08e8056801f018400740c783220a9423c40c3833e1452046c135011a033407080e3017a06941eb40a3829e0cba046c08d019a094406c80c3014611d4201408d811a030e06683d902b60f6a046c08d07d203340a88405026a0bc407082c3019a0bec15b80e301860a8427d83270662031c0cd81c1015a0f4c1e7830f0811066e05683a0811b0364051808d04fa08d4066815b04d60a840b584a281b304d40668261056e036405283e3054204d40668261056e0364052809b016a0f5206cc0e105860bec07180c301b2049c05682f1079a0f441e9830b0811033606680c5026a104411b809b05420fb405ac0b503360cb2066c0c5019a0f7a11bc0c5081a0a8c20341cb832e02d4196416b84ee0d0c191832902d50336066840c826b0ac415a8135081e072c11b83de84d70fac15183e8846f0f54119c193045702c41a082950649072e207828507be0f740e583e4826b0ad409a80a505460d420e5c18d04d608ac11983450a7904d615a80c5080d04ce0a5813d02ea09cc0998135039608da286c12f0256076a281c113024d023e04784d6850f05c40bf8286847f05e411f4021804209920e1c2cf05a60992040c081038601ba118c2db05f1022e118808a89a702e426940f1819203c40764143802e053428e802503ce094c0a144ff808614ea00dc09f003504660228118881f031420744e385b6060a270c24109c501d603a832e89a311ec05d4473853211ec28844138526147a0acc15903ae145a07fc20901fd10060f181f887df005c0a08253004906ce154819103650f9e008853287630c041dc43af869a047401a4351818a1032197c01d03520502138c02b035a143426941b1836208b619c81d58656136a072c18904761482067c18903a9031606283d707f20336015822c818b0f9c05880e5019e0314197832304e20f9a062c1af0082038c07080bb075e031c062809b06a2) (ReplayFast.packedGroup 6 0xbc01f8069008e120c1378013034214fc0c3802d00f601d402b404780d6004c0178461034205a4137853f00b6011402380ff00a20bf414c8097048e018c02a804b058a036c28381d30091014607e805100dd011e06581810472046404284f901d6017c02a80470a1501d610480450196149c29282eb045e0a0a010c0b10041003615a800c80d7128c058849c80cb026c05a402785420a9c013405783020192024c2070091010e040801280630acc0094003800612c2010c00309810076001849e802f000c2324015800612ca007c0030859002e0018492800b114c001c1af000a000c009801709490016154801d001e005c00283530941000e00180170945000e00b82330042001400a800f0062005c0028233004200440aa81a9027e0784001808d018a021c0054031802e123a010c01708a1005600a84a4802f003c0108005001e148c0188017096a12ec1138090802f010c00781af0082005a021c031055a005404584b680630d4c007c429000610ac007818f085e003c0c981490829003e001842b086a00c4007822b082900c6007853d06720cac0d784ff015e14ba007c00f00d6000c0d78013001e110c21d84390486051c0d8401d845a0652007c00f008611240d3801d001e10641f0843d018a015c124813303ba077c223808f0061010e007801d00fa1062007c01d001e150c0d78013082e01f421f400f886e14a4007401d803a010c21e801506661122021c075035e004c0214075835e004c21f8015802a06441548075036100c6100803080eb051c03a4091845a06ca035c0030881010e021806a8063064c1138195066e0c8c19a8031042e02bc136408f835e0a84157802680ab035402a407d83aa0c9426f40178a3a005c0a6807c811b0514205400b813a002a013c027099e12e404684c9004f009c25f824104d211fa03ec07d0286079c0478476804f12e40468026811f05bc09f408d855a022e0c78227011a14f203ec29702de05341f78136804f009c2224079833208aa013c16309260904052813704ce009c02081f109e5009e0b18241026e0294133801103e2009a035c14b0151006e11882f905ba01ea00ac1d50695004e0098015003501960bd8472808f074c023401b800a12a2009c2b104de006c11e81a704920a14009809f02a5002e0d3801700d60554005806480e701cc03c8317063a0f1a03cc3b706220ee2029c05300f20c7418683c880f30f0418583c480e70f0c1e083150769013e282804f07620eda038c121009901560ec805480d70b542a24053876a0edc18383ba80a3048408e829c80971494038403b82420cf200dc01b002a10e40728436804301b4002401b80da005400284bc802b005409c8003093d0056001841f0006148c23840078582001a009c4d10535003e20e852308dd00160018013035e010421583fd018a127400784ad000a1242007c00308561274291800e8027000c215801109220a7c231400f8956000c04984ae8007003c0018073002606bc02080c5048200540b18005014a070a00ac0c5035e010400d80150162105200dc523019e02ac213401588620ffc0024013801e06bc020800300e6109422e815f00d6075c1348069039a02640b781750a36004c00a825b04a6014429f847b01e1003e03980030112058400880c5001e024405680a50482006c125829f03de07c401081c509a601e422d400f80e6000c04480c508ba058400881ad0056144c03481d704d213f427281750142096c129825d0a7e11ec0fd80ed0116003a001c04b000600ec039808902c209d40d78041011e13cc0528241012207c4296403b8006012c05884568007012c0d7804100e6000c01d852308aa01f404d809908d1000e029843280030004001400f8002003a059c00101ad01ee0008182809701cc025808902c20ab4008818d01660904052809104960a7c0f88265048a01ec23540b3892e023e04984988113109412082690835012e039803b0022012c0b08243053e11a2025c523092900ee2188139083500160b182410112029405684f30a1204dc047800502e605d4025803b01e6043428c81d105ea0b82056c16309ad024e1028345018d01ce21481af091e02940398460811b0ce427b80c1041605b2043c4d300f2016a039c07300820262039c011053d014e29184ba809f0c1418583c6809b000428884e305f900ee083804a80430b4c0108092803702dc00d401f82ba145a005c1a7003d001e15e81da800303d400080730016014a000c0730002037c043812b000e04a40868461016600ec1b0830f06c500ee00581f50075001e0468087009a013c03980bd04c2095412f812b000e04b41cf837f07260c3c1c781f503d2009c1768386811b021c026804f011a0372027c04d0002021c1bd8379060602341ba404d8002013c0268379011a083c1ba40538842014a027c07301be0182026c07301be021c0958007001604b404680bf04c2095412f804d004e118402781e5015a0e1c1bf82ed0725013603980df010e07c40f580ad009902fe05f839706420e3a05fc31706320e2a056c31901ce0e141be813b07110236039800b03ea07b402780f480e700040398087011a030c1bc4073810e023405f80c900e6040c056808d0002043c06640ad810e023405f80c900e6000406f80f501b2033408880d301590366098812f0202))) (q (ReplayFast.packedGroup 5 0x7cc0088029009200da007c0f900110006000800b8082116a000c0050002061c01c8005004e00ac008800a80030014015800108be042c00f800f04fe00e4013802c801f0014012800f004500e615d82bf05d100d6090803d0069007e1a7803b0069005e00b83bb07720c0c1d94017802e0f2c18c83be802f0c1418783bc800700e400b4001800a00041d6800307460c34187830b074e0e941d4826103ea06f4014400380020eb4002802b001200c407b80f900520ea41838309074e06f41d24001800a00ac00180010041000e002802b00060e9c0db801f0746113400480f70051007e0028003074e06e41d28187063e0c6400f4003800a061c00183a3063a0c5c00fc3a900c20eaa001c005005613d4226800901ee0ea4014831b036a0e92000c02b0006007c17b802500020a4c10f8034806f011402580ec80130024093403180120672016c02b0022006c005c02d005e002c018400d80860a3c0064033803200dc076402d8056004400d803e8017002c0198017802e00b2005c00b005900a6014802c8097029c0164045814200b201cc069005900be0b3802c803700e40164011802200b2001c0030035007e017801e804b00ac0e440238056071a00bc0110045002e0088024800b002c00b4003800a000a00fc2190436011401a401d80ba0fcc01a400b805a002c00e4013803e00b2001c013000500360518002800b0014006401b800a006a000c00500010026004800280930ebc0014047850a000a022c0050165010e29d8002806f00dc0014041867e000a01fc34d000500f605c8002807300f400140118022000a01ac039000500c601a8002805f06ac001402b8346000a00fc15d003d0086002800300e2008401c401f800600440c2803d003e03440f780228033000c00c80770069003e0f98052800b00ac001c00500060564007402d811210a2009c2fb00fe004a013c3f902b20fc2010c11f0099004e08f80388017075c00540038006112a007c00308a1002e00e84e1001500160018004801b080c16d807a8007004c03e800d00060084291800e804300340138021099613341a980b1098d00860068159012a0082013c213005e00340168041003a005c001851302c201a40c48029004e0192016c079005a056403e800e805b11842918468802701f40094021845611f2009c00d0865003e00984a4801b003c0108013030a0032010c013001e056420d846d08ce11d400f823b046a073c0338468801f016c0098017001e01140348500802710a40368013056a004c01880210945004e017806b002605a401680e101c60b0c17e80bb008500b6035801302ca061c26e816908c2) (q (ReplayFast.packedGroup 2 0x14009802b001e0044010801d006a0bf41608007001201cc0db800d03720162004c02b0106002407b8017029e06d4200401783f6011c0f14011801e0004002802b009e002401880f7005e00a2007c2d7059e002c00280270056116c007801d006a00ca007c0050056116c00c800f059e0004013801703ea) (ReplayFast.packedGroup 0 0x80150002004c2534001800a006c0028001005e000a000c00b0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10076 : (runProg 5 (evenMask 217) (s10076,get4 s10076 0) p10076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h70 h80 h85 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := negOk (f:=f) (i:=134) (fun eq => h134 ((endpointIff z 5 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u2 := (R (R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38) u134 134)
  have u14 := (R (R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38) u134 134)
  have u78 := (R u14 Z671 14)
  have u13 := (R u46 (R u14 (R u6 Z680 6) 14) 46)
  have u16 := (R u46 (R u14 (R u6 Z686 6) 14) 46)
  have u10 := (R u46 (R u14 (R u6 Z689 6) 14) 46)
  have u30 := (R u46 (R u14 (R u6 Z691 6) 14) 46)
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s10076 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u46 (R u37 Z2278 37) 46),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z2795,(R (R (R (R Z7293 u13 13) u16 16) u18 18) u80 80),(R Z771 u80 80)⟩,⟨Z1496,Z3265,Z1496,Z1496⟩,⟨(R u101 Z1901 101),Z4612,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z184,Z2427,(R (R Z6762 u4 4) u10 10),Z184⟩,⟨(R u116 Z1025 116),Z2859,(R (R (R Z7448 u16 16) u34 34) u80 80),(R u116 Z1025 116)⟩,⟨(R u91 Z1598 91),Z3284,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z1987 101),(R (R Z4799 u8 8) u22 22),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R u116 Z2583 116),(R Z6853 u4 4),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R (R Z1198 u85 85) u88 88),(R u121 Z2940 121),(R Z7733 u34 34),(R (R Z1198 u85 85) u88 88)⟩,⟨Z1814,Z3756,Z1814,Z1814⟩,⟨Z2057,(R Z4898 u8 8),Z2057,Z2057⟩⟩,⟨⟨(R u91 Z558 91),(R u116 Z2691 116),(R (R (R (R Z7192 u10 10) u16 16) u34 34) u80 80),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z3155,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z1859 108),(R Z4328 u22 22),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u108 Z2205 108),(R Z6020 u4 4),(R u108 Z2205 108),(R u108 Z2205 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z2322 101),(R (R Z6398 u18 18) u128 128),(R u65 Z31 65)⟩,⟨(R u65 Z866 65),Z2811,(R (R (R Z7302 u13 13) u16 16) u80 80),(R u65 Z866 65)⟩,⟨Z1537,Z3270,Z1537,Z1537⟩,⟨(R u101 Z1937 101),Z4656,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R Z193 u66 66),(R u46 Z2438 46),(R (R (R (R Z6783 u4 4) u16 16) u34 34) u80 80),(R Z193 u66 66)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R u24 Z2869 24),(R (R Z7453 u16 16) u80 80),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z3517,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u101 Z1997 101),(R (R Z4810 u8 8) u22 22),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R u65 Z450 65),(R u116 Z2626 116),(R Z6881 u4 4),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z2978 121),(R (R Z7747 u34 34) u128 128),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z1846 108),Z3816,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2061,(R Z4902 u8 8),Z2061,Z2061⟩⟩,⟨⟨(R u108 Z606 108),(R u37 Z2703 37),(R (R (R Z7199 u10 10) u16 16) u80 80),(R u108 Z606 108)⟩,⟨(R u91 Z1388 91),(R (R Z3205 u110 110) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z4384,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u108 Z2255 108),(R Z6114 u18 18),(R u108 Z2255 108),(R u108 Z2255 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u46 (R Z2350 u38 38) 46),Z6622,(R u65 Z115 65)⟩,⟨(R Z933 u66 66),Z2840,(R (R (R Z7402 u16 16) u18 18) u80 80),(R Z933 u66 66)⟩,⟨(R Z1550 u78 78),Z3275,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u37 Z1961 37),Z4672,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R u121 Z2523 121),(R (R (R Z6790 u4 4) u16 16) u80 80),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R u116 Z2886 116),(R (R Z7466 u16 16) u80 80),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3550,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z4823 u8 8),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩⟩,⟨⟨(R Z509 u66 66),(R u116 Z2674 116),(R (R (R Z7072 u16 16) u34 34) u80 80),(R Z509 u66 66)⟩,⟨Z1345,(R u121 (R u91 Z3038 91) 121),Z7815,Z1345⟩,⟨Z1851,Z3866,Z1851,Z1851⟩,⟨(R u108 Z2145 108),(R Z5428 u22 22),(R u108 Z2145 108),(R u108 Z2145 108)⟩⟩,⟨⟨(R Z666 u78 78),(R u101 Z2738 101),(R (R Z7249 u10 10) u34 34),(R Z666 u78 78)⟩,⟨(R u91 Z1422 91),Z3211,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z1890 101),Z4408,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u108 Z2265 108),(R (R (R Z6174 u10 10) u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2411,(R Z6745 u4 4),(R u65 Z125 65)⟩,⟨Z985,Z2853,(R (R (R (R Z7410 u16 16) u18 18) u80 80) u128 128),Z985⟩,⟨(R u91 Z1591 91),Z3280,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z1973 37),Z4720,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨Z350,(R u116 Z2571 116),(R (R Z6797 u4 4) u18 18),Z350⟩,⟨Z1194,(R (R Z2909 u88 88) u128 128),(R (R (R Z7482 u16 16) u80 80) u128 128),Z1194⟩,⟨(R Z1763 u66 66),Z3690,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2051,(R Z4857 u8 8),Z2051,Z2051⟩⟩,⟨⟨(R u91 Z548 91),(R u116 Z2685 116),(R Z7135 u34 34),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R u121 Z3132 121),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z1855 108),(R Z4044 u8 8),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u108 Z2159 108),(R (R Z5974 u4 4) u18 18),(R u108 Z2159 108),(R u108 Z2159 108)⟩⟩,⟨⟨Z764,(R (R Z2777 u22 22) u38 38),(R Z7270 u10 10),Z764⟩,⟨(R u91 Z1427 91),(R Z3258 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z1894 101),Z4548,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u108 Z2272 108),(R (R (R Z6310 u16 16) u34 34) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z2316 101),(R (R Z6362 u18 18) u34 34),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),Z2800,(R (R (R (R Z7296 u13 13) u16 16) u30 30) u80 80),(R Z773 u80 80)⟩,⟨(R Z1499 u85 85),Z3267,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z1904 101),Z4616,(R u101 Z1904 101),(R u101 Z1904 101)⟩⟩,⟨⟨(R Z189 u66 66),Z2428,(R (R (R (R Z6764 u4 4) u13 13) u16 16) u80 80),(R Z189 u66 66)⟩,⟨Z1029,Z2861,(R (R (R Z7450 u16 16) u34 34) u80 80),Z1029⟩,⟨(R (R Z1654 u88 88) u128 128),Z3382,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u101 Z1988 101),(R (R Z4802 u8 8) u22 22),(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z2586,(R Z6854 u4 4),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1199 u88 88),(R u121 Z2941 121),(R Z7736 u34 34),(R Z1199 u88 88)⟩,⟨Z1815,Z3810,Z1815,Z1815⟩,⟨Z2058,(R Z4899 u8 8),Z2058,Z2058⟩⟩,⟨⟨(R u108 Z595 108),(R u116 Z2696 116),(R (R (R Z7193 u10 10) u16 16) u80 80),(R u108 Z595 108)⟩,⟨(R u91 Z1384 91),(R u46 Z3172 46),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u116 Z1860 116),(R Z4344 u22 22),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2222,(R Z6022 u4 4),Z2222,Z2222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u46 (R u14 Z2339 14) 46),(R Z6536 u34 34),(R u65 Z32 65)⟩,⟨(R Z878 u85 85),Z2829,(R (R (R Z7304 u13 13) u16 16) u80 80),(R Z878 u85 85)⟩,⟨Z1541,Z3271,Z1541,Z1541⟩,⟨Z1958,Z4660,Z1958,Z1958⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u46 Z2449 46),(R (R (R Z6784 u4 4) u16 16) u80 80),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1139,(R u24 Z2874 24),(R (R Z7458 u16 16) u80 80),Z1139⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3519,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z1999 101),(R (R Z4811 u8 8) u22 22),(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩,⟨⟨Z501,(R u116 Z2627 116),(R (R (R Z7038 u10 10) u16 16) u80 80),Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z2979 121),(R Z7761 u34 34),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u116 Z1847 116),Z3820,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2093 121),(R Z4903 u8 8),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u108 Z607 108),(R u37 (R u21 Z2710 21) 37),(R (R (R Z7200 u10 10) u16 16) u80 80),(R u108 Z607 108)⟩,⟨(R u91 Z1392 91),(R (R Z3207 u110 110) u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z1880 37),Z4392,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u108 Z2259 108),(R Z6130 u34 34),(R u108 Z2259 108),(R u108 Z2259 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2382,(R Z6706 u128 128),(R u65 Z116 65)⟩,⟨(R u91 Z967 91),Z2841,(R (R (R Z7403 u16 16) u18 18) u80 80),(R u91 Z967 91)⟩,⟨(R u91 Z1584 91),Z3276,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z1962 37),Z4704,(R u37 Z1962 37),(R u37 Z1962 37)⟩⟩,⟨⟨Z331,Z2537,(R (R (R Z6791 u4 4) u16 16) u80 80),Z331⟩,⟨(R u24 (R u21 Z1152 21) 24),Z2888,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z1760 u66 66),Z3613,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z4852 u8 8),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R u116 Z2677 116),(R (R Z7074 u16 16) u80 80),(R (R Z510 u66 66) u78 78)⟩,⟨Z1350,(R u121 (R u91 Z3040 91) 121),Z1350,Z1350⟩,⟨(R u116 (R u108 Z1852 108) 116),Z3868,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u108 Z2147 108),(R Z5430 u22 22),(R u108 Z2147 108),(R u108 Z2147 108)⟩⟩,⟨⟨(R Z669 u78 78),(R u101 Z2740 101),(R (R Z7255 u10 10) u34 34),(R Z669 u78 78)⟩,⟨(R u91 Z1423 91),Z3251,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z1891 101),Z4420,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u108 Z2266 108),(R Z6226 u10 10),(R u108 Z2266 108),(R u108 Z2266 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2418,(R (R (R (R Z6749 u4 4) u10 10) u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z989,Z2855,(R (R (R (R Z7434 u16 16) u30 30) u34 34) u80 80),Z989⟩,⟨(R u91 Z1592 91),Z3281,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z1974 37),Z4724,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨Z352,(R u116 Z2579 116),(R (R Z6839 u4 4) u34 34),Z352⟩,⟨(R (R Z1195 u85 85) u88 88),(R u121 Z2930 121),(R (R Z7486 u16 16) u80 80),(R (R Z1195 u85 85) u88 88)⟩,⟨Z1773,Z3694,Z1773,Z1773⟩,⟨Z2053,(R Z4858 u8 8),Z2053,Z2053⟩⟩,⟨⟨(R u91 Z550 91),(R u116 Z2686 116),(R (R (R (R Z7173 u10 10) u13 13) u16 16) u80 80),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R u121 Z3142 121),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u116 Z1856 116),(R Z4048 u8 8),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2168 u110 110),(R (R Z5990 u4 4) u34 34),(R Z2168 u110 110),(R Z2168 u110 110)⟩⟩,⟨⟨Z765,(R (R Z2779 u22 22) u38 38),(R Z7285 u10 10),Z765⟩,⟨(R u91 Z1428 91),(R Z3259 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z1895 101),Z4552,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u108 Z2273 108),(R (R (R Z6312 u16 16) u34 34) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u101 Z2317 101),(R Z6366 u18 18),(R u65 Z26 65)⟩,⟨(R Z775 u80 80),Z2802,(R (R (R (R Z7297 u13 13) u16 16) u34 34) u80 80),(R Z775 u80 80)⟩,⟨Z1528,Z3268,Z1528,Z1528⟩,⟨(R u101 Z1932 101),Z4624,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R Z190 u66 66),Z2432,(R (R (R (R Z6779 u4 4) u16 16) u18 18) u80 80),(R Z190 u66 66)⟩,⟨(R u116 Z1031 116),Z2867,(R (R (R Z7451 u16 16) u34 34) u80 80),(R u116 Z1031 116)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z3384,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u101 Z1995 101),(R (R Z4806 u8 8) u22 22),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u65 Z437 65),Z2594,(R (R Z6862 u4 4) u128 128),(R u65 Z437 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u121 Z2945 121),(R Z7738 u34 34),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨Z1817,Z3811,Z1817,Z1817⟩,⟨Z2059,(R Z4900 u8 8),Z2059,Z2059⟩⟩,⟨⟨(R u108 Z600 108),(R u116 Z2697 116),(R (R (R Z7194 u10 10) u16 16) u80 80),(R u108 Z600 108)⟩,⟨(R u91 Z1385 91),Z3193,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z4360 u22 22),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u108 Z2252 108),(R (R Z6026 u4 4) u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u46 (R u14 Z2342 14) 46),(R Z6538 u34 34),(R u65 Z33 65)⟩,⟨(R Z930 u66 66),Z2834,(R (R (R Z7305 u13 13) u16 16) u80 80),(R Z930 u66 66)⟩,⟨Z1544,Z3273,Z1544,Z1544⟩,⟨(R u37 Z1959 37),Z4664,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u108 Z2466 108),(R (R (R Z6785 u4 4) u16 16) u80 80),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R u24 Z2875 24),(R (R Z7459 u16 16) u80 80),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3525,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2000 101),(R (R Z4812 u8 8) u22 22),(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z2639,(R Z7051 u10 10),(R (R Z506 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z2982 121),(R Z7766 u34 34),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z1848,Z3823,Z1848,Z1848⟩,⟨Z2112,(R Z5420 u22 22),Z2112,Z2112⟩⟩,⟨⟨(R u108 Z611 108),(R u37 (R u21 Z2716 21) 37),(R (R (R (R Z7201 u10 10) u16 16) u80 80) u128 128),(R u108 Z611 108)⟩,⟨(R u91 Z1393 91),(R (R Z3208 u110 110) u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z4396,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u108 Z2261 108),Z6138,(R u108 Z2261 108),(R u108 Z2261 108)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2392,(R (R (R Z6733 u4 4) u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u91 Z971 91),Z2847,(R (R (R Z7408 u16 16) u18 18) u80 80),(R u91 Z971 91)⟩,⟨(R u91 Z1585 91),Z3277,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z1969 37),Z4712,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z348,Z2541,(R (R (R (R Z6792 u4 4) u16 16) u80 80) u128 128),Z348⟩,⟨(R u24 Z1158 24),(R u116 Z2891 116),(R (R Z7480 u16 16) u80 80),(R u24 Z1158 24)⟩,⟨(R Z1761 u66 66),Z3663,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2048,(R Z4855 u8 8),Z2048,Z2048⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R u116 Z2678 116),(R (R Z7079 u16 16) u80 80),(R (R Z511 u66 66) u78 78)⟩,⟨Z1352,(R u121 (R u91 Z3041 91) 121),Z1352,Z1352⟩,⟨(R u108 Z1853 108),(R (R Z3992 u8 8) u22 22),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u108 Z2157 108),(R Z5958 u4 4),(R u108 Z2157 108),(R u108 Z2157 108)⟩⟩,⟨⟨Z670,Z2753,(R Z7263 u10 10),Z670⟩,⟨(R u91 Z1425 91),Z3252,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z1892 101),Z4528,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u108 Z2268 108),(R (R (R Z6234 u13 13) u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2420,(R (R (R Z6750 u4 4) u10 10) u18 18),(R u65 Z127 65)⟩,⟨Z1018,Z2856,(R (R (R Z7444 u16 16) u34 34) u80 80),Z1018⟩,⟨(R u91 Z1596 91),Z3282,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z1985 101),Z4728,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z386,(R u116 Z2580 116),(R (R Z6845 u4 4) u34 34),Z386⟩,⟨(R (R Z1196 u85 85) u88 88),(R u121 Z2931 121),(R Z7531 u18 18),(R (R Z1196 u85 85) u88 88)⟩,⟨Z1812,Z3746,Z1812,Z1812⟩,⟨Z2054,(R Z4887 u8 8),Z2054,Z2054⟩⟩,⟨⟨(R u91 Z554 91),(R u116 Z2688 116),(R (R (R (R Z7188 u10 10) u16 16) u18 18) u80 80),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R u121 Z3143 121),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z1857,Z4200,Z1857,Z1857⟩,⟨Z2170,(R Z5994 u4 4),Z2170,Z2170⟩⟩,⟨⟨Z768,Z2792,(R Z7290 u10 10),Z768⟩,⟨Z1476,(R Z3260 u128 128),Z1476,Z1476⟩,⟨(R u101 Z1898 101),Z4564,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u108 Z2274 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u101 Z2320 101),(R Z6370 u18 18),(R u65 Z27 65)⟩,⟨(R u65 Z859 65),Z2804,(R (R (R Z7299 u13 13) u16 16) u80 80),(R u65 Z859 65)⟩,⟨Z1531,Z3269,Z1531,Z1531⟩,⟨(R u101 Z1934 101),Z4644,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R Z191 u66 66),(R u46 Z2437 46),(R (R (R (R Z6782 u4 4) u16 16) u30 30) u80 80),(R Z191 u66 66)⟩,⟨(R u116 Z1035 116),(R u24 Z2868 24),(R (R (R (R Z7452 u16 16) u34 34) u80 80) u128 128),(R u116 Z1035 116)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z3388,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u101 Z1996 101),(R (R Z4809 u8 8) u22 22),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u65 Z441 65),(R u116 Z2621 116),(R Z6875 u4 4),(R u65 Z441 65)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u121 Z2973 121),(R Z7739 u34 34),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨Z1818,Z3814,Z1818,Z1818⟩,⟨Z2060,(R Z4901 u8 8),Z2060,Z2060⟩⟩,⟨⟨Z605,(R u116 Z2699 116),(R (R (R Z7197 u10 10) u16 16) u80 80),Z605⟩,⟨(R u91 Z1387 91),Z3202,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u116 Z1863 116),(R Z4368 u22 22),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u108 Z2253 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u46 (R u14 Z2345 14) 46),Z6618,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z932 u66 66),Z2839,(R (R (R (R Z7401 u16 16) u18 18) u34 34) u80 80),(R Z932 u66 66)⟩,⟨(R Z1549 u78 78),Z3274,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u37 Z1960 37),Z4668,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z300,(R u121 Z2516 121),(R (R (R Z6788 u4 4) u16 16) u80 80),Z300⟩,⟨Z1148,(R u24 Z2879 24),(R (R (R Z7460 u16 16) u80 80) u128 128),Z1148⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3545,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2011,(R Z4822 u8 8),Z2011,Z2011⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z2646,(R (R (R Z7053 u13 13) u16 16) u80 80),(R (R Z507 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z3029 91) 121),(R (R Z7767 u34 34) u128 128),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z1849 108),Z3825,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2117,(R Z5424 u22 22),Z2117,Z2117⟩⟩,⟨⟨(R Z665 u78 78),(R u101 Z2729 101),(R (R Z7212 u10 10) u18 18),(R Z665 u78 78)⟩,⟨(R u91 Z1421 91),(R (R Z3210 u110 110) u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z1889 101),Z4404,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u108 Z2262 108),Z6162,(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2403,(R (R Z6738 u4 4) u34 34),(R u65 Z118 65)⟩,⟨(R u91 Z980 91),Z2852,(R (R (R Z7409 u16 16) u18 18) u80 80),(R u91 Z980 91)⟩,⟨(R u91 Z1586 91),Z3279,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z1971 37),Z4716,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨Z349,(R u116 Z2570 116),(R (R (R Z6796 u4 4) u18 18) u34 34),Z349⟩,⟨Z1193,(R u116 Z2897 116),(R (R Z7481 u16 16) u80 80),Z1193⟩,⟨(R Z1762 u66 66),Z3689,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2049,(R Z4856 u8 8),Z2049,Z2049⟩⟩,⟨⟨(R u91 Z544 91),(R u116 Z2684 116),(R (R Z7080 u16 16) u80 80),(R u91 Z544 91)⟩,⟨Z1356,(R u116 (R u108 Z3098 108) 116),Z1356,Z1356⟩,⟨(R u116 Z1854 116),(R Z4040 u8 8),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u108 Z2158 108),(R (R (R Z5970 u4 4) u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩,⟨⟨Z761,(R (R Z2776 u22 22) u38 38),(R Z7267 u10 10),Z761⟩,⟨(R u91 Z1426 91),Z3257,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z1893 101),Z4544,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u108 Z2270 108),(R (R (R Z6236 u13 13) u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2424,(R (R Z6756 u4 4) u10 10),(R u65 Z130 65)⟩,⟨(R u116 Z1019 116),Z2858,(R (R (R Z7445 u16 16) u34 34) u80 80),(R u116 Z1019 116)⟩,⟨(R u91 Z1597 91),Z3283,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z1986 101),Z4732,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R u116 Z2581 116),(R (R Z6846 u4 4) u34 34),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R (R Z1197 u85 85) u88 88),(R u121 Z2935 121),(R (R Z7565 u18 18) u128 128),(R (R Z1197 u85 85) u88 88)⟩,⟨Z1813,Z3750,Z1813,Z1813⟩,⟨Z2056,(R Z4888 u8 8),Z2056,Z2056⟩⟩,⟨⟨(R u91 Z557 91),(R u116 Z2690 116),(R (R (R (R Z7191 u10 10) u16 16) u30 30) u80 80),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R u121 Z3144 121),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z4316 u22 22),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u108 Z2201 108),(R Z5998 u4 4),(R u108 Z2201 108),(R u108 Z2201 108)⟩⟩,⟨⟨Z770,Z2794,(R (R Z7291 u10 10) u128 128),Z770⟩,⟨Z1483,(R Z3262 u128 128),Z1483,Z1483⟩,⟨(R u101 Z1899 101),Z4584,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u108 Z2275 108),(R (R Z6340 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10076 ok10076)
