import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s32523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 3288703013) (lf 8486258964412544385052) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 9445372551661757775880) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 8781650068370359042084) (lf 2023669) (lf 2023669))) (node (node (lf 900812293645844612) (lf 878300894926897196) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466531) (lf 8486529186987256873000) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227672) (lf 8781713103371979554824) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889492573) (lf 8781650085962545086532) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12416393353) (lf 125354526933016) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860077) (lf 9150621013826612281444) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 9445732842930482954254) (lf 8657838173) (lf 8657838173)) (lf 141304358772929)) (node (node (lf 1297089471254331416) (lf 126457259802696) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1613893) (lf 1112496871911751728) (lf 1613893) (lf 1613893)) (node (lf 8121098281) (lf 7231916395095520575514) (lf 8121098281) (lf 8121098281)) (lf 3326257))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 12684992677) (lf 9150620974244193681436) (lf 12684992677) (lf 12684992677)) (node (lf 51132995510293) (lf 7305604282303086018568) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 8781532981377116962864) (lf 8121131061) (lf 8121131061))) (node (node (lf 113261375774854) (lf 954870336271843392) (lf 113261375774854) (lf 113261375774854)) (node (lf 93696104730989123072213014) (lf 9297996777246626889772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 6936669404126758780942) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 8781650099156684619868) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1946378261) (lf 95668786282536) (lf 1946378261) (lf 1946378261)) (node (lf 106115557138589) (lf 846775145363636232) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772442787) (lf 8117306064141126238228) (lf 15772442787) (lf 15772442787)) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 138553766936676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 1062952878165819452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846282987) (lf 8707745992987516633114) (lf 16846282987) (lf 16846282987)) (lf 3178821))) (node (node (node (lf 1220741) (lf 15436636262) (lf 1220741) (lf 1220741)) (node (lf 855780697969049742) (lf 8265042151815214858270) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330671253) (lf 7231916385199915925512) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040562678857908) (lf 9445804919216218685488) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 83418980732527781374738436) (lf 1144030866671910996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 9298167918430513791028) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 9445471634152094990350) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099734106334)) (node (node (lf 14832345237) (lf 98967723868206) (lf 14832345237) (lf 14832345237)) (node (lf 12953575599) (lf 1112496869630050318) (lf 12953575599) (lf 12953575599)) (node (lf 1099004218327990436) (lf 8707709960891962720276) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293461)) (node (node (lf 8412526040113757855876) (lf 6346436649659320827928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646789) (lf 1112519962998456388) (lf 1646789) (lf 1646789)) (node (lf 138554371817700) (lf 9445804907121590779930) (lf 138554371817700) (lf 138554371817700)) (lf 3293515))) (node (node (node (lf 10134610055) (lf 1008913529384468508) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161333678120) (lf 8412526037910170271784) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16711950551) (lf 8191237149027105013768) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 8707863105269526151228) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671562903) (lf 1117019164512288870) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 1144019866925006912) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195679) (lf 7305793436785970806798) (lf 123710025195679) (lf 123710025195679)) (lf 70926889590897)) (node (node (lf 122608365592719) (lf 105565599039546) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788228421268288241712) (lf 1071955127537877012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121016421) (lf 8781641052375011262484) (lf 8121016421) (lf 8121016421)) (lf 3178789)) (node (node (lf 97318121824421) (lf 8265006119719660945432) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925339) (lf 1153051258992459884) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 7305793448880598712356) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 7315234853) (lf 8264925057125391384604) (lf 7315234853) (lf 7315234853)) (node (lf 15034073288) (lf 6936642379230459625480) (lf 15034073288) (lf 15034073288)) (node (lf 2007219) (lf 9445804912619148918820) (lf 2007219) (lf 2007219))) (node (node (lf 11544002692) (lf 1008901980485607470) (lf 11544002692) (lf 11544002692)) (node (lf 93089501971846011145191444) (lf 9150620980841263448104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6376104027) (lf 6051198666989325418510) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 9445804930211334963268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10404368998033204142098) (lf 139648178307096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570810925) (lf 9298276031209849946212) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821471) (lf 6051225691885624573972) (lf 17248821471) (lf 17248821471)) (lf 1157564759124410592)) (node (node (lf 1297089473536032792) (lf 139651399532616) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 11953940559313576148996) (lf 999897535378866224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605524254760) (lf 8707655920994969059354) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3506485))) (node (node (node (lf 873787397950718084) (lf 3178881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1062952877965025444) (lf 8412471989217083588638) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832804051) (lf 8781343808202534502408) (lf 14832804051) (lf 14832804051)) (node (lf 7852564533) (lf 8707755012281399296048) (lf 7852564533) (lf 7852564533))) (node (node (lf 5570256915) (lf 1035935129564659776) (lf 5570256915) (lf 5570256915)) (node (lf 1515671) (lf 864786793483468846) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 8191048001141289992206) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345000124) (lf 9445804943405474496604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237069845) (lf 109962437656616) (lf 51129237069845) (lf 51129237069845)) (node (lf 103915996946589) (lf 1112497968739041288) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315693637) (lf 9445471637450629873684) (lf 7315693637) (lf 7315693637)) (lf 3293449)) (node (node (lf 95119098552483) (lf 138553901154406) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489704943750) (lf 1112519962461585468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930565189677) (lf 8191246166121964421146) (lf 59930565189677) (lf 59930565189677)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 1008893185466564638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856248672278) (lf 8707655911099364409352) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 8707746011679214305340) (lf 974935) (lf 974935))) (node (node (lf 86321931657363) (lf 1026943873429831776) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543145) (lf 8412580091001303466042) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520860) (lf 8117360104038119899150) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 125356003328046) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1112518859862933518) (lf 12819325087) (lf 12819325087)) (node (lf 6913024071) (lf 8117450179329202356244) (lf 6913024071) (lf 6913024071)) (lf 3162395)) (node (node (lf 11745435815) (lf 8264898033328603856920) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 1153030368271532102) (lf 647235) (lf 647235)) (node (lf 138554371768492) (lf 8117360116132747804708) (lf 138554371768492) (lf 138554371768492)) (lf 3359063))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783081) (lf 8486340035802906968104) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868569) (lf 8117459179931387346952) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 9445795918614033694780) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546503) (lf 138551552344176) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 9150611991234194735176) (lf 4094124059) (lf 4094124059)) (node (lf 140202699612375) (lf 8781532962685419290638) (lf 140202699612375) (lf 140202699612375)) (lf 70926889525313)) (node (node (lf 999903581552459918) (lf 12483166266) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 869299194305118384) (lf 1071941381091909658) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7584145481) (lf 9445732846229017837588) (lf 7584145481) (lf 7584145481)) (lf 3309861)) (node (node (lf 792726454291169416) (lf 9371954879332323426328) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 1153057310265835630) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712428351662) (lf 8781532974780047196196) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3211625)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 59927477755949) (lf 8265006121918684200988) (lf 59927477755949) (lf 59927477755949)) (node (lf 5839167571) (lf 8191020976244990836744) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 8191201142220318539824) (lf 2056419) (lf 2056419))) (node (node (lf 11544002692) (lf 1026927929504596020) (lf 11544002692) (lf 11544002692)) (node (lf 101716973625493) (lf 1144006672785473576) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853203) (lf 7305577264003856629774) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180221) (lf 9445723866517553774662) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87421711769747) (lf 105563719991326) (lf 87421711769747) (lf 87421711769747)) (node (lf 95509714830349899516968988) (lf 1144050653250650224) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248821469) (lf 7305604288900155785236) (lf 17248821469) (lf 17248821469)) (lf 3162371)) (node (node (lf 15235063971) (lf 125359358771296) (lf 15235063971) (lf 15235063971)) (node (lf 954873085387358340) (lf 1071955129416925232) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893035) (lf 7305757414586021543962) (lf 893035) (lf 893035)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 9371720695450234617886) (lf 61026184060943) (lf 61026184060943)) (node (lf 117112149942421) (lf 7231862342004387381256) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 8707854091473201627184) (lf 16712114389) (lf 16712114389))) (node (node (lf 7748434236364146507923) (lf 1144021520621748288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466519) (lf 9150593962542034059310) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 6493992582353198022670) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 9445804952201567518828) (lf 2089087) (lf 2089087))) (node (node (lf 6241624093) (lf 11275206696) (lf 6241624093) (lf 6241624093)) (node (lf 7084401006900703232156) (lf 1071931485487259656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681093) (lf 8117360107336654782484) (lf 130307497681093) (lf 130307497681093)) (lf 3244303)) (node (node (lf 125905692598437) (lf 17046683760) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528713) (lf 1153057306910392380) (lf 4899528713) (lf 4899528713)) (node (lf 13429734148749317144620) (lf 8707854079378573721626) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688745) (lf 6420241649148895789096) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967038151) (lf 7305757404690416893960) (lf 14967038151) (lf 14967038151)) (node (lf 2023639) (lf 8191246184813662093372) (lf 2023639) (lf 2023639))) (node (node (lf 6641530511650192507012) (lf 1135030264486920288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 8412724209487914467392) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701915) (lf 9445525677347623534606) (lf 69825498701915) (lf 69825498701915)) (lf 70927023841377)) (node (node (lf 6375596059) (lf 102266661453876) (lf 6375596059) (lf 6375596059)) (node (lf 17114325151) (lf 806234503185203220) (lf 17114325151) (lf 17114325151)) (node (lf 61029808136231) (lf 9445615752638705991700) (lf 61029808136231) (lf 61029808136231)) (lf 3293467)) (node (node (lf 15503515811) (lf 9150341748868272947224) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 1153057309057876060) (lf 876611) (lf 876611)) (node (lf 62129856929839) (lf 9445525689442251440164) (lf 62129856929839) (lf 62129856929839)) (lf 3244381))) (node (node (node (lf 9740061028098481635332) (lf 878307491728326696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105564995961000) (lf 8412616109902717845544) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711852233) (lf 9445624753240890982408) (lf 16711852233) (lf 16711852233)) (node (lf 17114816731) (lf 8707755023276515573828) (lf 17114816731) (lf 17114816731))) (node (node (lf 1677910025) (lf 1144052856904466556) (lf 1677910025) (lf 1677910025)) (node (lf 1126003273486450842) (lf 1144024264971518024) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 8707754993589701623822) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926620958785)) (node (node (lf 6509813789) (lf 123158187999296) (lf 6509813789) (lf 6509813789)) (node (lf 1153027620231119024) (lf 1062947929356861476) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6912811049) (lf 6493992588950267789338) (lf 6912811049) (lf 6912811049)) (lf 3244331)) (node (node (lf 3959808045) (lf 6862900449926877265948) (lf 3959808045) (lf 3959808045)) (node (lf 7449731087) (lf 6493893499862860808200) (lf 7449731087) (lf 7449731087)) (node (lf 8657969263) (lf 8707755005684329529380) (lf 8657969263) (lf 8657969263)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 9371954881531346681884) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 6051225685288554807304) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 7305793455477668479024) (lf 1859763) (lf 1859763))) (node (node (lf 1216014783430647814) (lf 1008913531397734458) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424759972) (lf 6862999537914772619308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846151899) (lf 8781316789903305113614) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653501) (lf 8781713137456840015942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 981886983952629915) (lf 10604118046) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399665325) (lf 806225706286743560) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772459235) (lf 6493992585651732906004) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 55528357437477) (lf 139653010145376) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 1153018270221000752) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8781496940485470027802) (lf 16040960235) (lf 16040960235)) (lf 3350935))) (node (node (node (lf 1122437) (lf 13087752250) (lf 1122437) (lf 1122437)) (node (lf 105015240155279) (lf 9371729702649489375262) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416773) (lf 8707601867903835865096) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 8781650074967428808752) (lf 16980549813) (lf 16980549813))) (node (node (lf 46731190509587) (lf 1144024269602144328) (lf 46731190509587) (lf 46731190509587)) (node (lf 1368215) (lf 7084387492795500675124) (lf 1368215) (lf 1368215)) (node (lf 123709890978005) (lf 8117306060842591354894) (lf 123709890978005) (lf 123709890978005)) (lf 115457138711704186634747966)) (node (node (lf 12684861595) (lf 98967589650476) (lf 12684861595) (lf 12684861595)) (node (lf 4228341807) (lf 806229005224329230) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 9445525680646158417940) (lf 130307497435301) (lf 130307497435301)) (lf 3178773)) (node (node (lf 8412526040113757855906) (lf 6641530511643681980440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 1112511166905303108) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639781) (lf 8781650062872800903194) (lf 139104127639781) (lf 139104127639781)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 878300893853155356) (lf 9597689991) (lf 9597689991)) (node (lf 11215908654132681343016) (lf 8412490009113151242280) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150857) (lf 8781496930589865377800) (lf 14430150857) (lf 14430150857)) (node (lf 16712114361) (lf 8191345264005464424508) (lf 16712114361) (lf 16712114361))) (node (node (lf 7822230220957683957892) (lf 1117018065000661092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 9298167925027583557696) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 8191201123528620867598) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808577)) (node (node (lf 87421577519247) (lf 126455917625396) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567473) (lf 891811142442729492) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108012517094375590) (lf 8781541973183208931348) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244321)) (node (node (lf 26940786647049) (lf 7084324427007554584600) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 1153043562411065438) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 8191201135623248773156) (lf 69826438291503) (lf 69826438291503)) (lf 3162463))) (node (node (node (lf 9740205152083657170950) (lf 107213658914856) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 417827) (lf 9298059825442386935848) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 9445723832432693313544) (lf 16711950489) (lf 16711950489)) (node (lf 9372081034554964132026) (lf 8707854102468317904964) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10268893333) (lf 95667712540696) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311931) (lf 9298276029010826690656) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 8781641049076476379150) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 4362313753) (lf 136352327729216) (lf 4362313753) (lf 4362313753)) (node (lf 1614019) (lf 846775148047990832) (lf 1614019) (lf 1614019)) (node (lf 8121000009) (lf 8191093043734633545754) (lf 8121000009) (lf 8121000009)) (lf 3178801)) (node (node (lf 1342130966965370924) (lf 711654510547943452) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695887) (lf 8117206978352254140424) (lf 1695887) (lf 1695887)) (node (lf 7584194609) (lf 8707854084876131860516) (lf 7584194609) (lf 7584194609)) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 4094042157) (lf 756690506821730332) (lf 4094042157) (lf 4094042157)) (node (lf 14966972559) (lf 5682263782215928414216) (lf 14966972559) (lf 14966972559)) (node (lf 2056437) (lf 9445732855025110859812) (lf 2056437) (lf 2056437))) (node (node (lf 7379454317793297612932) (lf 1008913530458210348) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466515) (lf 1026913081534218280) (lf 1466515) (lf 1466515)) (node (lf 1117010369560772760) (lf 9445795890026731372552) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889492541) (lf 9445732872617296904260) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 828746454143238280) (lf 10201464856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738221977645) (lf 9298194966416557129828) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 8781713106670514438158) (lf 15101321437) (lf 15101321437)) (lf 141304224751841)) (node (node (lf 10625756967207314882584) (lf 13422690376) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 55531042054213) (lf 891811144321777712) (lf 55531042054213) (lf 55531042054213)) (node (lf 7583899689) (lf 7305703371390492999706) (lf 7583899689) (lf 7583899689)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 1116978477548830748) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262509879364) (lf 8117261021547782684680) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566565) (lf 9445615768031868780592) (lf 8389566565) (lf 8389566565))) (node (node (lf 113261375897743) (lf 963877535526600768) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515699) (lf 9298023798844391161900) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 7231817309306648477710) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 9445732885811436437596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4093878299) (lf 98967321215016) (lf 4093878299) (lf 4093878299)) (node (lf 106115557073053) (lf 882803942382665736) (lf 106115557073053) (lf 106115557073053)) (node (lf 8634112179769926238370) (lf 8191093040436098662420) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211529)) (node (node (lf 88255274414891845003001860) (lf 139653278580836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093634) (lf 1112518862949941308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1126030764565946594) (lf 8781532969282489057306) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3195205))) (node (node (node (lf 1351813) (lf 1597552) (lf 1351813) (lf 1351813)) (node (lf 1071961176731410598) (lf 900806794409476126) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 9003002017000365523092) (lf 7305703361494888349704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991351) (lf 7305793462074738245692) (lf 991351) (lf 991351))) (node (node (lf 83418980840616371656237074) (lf 117660831318102) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543157) (lf 1026919678603984948) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 6936768483318561112078) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106302)) (node (node (lf 121508719730837) (lf 102266258800686) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575583) (lf 990890333842407438) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 8781496937186935144468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326229)) (node (node (lf 3154452519) (lf 6420223625954293252120) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 1153029268759904324) (lf 13490495625) (lf 13490495625)) (node (lf 130307833233580) (lf 6936768495413189017636) (lf 130307833233580) (lf 130307833233580)) (lf 3342667))) (node (node (node (lf 11208351879) (lf 85769423708188) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661736) (lf 810740299420041256) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101255833) (lf 8707745983091911983112) (lf 15101255833) (lf 15101255833)) (node (lf 8523833451) (lf 8781650081564498575420) (lf 8523833451) (lf 8523833451))) (node (node (lf 10268893319) (lf 1135033563021803622) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 9298276011418640646208) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 8117450176030667472910) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590881)) (node (node (lf 855771350710796430) (lf 116560715481146) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744817) (lf 1071938083161489428) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040457) (lf 9445723839029763080212) (lf 6913040457) (lf 6913040457)) (lf 3195173)) (node (node (lf 101716705222821) (lf 8486457120597125791768) (lf 101716705222821) (lf 101716705222821)) (node (lf 128657491869890) (lf 1153051255569834092) (lf 128657491869890) (lf 128657491869890)) (node (lf 1144045712696983726) (lf 8117450188125295378468) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342687)))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 7315365933) (lf 7084360458003596869660) (lf 7315365933) (lf 7315365933)) (node (lf 1687752) (lf 7231790284410349322248) (lf 1687752) (lf 1687752)) (node (lf 2056439) (lf 7231970450385677025328) (lf 2056439) (lf 2056439))) (node (node (lf 1278084) (lf 107214061568046) (lf 1278084) (lf 1278084)) (node (lf 93091568025198314593337380) (lf 9298194933431208296488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 6493920524759159963662) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658419772) (lf 8191345269503022563398) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10404369013426501156891) (lf 92369446043676) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 95507501207548606221221916) (lf 1117019159479058534) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17248821471) (lf 6493947549655459119124) (lf 17248821471) (lf 17248821471)) (lf 1157564759124213952)) (node (node (lf 1335331) (lf 14227996756) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 1112511165563125808) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 8781442897289941483546) (lf 1925227) (lf 1925227)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3277185) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 756691606333358110) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 9445426594857286320136) (lf 14295916741) (lf 14295916741)) (node (lf 7852433461) (lf 8781541988576371720240) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403094675) (lf 107215269527616) (lf 10403094675) (lf 10403094675)) (node (lf 2023609) (lf 8265042160611307880494) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 8707556835206096961550) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 8781713150650979549278) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569883) (lf 116559507521576) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 990890333439754248) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315693605) (lf 6936768486617095995412) (lf 7315693605) (lf 7315693605)) (lf 3326217)) (node (node (lf 99517413499043) (lf 139653412798566) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 1153024867290284083) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 8707755000186771390490) (lf 68726792478765) (lf 68726792478765)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 878287699444989976) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 9371954882630858309662) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104419007622332438) (lf 8781442887394336833544) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 8781532987974186729532) (lf 2040055) (lf 2040055))) (node (node (lf 86321931657349) (lf 1035951072684589152) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 9298023806540972556346) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703452) (lf 8191147080333092323342) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105473)) (node (node (lf 2080595991) (lf 126455514972206) (lf 2080595991) (lf 2080595991)) (node (lf 17114325179) (lf 1071955127135223822) (lf 17114325179) (lf 17114325179)) (node (lf 7449927751) (lf 8191237155624174780436) (lf 7449927751) (lf 7449927751)) (lf 3195163)) (node (node (lf 11342766215) (lf 8412471985918548705304) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 1153057307581481030) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 8191147092427720228900) (lf 1957999) (lf 1957999)) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 1144021518205829148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751766697) (lf 8412580081105698816040) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101239497) (lf 8191246156226359771144) (lf 15101239497) (lf 15101239497)) (node (lf 16980599003) (lf 9445804925813288452156) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429708439) (lf 139651063988336) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 1035937872975020104) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 9445615749340171108366) (lf 140202699579551) (lf 140202699579551)) (lf 70926889394241)) (node (node (lf 999903581552427150) (lf 136351925076026) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9445602264933595545776) (lf 806241101328810020) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584145449) (lf 8781713109969049321492) (lf 7584145449) (lf 7584145449)) (lf 3326245)) (node (node (lf 828755251310133384) (lf 6198817663272125448220) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 5460875831733246869512) (lf 5302181903) (lf 5302181903)) (node (lf 7584211053) (lf 9445615761434799013924) (lf 7584211053) (lf 7584211053)) (lf 3309929)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59927477723173) (lf 9298023790048298139676) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 8707529810309797806088) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 8707709976285125509168) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 107214464221236) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 6862972516317008347180) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846135515) (lf 8117234003248553295886) (lf 16846135515) (lf 16846135515)) (node (lf 139105067049149) (lf 8707863110767084290118) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 120407194837147) (lf 109961766567966) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557187765) (lf 1144052852273938544) (lf 106115557187765) (lf 106115557187765)) (node (lf 2105569) (lf 8117261028144852451348) (lf 2105569) (lf 2105569)) (lf 3195139)) (node (node (lf 1017911383462019235) (lf 126458870415456) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1026930679425286276) (lf 1112519961656279088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909419) (lf 8117414153830718210074) (lf 909419) (lf 909419)) (lf 3178813))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (node (lf 7449468943) (lf 8264925058224903012382) (lf 7449468943) (lf 7449468943)) (node (lf 14832804037) (lf 7305649318299359805448) (lf 14832804037) (lf 14832804037)) (node (lf 16712114357) (lf 8781641067768174051376) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220629) (lf 1008916280780783688) (lf 1220629) (lf 1220629)) (node (lf 1564839) (lf 9298167915131978907694) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 6936714440123032567822) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023824991)) (node (node (lf 51131384569877) (lf 136350717116456) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697948) (lf 1071955126732570632) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681061) (lf 8191147083631627206676) (lf 130307497681061) (lf 130307497681061)) (lf 3260687)) (node (node (lf 125906229469349) (lf 138555109113976) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899512329) (lf 891820490371940420) (lf 4899512329) (lf 4899512329)) (node (lf 13429788193594314407980) (lf 8781641055673546145818) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260743))) (node (node (node (lf 1543626759) (lf 107212585173016) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446959) (lf 6641602578033813061672) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430036119) (lf 8117414143935113560072) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 8707755018878469062716) (lf 2039929) (lf 2039929))) (node (node (lf 7822122132367603810436) (lf 1144037463741677664) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 8486511185782886891584) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 7231970431693979353102) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 2080563215) (lf 105565196386356) (lf 2080563215) (lf 2080563215)) (node (lf 1581121) (lf 1112479277846396948) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 8117459186528457113620) (lf 127008828350631) (lf 127008828350631)) (lf 3326235)) (node (node (lf 15503581351) (lf 9371702677753190219800) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1062971569863491678) (lf 876635) (lf 876635)) (node (lf 69826572574823) (lf 7231970443788607258660) (lf 69826572574823) (lf 69826572574823)) (lf 3277149))) (node (node (node (lf 9740205143286557491204) (lf 1008913530189774888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105564995944616) (lf 8486403086197690269736) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711852185) (lf 8191345235418162102280) (lf 16711852185) (lf 16711852185)) (node (lf 17114816699) (lf 8781541999571487998020) (lf 17114816699) (lf 17114816699))) (node (node (lf 1677893641) (lf 85772107743256) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 1026943867859796064) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161129118) (lf 8781541969884674048014) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926084087873)) (node (node (lf 4362330137) (lf 125357211287616) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620096901296) (lf 1071946878650048548) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8121098341) (lf 6936714446720102334490) (lf 8121098341) (lf 8121098341)) (lf 3260715)) (node (node (lf 7181131823) (lf 7084261378811794538524) (lf 7181131823) (lf 7181131823)) (node (lf 1695943) (lf 6936615357632695353352) (lf 1695943) (lf 1695943)) (node (lf 7584210993) (lf 8781541981979301953572) (lf 7584210993) (lf 7584210993)) (lf 3260781)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 12685025453) (lf 1026906484464451612) (lf 12685025453) (lf 12685025453)) (node (lf 1744981) (lf 6493947543058389352456) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 8117450194722365145136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1216014783430770703) (lf 107214866874426) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424759956) (lf 7084360466799689891884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070875) (lf 9445399576558056931342) (lf 14967070875) (lf 14967070875)) (node (lf 141304224522429) (lf 9445795924111591833670) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 981886983818403986) (lf 136350046027806) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399599773) (lf 806234502379896840) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 6936714443421567451156) (lf 15369789603) (lf 15369789603)) (lf 3326211)) (node (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 1153057306105086000) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726115) (lf 9445579727140221845530) (lf 15906726115) (lf 15906726115)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 7084387480700872769566) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295802005) (lf 8781388844198808289288) (lf 14295802005) (lf 14295802005)) (node (lf 16443547861) (lf 9445732861622180626480) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801122323) (lf 1008922877850550356) (lf 46732801122323) (lf 46732801122323)) (node (lf 2023591) (lf 9297996781644673400884) (lf 2023591) (lf 2023591)) (node (lf 139103322218715) (lf 8191093037137563779086) (lf 139103322218715) (lf 139103322218715)) (lf 115457138711704186634616894)) (node (node (lf 14832345243) (lf 102266124582956) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 806241099852414990) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260036) (lf 7231970434992514236436) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195157)) (node (node (lf 8412490009117514285188) (lf 6862891440528599253016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646791) (lf 1062957276212330564) (lf 1646791) (lf 1646791)) (node (lf 130307900350637) (lf 9445732849527552720922) (lf 130307900350637) (lf 130307900350637)) (lf 3195211))) (node (node (node (lf 10134560903) (lf 878307490923020316) (lf 10134560903) (lf 10134560903)) (node (lf 91882494649641645491191848) (lf 8412499016312405999656) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16711868629) (lf 9445579717244617195528) (lf 16711868629) (lf 16711868629)) (node (lf 17249018041) (lf 8707854098070271393852) (lf 17249018041) (lf 17249018041))) (node (node (lf 7822230220957885309060) (lf 1135032463510175844) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526441) (lf 9371954901322555981888) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 8707709957593427836942) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023743073)) (node (node (lf 105014032031887) (lf 12080513076) (lf 105014032031887) (lf 105014032031887)) (node (lf 8657575997) (lf 990890334245060628) (lf 8657575997) (lf 8657575997)) (node (lf 1108016365720617126) (lf 9445624759837960749076) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277089)) (node (node (lf 3288670245) (lf 9297933715856727310360) (lf 3288670245) (lf 3288670245)) (node (lf 1925327) (lf 1153057309192093790) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567834702) (lf 8707709969688055742500) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3211615))) (node (node (node (lf 9740205152083657170948) (lf 1116999921246863400) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 417811) (lf 8412670153098246389800) (lf 417811) (lf 417811)) (node (lf 16711753881) (lf 8707863076682223829000) (lf 16711753881) (lf 16711753881)) (node (lf 2072701) (lf 8781641078763290329156) (lf 2072701) (lf 2072701))) (node (node (lf 10268893321) (lf 105563317338136) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504365) (lf 9372063005305799114848) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 9445723835731228196878) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002337)) (node (node (lf 6509797401) (lf 138551351017536) (lf 6509797401) (lf 6509797401)) (node (lf 1630403) (lf 846773494955343920) (lf 1630403) (lf 1630403)) (node (lf 8120999977) (lf 8707601877799440515098) (lf 8120999977) (lf 8120999977)) (lf 3211569)) (node (node (lf 1342130966965354530) (lf 6862945485923151052828) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972615) (lf 8190993954647226564616) (lf 14966972615) (lf 14966972615)) (node (lf 70926084186161) (lf 8781641061171104284708) (lf 70926084186161) (lf 70926084186161)) (lf 3211631))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 7315267629) (lf 9150341751067296202780) (lf 7315267629) (lf 7315267629)) (node (lf 16040714383) (lf 6051198663690790535176) (lf 16040714383) (lf 16040714383)) (node (lf 2007267) (lf 8781713118765142343716) (lf 2007267) (lf 2007267))) (node (node (lf 900812294652502150) (lf 1026927928967725100) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1482805) (lf 9150611973642008690728) (lf 1482805) (lf 1482805)) (node (lf 1117015867253129368) (lf 9445804897225986129928) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889361469) (lf 8781713136357328388164) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 1117018059967430756) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321437) (lf 9445795893325266255886) (lf 15101321437) (lf 15101321437)) (lf 141304224751809)) (node (node (lf 1297089473536049180) (lf 136352864600136) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 11953940565910847266882) (lf 1112497971423395888) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8120770601) (lf 8117360110635189665818) (lf 8120770601) (lf 8120770601)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 15906218149) (lf 1134992876326748188) (lf 15906218149) (lf 15906218149)) (node (lf 12544308438262509879316) (lf 8191047997842755108872) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 8117459201921619902512) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 1008913531800387648) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 1135001672419770412) (lf 1564857) (lf 1564857)) (node (lf 68725987057755) (lf 7305604285601620901902) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 8781713149551467921500) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6241361947) (lf 102265856147496) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472877) (lf 1112496869227397128) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 8707601874500905631764) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 88255274414894044026257412) (lf 15435956326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7896134315035445444742) (lf 1071960072789655603) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 9445615755937240875034) (lf 1941613) (lf 1941613)) (lf 3227973))) (node (node (node (lf 1613957) (lf 16644595832) (lf 1613957) (lf 1613957)) (node (lf 1071953480082833550) (lf 8412724190796216795166) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761367) (lf 8117360100739585015816) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 8117450201319434911804) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840616371454885892) (lf 1135024766928781398) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 9298194940028278063156) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520916) (lf 7231916388498450808846) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445881521099733975230)) (node (node (lf 14832607389) (lf 105564793733166) (lf 14832607389) (lf 14832607389)) (node (lf 17114341567) (lf 999897533097164814) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820014244) (lf 9445579723841686962196) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375385)) (node (node (lf 6912548903) (lf 6641584554839210524696) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 1153057307447263300) (lf 13490495625) (lf 13490495625)) (node (lf 138554371817644) (lf 7231916400593078714404) (lf 138554371817644) (lf 138554371817644)) (lf 3490133))) (node (node (node (lf 13355835527) (lf 107212853608476) (lf 13355835527) (lf 13355835527)) (node (lf 97318524526761) (lf 7084387486198430908456) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868617) (lf 8781532959386884407304) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 9445732868219250393148) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546515) (lf 1144040762276560998) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 1008916275210747976) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862863) (lf 8191237152325639897102) (lf 140202833862863) (lf 140202833862863)) (lf 70926889590849)) (node (node (lf 999886538786652302) (lf 125356808634426) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197728433) (lf 806241100657721370) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913040425) (lf 8707863083279293595668) (lf 6913040425) (lf 6913040425)) (lf 3227941)) (node (node (lf 6789194545579406164104) (lf 954846691403137048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 1153057310131617900) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 8191237164420267802660) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 8264952078723155656732) (lf 33538393350181) (lf 33538393350181)) (node (lf 1835214) (lf 7305577260705321746440) (lf 1835214) (lf 1835214)) (node (lf 2023651) (lf 7305757426680649449520) (lf 2023651) (lf 2023651))) (node (node (lf 1409156) (lf 878307492533633076) (lf 1409156) (lf 1409156)) (node (lf 93091568025198314593337364) (lf 1116985074618597416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087579) (lf 6936642382528994508814) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768221) (lf 8707854103567829532742) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10404369013426366930962) (lf 95667980976156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 95509714830349899919622172) (lf 1144040757645934694) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843421) (lf 6936669407425293664276) (lf 1843421) (lf 1843421)) (lf 1157564758855778496)) (node (node (lf 303139) (lf 138552693194836) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 1062947930162167856) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 9445525683944693301274) (lf 7449976939) (lf 7449976939)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3309953) (lf 1409359877) (lf 1409359877)) (node (lf 3288719375) (lf 6641602572536254922782) (lf 3288719375) (lf 3288719375)) (node (lf 14295916693) (lf 6493992579054663139336) (lf 14295916693) (lf 14295916693)) (node (lf 16980582645) (lf 9445624775231123537968) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 1116999922857476160) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 8486511175887282241582) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 8781343811501069385742) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 9445795937305731367006) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4093878293) (lf 125355600674856) (lf 4093878293) (lf 4093878293)) (node (lf 139100905971869) (lf 1062947927477813256) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778560549) (lf 7231916391796985692180) (lf 6778560549) (lf 6778560549)) (lf 3162383)) (node (node (lf 99517413531813) (lf 16643981424) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 1153024870713393212) (lf 4899528773) (lf 4899528773)) (node (lf 68726792429613) (lf 8781541976481743814682) (lf 68726792429613) (lf 68726792429613)) (lf 3162439))) (node (node (node (lf 1105927) (lf 878294296514854936) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 1035914783230836766) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 9445525674049088651272) (lf 14967038163) (lf 14967038163)) (node (lf 2089207) (lf 9445615774628938547260) (lf 2089207) (lf 2089207))) (node (node (lf 99516339658901) (lf 123158389456992) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705081) (lf 1026922977138868282) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 8707655914397899292686) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023841401)) (node (node (lf 2080595983) (lf 11677859886) (lf 2080595983) (lf 2080595983)) (node (lf 12819226783) (lf 1112519959374577678) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 8707745989688981749780) (lf 6912794663) (lf 6912794663)) (lf 3244315)) (node (node (lf 15503532199) (lf 8486258962213521129496) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 999920075568562268) (lf 876623) (lf 876623)) (node (lf 62129856929895) (lf 8707655926492527198244) (lf 62129856929895) (lf 62129856929895)) (lf 3178845))) (node (node (node (lf 1122313) (lf 1008893184392585246) (lf 1122313) (lf 1122313)) (node (lf 97318457409704) (lf 864783494948585512) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711950549) (lf 8707754990291166740488) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 8117459212916736180292) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 1135043458626453624) (lf 14429642887) (lf 14429642887)) (node (lf 855787295844221082) (lf 9150620998433449492552) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 8117459183229922230286) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926621089889)) (node (node (lf 2080612377) (lf 138550948364346) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620231151800) (lf 882803944261713956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121016393) (lf 9445795896623801139220) (lf 8121016393) (lf 8121016393)) (lf 3162411)) (node (node (lf 828759099802173576) (lf 6420178592157042720796) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449862223) (lf 5682236760618164142088) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 8117459195324550135844) (lf 70926084202605) (lf 70926084202605)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 1008892085954936860) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 8781316786604770230280) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 8781496952580097933360) (lf 2056371) (lf 2056371))) (node (node (lf 1215997190170861574) (lf 1135014320561684532) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702859460773) (lf 7084333445201925619756) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853147) (lf 8191020979543525720078) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719069) (lf 8781650087062056714310) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 837756402579759250) (lf 123155906297886) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187757) (lf 806222407751811080) (lf 106115557187757) (lf 106115557187757)) (node (lf 7181475939) (lf 8191048004439824875540) (lf 7181475939) (lf 7181475939)) (lf 3227907)) (node (node (lf 1351717) (lf 15033303136) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1153018270220443696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876643) (lf 8191201130125690634266) (lf 876643) (lf 876643)) (lf 3277117))) (node (node (node (lf 4630683653) (lf 13087637548) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 8486285987109820284958) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482325) (lf 8117306057544056471560) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 9445723854422925869104) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496403) (lf 109964249923656) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564823) (lf 9371954891426951331886) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 7231862345302922264590) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023726687)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (node (lf 9298023808193998979228) (lf 1153019920025387016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079493) (lf 8707655917696434176020) (lf 134706081079493) (lf 134706081079493)) (lf 3293455)) (node (node (lf 125906229502117) (lf 139654620758136) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 1112497972765573188) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 9445723842328297963546) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 1135014318682636312) (lf 2617368583) (lf 2617368583)) (node (lf 62125695672361) (lf 6862963506918730334248) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 8191201120230085984264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 8781541995173441486908) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7822230220957885309074) (lf 1035953271707844708) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622761) (lf 1008911877164236864) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938719) (lf 7305757407988951777294) (lf 52232909938719) (lf 52232909938719)) (lf 70927023808625)) (node (node (lf 6375596047) (lf 116560312827956) (lf 6375596047) (lf 6375596047)) (node (lf 4362575929) (lf 806241100255068180) (lf 4362575929) (lf 4362575929)) (node (lf 1108016365720846534) (lf 8191246162823429537812) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178785)) (node (node (lf 15503515783) (lf 6420241640352802766872) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 1112518865231642718) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574767) (lf 7305757420083579682852) (lf 69826572574767) (lf 69826572574767)) (lf 3293533))) (node (node (node (lf 9740205152082650513412) (lf 1026927928699289640) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 434227) (lf 900812291967615016) (lf 434227) (lf 434227)) (node (lf 16711950537) (lf 8707854069482969071624) (lf 16711950537) (lf 16711950537)) (node (lf 16846250171) (lf 9445624786226239815748) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410057) (lf 92369177608216) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026805) (lf 1035951067114553440) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918370892693662) (lf 8191345238716696985614) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 116061638510497148122693696)) (node (node (lf 6509813785) (lf 126456722931776) (lf 6509813785) (lf 6509813785)) (node (lf 565315) (lf 1071955128611618852) (lf 565315) (lf 565315)) (node (lf 7584129097) (lf 7231862351899992031258) (lf 7584129097) (lf 7584129097)) (lf 3309867)) (node (node (lf 1342104577880981538) (lf 7379409283991684235292) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1827023) (lf 7231763262812585050120) (lf 1827023) (lf 1827023)) (node (lf 70926084202545) (lf 9445624768634053771300) (lf 70926084202545) (lf 70926084202545)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 9150611967044938924060) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132995625029) (lf 6936669400828223897608) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 8191237171017337569328) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593105864873598982) (lf 1144021520219095098) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 6051225688587089690638) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 9445804931310846591046) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 981886983952621714) (lf 138549069316126) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 1112479277041090568) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 7231862348601457147924) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 55528894341157) (lf 15301738596) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 999902483382517820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 7305793443383040573466) (lf 16846266603) (lf 16846266603)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 8264979101420431556638) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 9445471630853560107016) (lf 16443416725) (lf 16443416725)) (node (lf 16443547829) (lf 8781713125362212110384) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801155093) (lf 116561319690324) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023575) (lf 8486367063997741006900) (lf 2023575) (lf 2023575)) (node (lf 123709890977949) (lf 8707601871202370748430) (lf 123709890977949) (lf 123709890977949)) (lf 141304358887647)) (node (node (lf 121508719730843) (lf 105564659515436) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341871) (lf 1112485874513608718) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 8117414150532183326740) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227925)) (node (node (lf 8412526037914533249156) (lf 7084252369413516525592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512009) (lf 1071964470836232243) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 8781713113267584204826) (lf 139104127639725) (lf 139104127639725)) (lf 3244363))) (node (node (node (lf 11208302727) (lf 954870333855924252) (lf 11208302727) (lf 11208302727)) (node (lf 11216124826914795126824) (lf 783718701655769128) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430150809) (lf 7305793433487435923464) (lf 14430150809) (lf 14430150809)) (node (lf 1153058410315284664) (lf 8781641074365243818044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080579607) (lf 1144039662764933220) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 1116998268758130752) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 8781496933888400261134) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023743041)) (node (node (lf 122606218076303) (lf 136351522422836) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575993) (lf 999897533499818004) (lf 8657575993) (lf 8657575993)) (node (lf 9076870067985174806694) (lf 8191345242015231868948) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293473)) (node (node (lf 2751766537) (lf 8264925054926368129048) (lf 2751766537) (lf 2751766537)) (node (lf 1794243) (lf 1071986461069115443) (lf 1794243) (lf 1794243)) (node (lf 110620845065368920025317422) (lf 8781496945983028166692) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277151))) (node (node (node (lf 756688309476966532) (lf 1135014319756378152) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1482931) (lf 9298122875837170237480) (lf 1482931) (lf 1482931)) (node (lf 1117015867253227720) (lf 8781650052977196253192) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889607261) (lf 9445723865418042146884) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10268876937) (lf 116558433779736) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504349) (lf 9372081019704308629600) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338141) (lf 8707863079980758712334) (lf 6510338141) (lf 6510338141)) (lf 141304359002305)) (node (node (lf 6510092313) (lf 139650862661696) (lf 6510092313) (lf 6510092313)) (node (lf 1728707) (lf 1112492473865175088) (lf 1728707) (lf 1728707)) (node (lf 6778593321) (lf 9445471640749164757018) (lf 6778593321) (lf 6778593321)) (lf 3244337)) (node (node (lf 1342130966965370914) (lf 7084306414808068325404) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040714439) (lf 8707502788712033533960) (lf 16040714439) (lf 16040714439)) (node (lf 8657969201) (lf 9445723847825856102436) (lf 8657969201) (lf 8657969201)) (lf 3244399))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 4094009381) (lf 6420241642551826022428) (lf 4094009381) (lf 4094009381)) (node (lf 15034073288) (lf 6493920521460625080328) (lf 15034073288) (lf 15034073288)) (node (lf 2007251) (lf 9445795905419894161444) (lf 2007251) (lf 2007251))) (node (node (lf 900812294652502148) (lf 107213927350316) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538661720085) (lf 1035920280788975656) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 5682263785514463297550) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 9445795923012080205892) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10404224882845128286226) (lf 138548666662936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311917) (lf 1135032458745348196) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 9445804900524521013262) (lf 1843423) (lf 1843423)) (lf 141304224555201)) (node (node (lf 1297089473536049176) (lf 138551887888456) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 11953868501719538221060) (lf 1112510066051481648) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282160192310947151912) (lf 8191147086930162090010) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 15906349229) (lf 7084306415907579953182) (lf 15906349229) (lf 15906349229)) (node (lf 12544308434414017740820) (lf 8707556831907562078216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 8191246178216592326704) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 1026927930309902400) (lf 1812111379) (lf 1812111379)) (node (lf 1515687) (lf 7084360467899201519662) (lf 1515687) (lf 1515687)) (node (lf 68725718605909) (lf 8117261024846317568014) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131196) (lf 9445795936206219739228) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537051025429) (lf 105564391079976) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472861) (lf 891811141637423112) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806341) (lf 8781388850795878055956) (lf 6778806341) (lf 6778806341)) (lf 3260681)) (node (node (lf 88255274414894044227608580) (lf 136354877866086) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 1071960077420576828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478821) (lf 8117459189826991996954) (lf 68726792478821) (lf 68726792478821)) (lf 3260741))) (node (node (node (lf 11074183301) (lf 16913031292) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731410574) (lf 8486511167091189219358) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232641372183) (lf 8191147077034557440008) (lf 52232641372183) (lf 52232641372183)) (node (lf 974951) (lf 8191237177614407335996) (lf 974951) (lf 974951))) (node (node (lf 83418980840616371656237060) (lf 1144031966183538774) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 7379562422871689527354) (lf 3825639449) (lf 3825639449)) (node (lf 1008927827197329564) (lf 7305703364793423233038) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445881518900173848766)) (node (node (lf 990895282651873428) (lf 123156980039726) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819325103) (lf 1062947927880466446) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 3408153)) (node (node (lf 11342766243) (lf 7084306412609045069848) (lf 11342766243) (lf 11342766243)) (node (lf 1646729) (lf 1071965570347876403) (lf 1646729) (lf 1646729)) (node (lf 1135037413930598572) (lf 7305703376888051138596) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539285))) (node (node (node (lf 13355901063) (lf 1116999920441557020) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 8412553059507934543912) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430052505) (lf 9445615746041636225032) (lf 14430052505) (lf 14430052505)) (node (lf 17114833147) (lf 8781713131959281877052) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429642899) (lf 136352529055856) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1026930673720262728) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 8707745986390446866446) (lf 140202833862815) (lf 140202833862815)) (lf 70926889525345)) (node (node (lf 999903581552459926) (lf 126456320278586) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197695665) (lf 999897533902471194) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121098343) (lf 8781650059574266019860) (lf 8121098343) (lf 8121098343)) (lf 3260709)) (node (node (lf 828759099802173604) (lf 9371900836136794882072) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6375989319) (lf 1153052358504087662) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696787118) (lf 8707745998485074772004) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3178857)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 59926672416805) (lf 7084387479601361141788) (lf 59926672416805) (lf 59926672416805)) (node (lf 1835208) (lf 8117233999950018412552) (lf 1835208) (lf 1835208)) (node (lf 2023603) (lf 8117414165925346115632) (lf 2023603) (lf 2023603))) (node (node (lf 1409180) (lf 1008913530995081268) (lf 1409180) (lf 1409180)) (node (lf 93091568007182266614972436) (lf 1134999473396514856) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967087323) (lf 7231790287708884205582) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 8781641079862801956934) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10404369013426501148690) (lf 95668115193886) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 95509714816837451367415836) (lf 1135043453861691504) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 17248821469) (lf 7231817312605183361044) (lf 17248821469) (lf 17248821469)) (lf 1157563659344150720)) (node (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404162) (lf 1071953475719815216) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8255283307) (lf 7231970438291049119770) (lf 8255283307) (lf 8255283307)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 7084324430306089467934) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785989) (lf 6936714436824497684488) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 8191345257408394657840) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 1135014321366990912) (lf 14161240211) (lf 14161240211)) (node (lf 1466535) (lf 1008901981559586862) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 9445426598155821203470) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872510601273245884) (lf 9445804944504986124382) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6241361941) (lf 126455112319016) (lf 6241361941) (lf 6241361941)) (node (lf 139100905906333) (lf 1112518859460280328) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162274341) (lf 7305703368091958116372) (lf 59930162274341) (lf 59930162274341)) (lf 3211535)) (node (node (lf 95119098552453) (lf 16912449648) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1153024867290767420) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 8191345245313766752282) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591))) (node (node (node (lf 1006706695) (lf 878307490654584856) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365801) (lf 1144001175227334686) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134471) (lf 7231970428395444469768) (lf 14430134471) (lf 14430134471)) (node (lf 2023655) (lf 8117459208518689669180) (lf 2023655) (lf 2023655))) (node (node (lf 117108525703317) (lf 1117015865977405536) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 9298059838636526469184) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 8781442890692871716878) (lf 1826911) (lf 1826911)) (lf 70927023841393)) (node (node (lf 4228112411) (lf 136351119769646) (lf 4228112411) (lf 4228112411)) (node (lf 17114325167) (lf 1153019920428040206) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365639) (lf 8781532965983954173972) (lf 61029808365639) (lf 61029808365639)) (lf 3277083)) (node (node (lf 11745419427) (lf 756688307798474776) (lf 11745419427) (lf 11745419427)) (node (lf 745539) (lf 1071977664975962163) (lf 745539) (lf 745539)) (node (lf 69826572574827) (lf 8781442902787499622436) (lf 69826572574827) (lf 69826572574827)) (lf 3195229))) (node (node (node (lf 40134926082057) (lf 107212987826206) (lf 40134926082057) (lf 40134926082057)) (node (lf 105564995961004) (lf 9298023796645367906344) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101239449) (lf 8781541966586139164680) (lf 15101239449) (lf 15101239449)) (node (lf 17114816747) (lf 8191246189211708604484) (lf 17114816747) (lf 17114816747))) (node (node (lf 1253401) (lf 1144050657881211000) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261234) (lf 1117002666804641864) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 8191246159524894654478) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926621089857)) (node (node (lf 4362330141) (lf 116561118134336) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620231151792) (lf 891811143516471332) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121016361) (lf 9445804903823055896596) (lf 8121016361) (lf 8121016361)) (lf 3195179)) (node (node (lf 828759099802157192) (lf 6641539521041959993372) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6375989263) (lf 6051171642093026263048) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946225) (lf 8191246171619522560036) (lf 62129856946225) (lf 62129856946225)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 11879686309) (lf 9298167905236374257692) (lf 11879686309) (lf 11879686309)) (node (lf 14430134419) (lf 9445399573259522048008) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 9445579739234849751088) (lf 1859795) (lf 1859795))) (node (node (lf 1216014782356905990) (lf 1144021519816441908) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 6936804533563976614036) (lf 783720900679024684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070931) (lf 8707529813608332689422) (lf 14967070931) (lf 14967070931)) (node (lf 141304224653533) (lf 9445732873716808532038) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 981871590655615122) (lf 125354929586206) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139101174472891) (lf 1112467182413004808) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 8781343814799604269076) (lf 15504023779) (lf 15504023779)) (lf 3260675)) (node (node (lf 29140078370853) (lf 136354475212896) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 1153019922709741616) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007723) (lf 8707709964190497603610) (lf 1007723) (lf 1007723)) (lf 3326269))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221927) (lf 783713204097630238) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832803989) (lf 8191093033839028895752) (lf 14832803989) (lf 14832803989)) (node (lf 16980549845) (lf 8707863098672456384560) (lf 16980549845) (lf 16980549845))) (node (node (lf 29138736029715) (lf 1135017070347386952) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023615) (lf 1035923579323858990) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 7305649321597894688782) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023595583)) (node (node (lf 103914386186389) (lf 95669054717996) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592315) (lf 806225706689396750) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 8781442893991406600212) (lf 134706081079461) (lf 134706081079461)) (lf 3326223)) (node (node (lf 6641602578041397330052) (lf 139654889193596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 999906881429028932) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314358828) (lf 8707863086577828479002) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342663))) (node (node (node (lf 4764852231) (lf 1144021517937393688) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 7084324435803647606824) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101255893) (lf 8707709954294892953608) (lf 15101255893) (lf 15101255893)) (node (lf 17249018101) (lf 9445624781828193304636) (lf 17249018101) (lf 17249018101))) (node (node (lf 7822230218758660702340) (lf 125357412712548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 9150593972437638709312) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 8117414147233648443406) (lf 69825364451359) (lf 69825364451359)) (lf 70927023808609)) (node (node (lf 52228882915343) (lf 125356405981236) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362575921) (lf 882803943187972116) (lf 4362575921) (lf 4362575921)) (node (lf 1108016365720846502) (lf 8707754996888236507156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211553)) (node (node (lf 1384489) (lf 6862963498122637312024) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 1071978764487606323) (lf 1695939) (lf 1695939)) (node (lf 69826438324271) (lf 8117414159328276348964) (lf 69826438324271) (lf 69826438324271)) (lf 3342685))) (node (node (node (lf 79791760605869319544422404) (lf 1035935127954047016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 483379) (lf 9150485872852442087464) (lf 483379) (lf 483379)) (node (lf 15101141145) (lf 8781641045777941495816) (lf 15101141145) (lf 15101141145)) (node (lf 16846119099) (lf 8191345268403510935620) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428896601853558792) (lf 94568200896536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026797) (lf 1144037459111051360) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371950412022486253726) (lf 8707854072781503954958) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 116061638501487749844697152)) (node (node (lf 6510092319) (lf 12885819456) (lf 6510092319) (lf 6510092319)) (node (lf 581699) (lf 846773490995847216) (lf 581699) (lf 581699)) (node (lf 7584129065) (lf 8117306067439661121562) (lf 7584129065) (lf 7584129065)) (lf 3326251)) (node (node (lf 1342130966160048162) (lf 8264852999531353325596) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1958095) (lf 7305550239107557474312) (lf 1958095) (lf 1958095)) (node (lf 8657969261) (lf 8191345250811324891172) (lf 8657969261) (lf 8657969261)) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 1035913683719208988) (lf 15906250925) (lf 15906250925)) (node (lf 64327672045637) (lf 7231817306008113594376) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 8707746005082144538672) (lf 8121131093) (lf 8121131093))) (node (node (lf 113260302033030) (lf 900827140743299136) (lf 113260302033030) (lf 113260302033030)) (node (lf 9002857884217955877012) (lf 7084387488397454164012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846119067) (lf 6493947546356924235790) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527037) (lf 8707863122861712195676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 806241099449761800) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 7305649324896429572116) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 136354743648356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 1112511166368432188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943843) (lf 8191237158922709663770) (lf 16040943843) (lf 16040943843)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 15302418532) (lf 13221568645) (lf 13221568645)) (node (lf 131404458745999) (lf 8265006123018195828766) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 6936768480020026228744) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 9445795912016963928112) (lf 16443416757) (lf 16443416757))) (node (node (lf 83417800140907063963435012) (lf 1135023667417153620) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361316282518) (lf 9298023803242437673012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 8781388847497343172622) (lf 123709890928797) (lf 123709890928797)) (lf 141304358887615)) (node (node (lf 12684861589) (lf 116559775957036) (lf 12684861589) (lf 12684861589)) (node (lf 12953575611) (lf 882803942785318926) (lf 12953575611) (lf 12953575611)) (node (lf 1062975421309026468) (lf 8191201126827155750932) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277077)) (node (node (lf 8412526040113556504708) (lf 8264843990133075312664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 1071964475467087940) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 9445795899922336022554) (lf 139104127590573) (lf 139104127590573)) (lf 3260747))) (node (node (node (lf 13355786375) (lf 1008892084880957468) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333678124) (lf 7084360464600666636328) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101255881) (lf 8117450172732132589576) (lf 15101255881) (lf 15101255881)) (node (lf 8389615723) (lf 9445723861019995635772) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 126456924340326) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 1135012667536048192) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 9445579720543152078862) (lf 140202833862875) (lf 140202833862875)) (lf 70927023611969)) (node (node (lf 122608365592731) (lf 138550545711156) (lf 122608365592731) (lf 122608365592731)) (node (lf 8657575985) (lf 1071938082557026324) (lf 8657575985) (lf 8657575985)) (node (lf 7584145509) (lf 8707854076080038838292) (lf 7584145509) (lf 7584145509)) (lf 3326241)) (node (node (lf 3288670217) (lf 9297969744653746339864) (lf 3288670217) (lf 3288670217)) (node (lf 1925315) (lf 1153051255569743923) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567638062) (lf 9445579732637779984420) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293535))) (node (node (node (lf 900803497552822404) (lf 1144021519011135528) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1532083) (lf 1008898683024703528) (lf 1532083) (lf 1532083)) (node (lf 1008923978503880856) (lf 9445732839631948070920) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 68727731888189) (lf 8707863109667572662340) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12416393365) (lf 123155503644696) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 1035953266137808996) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838175) (lf 8781650056275731136526) (lf 8657838175) (lf 8657838175)) (lf 141304358969537)) (node (node (lf 1297071879068287000) (lf 123158724870216) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1859779) (lf 882803945067020336) (lf 1859779) (lf 1859779)) (node (lf 8121098313) (lf 6936768489915630878746) (lf 8121098313) (lf 8121098313)) (lf 3309873)) (node (node (lf 1417261) (lf 8412471988117571960860) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 8781289765007005958152) (lf 13893165199) (lf 13893165199)) (node (lf 111830139851395718072385586) (lf 8707863092075386617892) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p32523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2160428015010d40b61bc843300960e42815c51108193e7e34484b29db30a842ff8ed90f1d07061e58f9e8373070400c81b8847b018c11e80a0a05318d43565027882a1282812c4910c35408e3aa8184a0433e2c2da501f83f240763ba87509f731c2c7dc870c8e9720643a5501b85b60da27a0c1890f9f3d043e7501986f20e42803c49b02ba401a80bc1df00f140560d881e8a027141c206501186be25da807c35f0d0225ea806c37d07c5402e1bc804b0725402672286811c991f4e3e988010f4d401e08b9005803a027a801c67105d93f7634485b28edb3f743b646bf80b200ec03e423f8d7e08fc2f34ff986863fe40b54fe585ba3f940814fa187563e82800c68912f53ffe4be89710dae25e27fec50109653fee2808ad89ff30aa41b44ff78d061a2467d4ff58eb605fa3a4c7490182205c39c4f0986ae097a3f7c7ef10323c223c0c7990f01104e209861a9edb140c7b64ff383be01c27f8c1df1dbd202640485fe9fdf1a144bd4fed821a00340fd4feb808204d405580d89fab1d247ea81829fd33b143c94fe780420f8a39dc0c10e4601ee40c873a80f301ec00080789fcb0ad41b44fe3809e3e8239ec8110e793f86053810c9fbf1d247eec8170f413f6e0e4824285df09fc1774fd982fe3f5e3a48fd5902e1d527e9c2e913e13f4602c80a08a131af4284475f8f321d7a7e7c3e31f9b16842cf861a9f970d5c0c24f9f9f3e0ba43b9874f02153f2605382e902193f1e1bc803f078a0e4a7e2c22d01293f0e10285b29f83029c05f4fbf804a0f8a7dec0ef01a53eee30286110d593ee631686ac9f6f19b41774fb587c63ece1bf861a9f6308b412f4faf89f612ca7cfc3cd1f3d0a4614880d69f5b3c2c3f64fab87963dd2784c77b1e113ea63f9830d0f2b20043ca475b90021d6a7d3c76d102e1de27d2c8190f9d3e8e174896c9f43077c03a45098a1213ca7cfc2e903f13e7602c809e9f3704c42594f9986be097a27bc6510c9a13da7cbc6510c9a13b27cac5290a5a381279dc2af0c32155a32dc64d0cb63cea3f5c7eb07113e4e05280d28e9f20043a74f9183ba37a27c7c65b09093e362d98f8b89ea1f527c4c283050200a27c3c1df14e91fd63f087f50b651dfe3f0877e9f0b005c0484f83809211041c844f58fc21fd2278c4f507b213c279bc3db07c213ba362c64d06963cda176c64d0d890a6618e866d0d4d06ae13f831905360a641768047035602ac0144395807e0f141ca4f8185c607b27bfc27d019a0b5c14d472d8e5a205c39047c38f860f527bec0750e4b20443924f7b8e5e3de640c87ee90471e74146482185520a940b1479b8f36208c4104f77891a055c0844f75814e04227b9c72f0f4720643d14f718f5a1fb27b7c2331c813db621b84c69ed70ddc1f58057073e025c7b4c7b110221cc27b3c73501353d9607e807e8f0f20543c34f63817a0a327b0c1cd0ab13d7e15a81029e67192c7994f5d88a213ba7adc3c703d93d66214861a9eaf0d0c1b84f558392092a7a9c6130d513d4632582e31e653d3e1a785e49e9b0acc15281ec9e970acc0f3465d8c960b8c32e478b8c96197238ec71d0f150a3613a828c9e93193433386c09e73193c79c4813902a204a7a3c6350d510a7e13e829e9e8b199c3534f4384fa0b4c14d416986a2058a0b2c165056a05a27a0c8190ead3cfe31c86a89e7b143426348078c9618bc79c82a70cb91e16325863305b2197238fc71f100e17fa3a2c7c90e891d1e3c287469e770a9c15286c30c22155a79cc5170ab11e763ce8785903a1e1279bc6730d891e3638f878d05413cd61d68c0c9e6718b432e4f3184fe1934339861a9e5f09f414c429d84fa0a72796ce1f0d02386a3e4c8230f91091e33386c2848b091415982469e570304794c7a70e7f200439f46af892a045a14bc27d052d1aae35786030d553c9e13f866d05e13c9631a86ad0c2214f2588c27f05d9151631b86ac8a7f193c0e8851f0aad0dce29f86050a890dbe1b982a506dd2c3e15282b303d52b7656e8b0f0da62c42791c63b0a753c8638083450d89033e0678f1f8082022a78ec45107491fae3d485870e331c643f54f1b844a3c66021808c9e2f1fc43d2c8110f493c56020814101153c4e0228392874f0dec1d34f11808a0232787c217011907be0e6855a83d307a415381ee9dbf0ec476f44e389c6059a786c5f91e093c2e40b876c9e13077c12e4f0786ea14a401883889e0b14a42d84f0390021f4a780c3750a5e0e2277fc3750a5e00dc1c44efd83ba068277dc02f1df3077403a47758e321dd277bc59907c53bd601b837507120694779c7a90ed31f843b44ef1892e186a777c3f707f2092a776c5990b851dbe40c876e9dd708c404c4ee99d8e1d82773c0991d833b043b74ee587f2102a771c49b07c53b8601b81d9075e3b7e02880749dbb164c11781f69db700dc0ed852d03413b6640e88088f5b205c3d64ed78ec620643914ed58bde16c2769c5910b613b4607981809d9f015c04c4ecd87ee102a065c3510cce032a765c0991d930f340fb4ec7902e1cb2762c8170e913b0e3a58ec190321cba3b2c8110ec93afe1fc80a09d7b0f6c204444988221122065c64d09ce1bec36240c98192032c0144ebb83a6157275cceb9161615dc5444eb98abe15945464eb7839a155a75ac06707513ace16182f506c106be0d481af0051) (ReplayFast.packedGroup 6 0xec48ae515f9e060f528aed0ff22b71c848acc7ad2099455e852910d0e6e1f5a8aac23322a741747608ecea2a305341f8809b229f17748a6c8030e69452e0279110a29300b402790ff0e461c843a58ec72221451e0a69040a28b0edc80c40138e9e004a8a1c071050a075c0db51418a5e040276ac503098904062c68ed481f7040407d82be9f6b1a3c8788fb4a27f16442da4415a15a105289ec48b225613f47629066a2770fb43c751398b223c32819c09f206602823a1c7430fad44de1a382eea0670d3481950a589fa429289ac22b014144ce055811aa263056c897c3e3023619d4177481b90361a2a896c2a502cd44ae0a88291891a042207fc0ff052144a62c981f6a24f018c15f5125a1e20f8a891c43b20314486245814d2112042288fc01f037903e607f80f9057d4476760809aa237443488cc181222f1d6c39951159d8e4432889c069057d44361f7910ca22305347d58096a21f029c060510d82aa025a885c44d083144262cc8ee2a20f132c08d910586921f92881c1dd1dbd44060278072a1ff03cc03950fd89f612ba765c22d031a3b2a87dc18d0402067c05b8714a1f308940218090a1ef1cf43a650f587de055c04d50f381a218fc06950f18b3a43be2cd861aa1db0344069863f1e5d43ae31e829ea1d31a5c2e250e7873e08ac2a385e4a1cb19ec257505d8b26063482e50e3a04a186c2ce83e2a1c30de41f150df87d2427a86ed0610e5a01c2869c3ef21a5402e29c900a901f203c39050db87d6152c11990d9873e036e7b48ece81ab036c00b80d4a1af14c429a838d204a132c2dc83e29dfb063477e50d5893a186a806c69d0d1e4094806861aa1a7055c04b50d18eea1d02867c4051f3910561bc839320320f8c2988535082a126430d50cd88420302865c3ad218d4326004839ea18f14b41c450c588420e1a861c21f1e2143060258539072d42fe28b8556a17b1be435450bb87e240f2826c3e9209942e61ed85c29dfb149477e506187e2418285bc74f07a942d629285c2a167077c1d98075216340d41c350af891a1f0c3a98108a15b16742cd90ab885610e430d50a989160432853c5650711429624484b0a13f14b41d6909ea1471eb43d050a18a5a0ecc1c4509f8712152c3d087ad073d427601f843b20f1426e31b86a8a1331eb43905083a106423a84bc0090129425602080d8a12714bc0c685b51f5a07da848c6bd09d9423e05381290211423607280e90051422e7638096a1131d3c3998096a10f027476081f6a10b1a042fd85b68b5718ec2a145a9884200d42d585a9096a1f4c82b50839fbe415a840c18d03ed41fe3d0848b0f1d41f629585869dc71004771507b8c7614f283cc3c5203141de02f8028a0eb1a042fd85b2a0e30814838507388a20e8a838c22d20de1cbc04c506f8ede164411687b9002207da38dc591031a1c6c3e1506d8b221ee2835c22d1dce401a834c78f0fd9419683281f6a0cf1f34258490d848a2432832c7770f85418e022808aa0c3013c775505f8aea15dc03a505d846607da82dc4890f854166245810aa0af10841c5505590061772827cec50916413c08450538542209a828cec509160434827c00f0f1d3f862458fe0a09b152c1cf504b8bba412640187b4a08f02ac08b5045809211041cb50438b221e3a820c04f012d40fe11d80a2a07b013c1198098a077013c04c50078b2208b40fc4fb789e63c76339834b05dd3ace1188ece905b055c7bb882b800e025a40ec58d0462177a40cc1f7102f002404e481587fe019404f4811813200240fb480f9d8e20361168ece901708b404c47eb86ea1faa11fc405047d1aee1fd8f1c870f0dd41c3438b86ea0e2a1c2c37507090e261ba83888893192422446558c861952225c6490895191632286ba8d73191435c43a186ee0e821cfc377073d0a2613a8288851709d4145428f84ea0a3a1cec3770739202619b8eb28fcb09fc7db47bd8806401a3ccc8150f790a8640a82a08e371e6438d47978f321e5a3bbc7990eed1dae3cc876a8ea71e643a947438f321d0a39bc7990e6d1ee640c87b88e272064389476390321d8a3e5c7e50f951f163f287c49003207440447e18fc220b23fcc80110551c5640887148f6320443d8478f902e1e3a388c8170e211f6640b87f88f83205c3ec45ff901e17fa3dfc80d0bfd1ef640585fe87ab1efc1ea47bb8f7a0f523dcc7bb07a91e463e083d48f1f1ee41ea42a18f220a8238bc78f0541004e38b80128e271c4c009471b8e36004a38ac71500251c463888012a0730dd41d98529006240ba767c3eb1d9d3d8601f8392872b0de41ca4f3b8c9e3d82123c64d048d3c863268f2083df193c0f74f0787663c1a1d4c37b07510e8e1bd83a29d6b0dec75a46c18c9a1b02178c27f05e11b2632686c88d871934361441986fa1062363c64d0d8d02c614180b0853709f414d45598c9e156275dc64f1d751576327855c8aab193c2aa4eb78c9e3ada2abc64f0aad156e327855a874b0dec1d2452386fe148a1c7c379071d0e5e1bc839687270de41c941938502064a22ac65108a908f6202823c8c1f183c79d4f8386f23e0a81bc3f91f393c4e1bc8f128fff1ffc3eec8010fb940d63d18722a04b124c8124f5d87f63d72819c235057d200e3f08802a0631ad42ef4391807e0de421983c5072140be1c4872b9e2e16c2043c7990e55)) (q (ReplayFast.packedGroup 6 0x42283cc03920f13e7e09884fd09123e7a8f1cec51e16042c0fa814923c5468e24487c11d8e13f48868155009a468a277c7ad1d8e015c9148097088a13ba958c50d080d4ab61f992ac873f01441cf52af8782101a956c50d25570eec20352a983ba349a953c7a909ea16ba950c3e5254235641f390131acd4a96289840ea547181422152a187760f94205529f877a102294ec6170c0a145c1c98442a53702bc20c52998a16101a35dc37b076e1aea94bc7a507094a56032929386f61aea889c06722254a4609d91f0a51f0ae40f6527da51e0d6493e528f86b6384a946c3f307ea1152945c6b50bb54a2624783fb09d94a1e0228396a5070eec941528580a20ebc039439d87d20e72941c45108f94a062088424a4ff0d0c0b382a906d949f61af8e12937303cc14389b8a4f701941ff83a49f631dfc7d84fbf9f7e046a93cc0390115447e00a911ea4ef0fd4204527587f210327afc2dd1ebe0db2939c037214149c6143926f8a5a255a936c2f712a549ae222926987d648a2933c22d04b149960538f768cab055c82040d58286035230fc61f0ca92bb62738aa186a21b1a168c2d1196a14a465e42d18a5a14ac67342a1828a024206ec64305a203741504a7795da29dc2b38a72953b013c845807495372d541438b6a95332a645518a9d05ea2a8254cca99153e0bfc54d4a9985f20c1454c509584fa0a0c84a52638d361332930c1db150520b67628ec707de20b292fc1db050e069a92ecef3034d496e0ef802d1e0e496681a8edea4af039c01449858ade2612574c04f012917fe38e85fe813b015c1f5809c95cf2ba4573525583be076c61c525387c2170240fc71d103d287e2b78a1e95db16042b58aec8ad315a42bf858315114946327864d0bc1493e02b804f188549360278074a16700c4859524b8a5214ac5b65249814e4912923c25f23a23b3a566cb07159a0bfc5615245a1ea490e7618f7695d32ba492185830aea2a12921cae9151a15f45824ae98afe16142bc8a8295cf490c5748ae70af62bba574c5770b022ba2921ca7514ee15cc538524187ee101a277c14909dd48fe4158108a47b1e8c862523b80ae0e7a91cc34d0485425e102822d04be1dec3bc876f1d8e425c0fb5149824245228a8c23122a103ee03f8081039203ea91bcf03096d48d601c916aa4671f34259523187f21022917c6b509b548b60a2922b8436023a914c05707393f867f080c505fe12d2913c689096948961e09223808a4062847c48b211d48863e984b4a43f1e5c3eb521d8ea61f5a90dc2e90f861ddc0fc5219870e485e3e984b0a42b16440fd521380a20e728a5c0f30242029c06087391d8e3b148a546af802a007424a813b02361abc04884c906920c743f25211880a02823a3c28f0e8e03da907c785036d19ae0e985568233126c08c46698cd219ac1f1520d8a82012421d46b9867a1ae2905c22f03f11bee33386fb0d494826190836ca40f01941ff80a0a40b189416583051ec5118e02f83a508c601fa7bfc32d1efd480e2cc85c4a403199c1764faf89123eba8ffc48f08020f8a8edc37723b547f610b8090a3b3143c8ec51fb8b1619ec2e251f9898e1334243867b23ef1e3c3f685b2a3eb010c787516f87b63cde79b84ed06a21b0a823d16f208d47ce1f085c2a3e3125426351ef8082050404850ff805a43fa8f6c429086a43c28f5c49b23d304d482351e7892a046a848c4012121422e8458720a3cb3c0c25750ef8b92170c33490eea3c708ac051443f8b3a166c21f842f0c35478627a85b0a3bf029c245871aa3bb053404b476b8ed61fda8edd04d0b1a469a8ead1d5073d476634b84c4a3af122c3dc50af814e42ba8eac5651dbd474e12e809b23a33b1c3bc43fd86f60ff2780c0370eda3c028e7c18d239b00dc2968edb1de60e22817c3750a5217e481751cb893605aa8e4c3ef091a443439b87c29ee700c41f583af20823dcc1c451c7831a06828dec1dd237947161c487a90f561da404381a1001201d28e0c591238127b60a889eca3870bbc33a83e2a38317e481c51bf8e423b828dec02f0a56440c76b81a0a37714947895185806e46128dccef3034144e61029138a36f021c03a51b5a1460e228d9c00700e146c63a5876f232a04228d7c499092e45828d6c591040a41a42d851ab806e14bc1c5519fa33e42928d4c05707d6025a8d3c7b10f7546963d18f06903700c41c3807308363ef238fc71f10353db624781411ed910ee21d914482c3100c0b08f9ca347136422283a4a34312248cfd0430f990ff61fe8fcea33b08c404d519b845a07d20fbc591040a07da8ccc22d232f16440fb51058236441408b518fa31e0e1a8cac00d03ed3bae1f88eeaa32704ec0455191884243148c7c7d3214946361188ecf0e621ec4826518b8d02140425b518984663b3a8c3c2b9048546168658ef31db5460e3b68388a30314741d45131a2621aba8bfc18d0e2545f63e087cca2f71e9c3d5873f010e45e68bc80c0a2e300d402883af22e118de26484c70c6e19a430d5179800e01ca8bbc0a7225519ce339834b0d8545d61d99173809e00d48b8d0ff206a43128b7c3490235431601a90c4931f04047c590a492ff25fc4c7839b132545b6201815d1f3945ae10f808ca2d308cc843516780d2155c1d1516582aa13f488d5163893e12748b0c5310a6a186a8aec051005a) (ReplayFast.packedGroup 6 0x1c8c3d1838d1c9a00c41d783890a4a014478390a1209a39a46ef8e6b0f7f16642d3c2250b8514561c68e4d01e245e46a280410062145466f804f0b4e1cbc39887a30f621efc72b83af07d63efa3dfd1791a8a0104078851519be013c1c68e4d00620fcc77c8e170cc70ecc7f145a7a2f2351402080f10a2a337c027838d1c9a00c48868e6507ea4d6c77c9369012914561fc934b08123c3c72b40f189f20e347268bab175e14342838e5f1cca12242d38cdf009e0fbc0aa910d0e661f7426d83b309120fbc1ba804f221a1cbc3dc86630e621ec439287a3259a00c48ea8387071201cc20f841d0a2a03c43df87cb089615941cf45a79cca12241c68e4d22f23514020803117562ebc045811f2696395c1d783e7231e107c20e85a71dca3c3e028838d1c9a00c47d091031c2e3c3c6ef45a786ea1c8c3908fa50f46169c1c4535583be46dc783534b87f247c61dd840aa2f30e3472683b322f20e3472680310a1a141c72f8e65084204bc8c75179871a39348bc927519be45248b98d9b0276397a8bcd17923e249d466f51f1871a39348a491731b3647c472f517981e60e347268031083645e46cd80a70242030439c873f1d8a1c9c38f8e6524ee0eac1dd936d21fd45e68bc841b071a39340188387071a4d528bcc41b01e60e3472680310f4e1eac39f80872696397c09783b322f14d2e3d58087071a39348bb8cdf25db013c1d990fea2ef04ec24a83f9011644c600b801b2261441e0a080ab092a441c8f4471f824245da2d3c4b30f1e169c28a865f0e3d443e11285c689730484887443b80a243fa1c6c38d1c2e01147878ddf031a3c440ff93611cd24d7c8de8e56871b0e34217c3c11e250e3602293650a4a10ec66f8f1103fe0114045811f26960fdc0ef84b926c239a45d88bad08360e3431d923109f210bc72f92ed0e461dec12e822b0142481c0268e5707624dcc49481b11bbd4bb67d28f7909620f4c2d8443b809e077c97687790efa3b1c392843b101a395a21dc04526e201c4016843aa6e301149b85373808a00bc88180711cae4dc6079843b88763512976c1df09724d849768e68a6df439c39052ed840a4bb29a5c1df09724d847348e6b26961de4117820504b94d2e7358ec70f5a418466f83f908160ed49a5936d80a2395a9b5c0711f9f00240d044b9a6c217e4734442f86f210bc25c8fcea6d308b470b536786ee12241f3878ea6cb0f0480c53638bca178c1a885a109ce0bb21c7c525071d4d8678d90c300da07a470b81df26c20f0449452af87ea1414957512380920f048915361a6be0ec472b4415882a40629afc3b507e6102a9aec3ef23454d6e0a4814d23d6366a8dcd1b907114d660ec8201009e00bc7658074a6af01142199018a59b05541f784fd09124b3277cd1f51bbe10241d58ef8a6ab0ecc726535387de025a9a8c04101213b2e3908ec70e461dbc7654ec9845a3b2440551b7a36e1eaa9a7c3f508194d36244913aa6970eac1da904d1cad4d261d8904ca68f16342f585b0a68b0f0c766511b82aa446a9a1c059206e03ec9625341875a17a62318e568bc717a41ed85e2a67f02ac08a428d8c520a3299ec34d0495191619d8644a677189c14653398c723cba332c5d50dba199435c533799be055c73252bd868e179a8efc03323bd07e609292bc821b3c2c76281f903ea0f4c006810ca23b0fc488e905ca5b70fc496d53358d361322999c2b90495191633284d30c894cc61a1836ca65f0b6414d532d85b218cc79750e787d6439a995c32b09954ca60c6819ea64f08ac13850938412164c1199092a64b1c940385323843a1712990c6a30b8903ee1a680faa63f04ec0b24f6580763d9298ec6b1088a13b298dc1d304914c66317865ca59b4b3426c53178e6e1f8a761c1571eee3b0c04e52c189160ba4960901d24154c560e681e6a6270c8c1b753118136474412f530f86b21a1437a530d83fe4172985c14525e14c2609d8090a60f063476e46a18d42186a982c1351e3d4c0e01680f31fe54c060ff8090a5f3418411892f88cab0fbc32a52ff83be098297ec22d25f7202c97cd1d104b94bc602192f09f8b013c7e252f78086088404652f589160ba4960800d23c54bce021808aa5e3088404852ef825e3b42186c3590619482e2c9920aa5db08b412e52eb85ae0a5a974c513081141ce1fd9072a5b74b6c04c52e788a24a22972c05f01014b8e02b904ca0a30ba42c99050a5c3122c96052df899611ac26441538476481a029c05302a6025a96ec0fd0109422e8458072a42308ec90852db8e6a200c2ef401f803e14fc1d352d9805e440a96bc3e9073d412e1f4904b073d4b562ee92d38eee2012968c3f3077a017c1d352cf8a2e1552966c7e30e6e025a955c3f32555426684c8076a5970a1c4af52c98916053408552c7802a0232962c0591d7d4b0e01c808ca2b701441d8915b1dbd0c36342830c87a30f3c00783d125820ba43a8877503f54b06174812b02194afe09d9278a57b05340c287570eaa1d2c763809b012a0f2c0038108a5770b5414b52b982623f2a95bc293036d4a2e2c9928aa56b14dc299861aa3ab055454e4fbfa3aa0e22175c49f05d63efa277c3eb09dd439e02b8ec70f5a439c04c52b38b22082c17483d50f221d3c3ba810d001a485294fc227011d49de283927688c70f1c01c83f308c64a7a914c48b024a))) (q (q (ReplayFast.packedGroup 6 0x4e6e77f939b0f511fae2a587eaa0ab0ca40de47eb8a5217bc2c683890e561fac3d4824f20a94e5e2948035272e0e228e7c201239d4f2611593a2a30f0ad48c353c78f5213d42db53c59e1607da9e1c52f22f14f061a1832306d1407e80f8106a77f00dc297820f0e553f7e7ef871ea77b16449b353bb891a4dfa9dcc68911b54ede0d682d506520a5a9dac5290b6d431e01b90c6811304fc04453b38af626b29d8c9ad0ade26929d7c27d0502182430c853b03794eb62a5936ca7570acc0b353a99f9a179a09bc13702354e9e07082be9e13084478453a5a59e2baa9cec15127394e8e2c8820921013eb62948591040a3eb4002872aa743200c9b6539f8b1a1caa7d6d1391f5a07da9bec20326f94db62c9936ca73b048c7e5539b806e14bc128c20f09ea16441288ed2a19b049401880f3014e43329ccc2111fb94016201815d200a0472769c2051da53dd60908f7484a31dd43b491c704a242029cbc7a909ea44e29cac591238e4dae3b585b4a3ef16342f791f69f5308442fd86831f5216ca3cbc7970fed4cae079871f0ea21d343b4872526d5441e7f58135092a47bc9959106a6eb4e0c2db4695886e4c2c883468da6ea143c34686951eb24a429c9c35f09fe06129c8d367271f1f347cf5067891213f4097842120cd4e36281848f028a131a9c5c22112814dce117820526e51d26079871f0242029c3a453898406048c174920b203a4a629c3c4f50b6913660a8848d09b14e1624690b70e3d4e0e9c082629f1b3e7c3448f8ca7033de43bd537f82464aca9bec35702460ba412f810d0ef14dde0979376a6f71ad45705379815604d40695377884242929bac13b0a1e40929b9d1291f5a39329b8c52f041e16c291cc8152472481a9b6c22f0bb94da61a18368a6cb08240c685911e1a1dac76d53618272059a99fc135267d409626484cd086a40929adc50126ab0d6c0c2534180b200f47c452df87b24b7a99bc3e10b8940ce0319032a42f108490b90c4a647122c2448c24a62b43147ef908ea59314b40c69178a253063489452c18b820f8426252b7891a1e3a89dc4890b2644ea94cc48d02a2042a945c28304fe046a941c6a3027a125492fc50d0991435624f90d4a477006c01381b68b8f0f6c2e352098c0618442a051d580c63afa8e0c699240146e6136826f05b607aa818c3ed20612c362a585f10d6a2c328cdc6350a8146461fc918d878e102a8bcc037237141460959050a29700cc92f4747858e1d1a84fc037213d44460909110a24304948905083806a420a835c20520d541be102906e9d970804765511d846644728a0c203258144f61f791d4a2170fb494550df806e437a881c125227916a61e985a8903b17bc40e50cb824a4b221e8c01107a142862839282a0af08148e04a77805a452a2b4c56914ed40fe1699208a00f00dc8654fe3840a401a7dfc03520ad3eae1f5923a9eff0fd494c4f61892e442a7a7c405207d1cae39583889dab18e47bf4eb787b61712735c6a3264539a62c981fa936f26d44be86e5136d39961d6904c9cbf08cc0aa911c97bb1ad426e4bd7868209225e7c77524292f1e2f785dc977b1fb42da4ba5891213625c7c4fb245d2dce17685e684f709ec13b90a896d33d3c2f04b5f8f420e22598c5171d6d250602392b684f310848d54095812a4b0c598808d1e22023c027802b00822ef45af837504f609e438887391281250e02280909283047c13d8275079303cc05f409587922cc40278095171e25045e781ff04f609dc13c82750436085c10f8ba516e62f7401786890b2207ec3b887730e2a1e541ba830f177a047c831494192823c545af494187922cc40168095171e07fc13d827704f209d410d8ba5043e2f7409680f3242a434405f43c9812a2e3c0ff827704f209d491a821b042e2f745d28b73242a14ac3b887730eca1e540d28033006e2d7c5de8f1520c62f3c08f8689061d025604a804f1662013411681ff1cbe1dd439a8ecf178e0934049824504ea00e41f983bd074e01fc4a0808105ae06b498a409583fe397c3ba87350ee209ec13c880b012a0f2438a409583fe397c3ba8735045a025440583ef17ae05240ff8e5f0ee61e54116824d012609144a19279166200b40a68b5f23d62da24a1c1ff04ee09d408f894306362e941ab830a9cbf09dc13c919a9caf14349184e4d841e450270bc48f1da9377e09791909b37089c0464d458b32179262dc05723192ec61fa92b081f7152c3f540f181f603c41e38c5a975b04847d545e987e60e9207dc5e901f6366c0788c5b00722ec45d6927726864cdc0b2891299bf08a478845e981f603c462d9279268239349ab909d028d03ee0788c5b078e03ec66f80f118b63efc2318e5700ae0fac96181ff0276397c2f48e6924ee3994244840b07ee39ac2c685eb23b64d9c9a087ed1c9a16c42928f608bd303c462d85e901f6337c02b83eb1f7e03c462d92351c2e04d46a292c303fe08946ef81db10160634019872f0ec63b6c0d08e4d0a4a3f1a7dfc0f124f2316a1e2c3fb07c503ee0788c5b24f203c462d83f91f3a00e402c8bad17623f4407d83ab22da399408f813b026a397c6a29191078a39327d9c7650ee13e86296892c9e1f12ec1f14ef9809e44325d7c48909652eae286840c8f970f8c28ac37d1f650e361d9935481e303c41c692ab1cad0e3628a87210f5a) (ReplayFast.packedGroup 6 0x351283bc28105060dec83b53e382764f8a84ac1412129401624d9004a9530164a54482385ea208c40454c58d0a2afaa61c227012153060539120a97f126c09c928aa7c71254945505181a60b5c06c43cb9d8a082c1e590508aaf04c49f1444f8a3a155a057c44f015d1bd6342835b0de94566a228f05000245643f6543983de4b3c29f81ba81130104044543785d242da7dac48f086e02b470b869d1f6942de24690b7253150ae10d8f109e6f081c49c49e7850e031c3a087692871279620d922293c7278c4f385d313c91066a1b8386815f02bc20c47f986b61a0ca1586f50ff21fca226c3db0a06113479b54bd8eea465a960c50f0d2e4b048f685c0a9771a5c2e4534980a24d22a44c1510e3e1234a444797825a0a1c10986830f2d52e6401910aa96f081ca5b4137815604daa5bc2e9293552d624581251ff952ce01794b183ba456a851c0511cca428c78354358d0250d2898d193092a04ec89854af843604e40475099876201440ee909920995136104812d050e1a0c2958797a89a1e5c2db4f71841201442c683b10a5617ac8268f710b614f8e34484b6a1933bfc3d3873f0a5e084c9f150538c720a7a3fec58d07d217743fd87fd0ede1ec4864919686ab0d5482954ad8786102aa55c54b25a952a61bc803f1f114dfe24583d126fd529e01c94a5878e4d0aa51c5190b46180c29e49a58ab62692a50c7530fc54b562c992d5225143a61ed90e8a93f00fc1e19342910b002482648819102066c44240bf806604b414380bea93b08ac894549b831a39a2a4cc2870349022610d8088894f08248e34385894e0e12a45c0372915525e89d87a096bf14a45af54958bd63e32a49c7fb0ffa1e8c3d8838900024132a27c20b289d041e80e8106a923086c136548f828e14140b3548d83fe5112a45c209288918363068540a3370dfc1ef85c52336170aa44c74b0fb6136aa43c3ed270903ee29680faa90b0f4c26d5183806e460c8945483a5d60212a40c5c50b92166c2a0525da18e14b492e5419878e5062876c0e121d93d4e1e38e568f971a3c34e85bd0f951db63038f5286cb08741b246a18eda431a09ec69b02791a4e34986a0942f284450b86d314312bbe30285a295d7142c9a74a758ad22bbc575856f14e951fe083810b001a0f4c0fd547d809e43faa3dd1cb023551e619480d6a8ef015c86f4589832e162220cc4290831078e2478f5c83c3078c0f082be905705344159228a8eb0eec9495227886e489a79ec4371e7951ce2968df8a8e31f6481845e980be0ef42f4424b854e092aa37c3c728db143420743cb85d20f2aa16c3f50a0a50b2125c2a504950f2e1e583cd1fd951ae3428faea8d314149a754678a0e3d72a32c685096d518e1f7908aa8c30534914545f82e205ec845522f87e212340ab922ea8bb0d142f3436586ca09caa2dc40302ba027aa2cc14923514b761e392dca5cb0ef49725457878e49daa2ac14d289d514e289840ca8a313e4207540f84fa503aa27c2e9242a0034083544d8d060d6c188544b81c2040aa24c6b11ffe1b6436f8996a88f12841f154458b1a14a42f5872a8edb1db4894544387760e9aa15c6832855510629793eaa87f0fbc3c753278eea1da42979326a87b1a04a15543b8f0a06f2a1cc18d034950de3d3873f018d41fe83f90c4a86b16342f685aea86716342f585aea8630f1c23f508b809e422a011c5f70bd6382200cc02300320362a17c3d9081550b624784eea64f4e8c99391c6a78f14bc9e38efea85717b49e7539f8bda4e7aa14c529273d509e8899292a84b16342f59038a84716449f554218a5e16d2993c1d7264d507e1eb840ca83b13147acc4351eb1506e28892409ffb1a047fe413d892a04f4264541980764d0a5d7c4fd175d0436174810ca4c7050c26652278286498a782c58d0bd63c123f2c4210912489a18bc33f062e1f9207fc05100e5011e02380fea56f0f9c95b541783be456a0c4c35f0311061e27f835f030d3e662fd8f98943715ec50d541583a6156aa09c4950239504631a8542a81f0b4c15f540d8a5a45e2841c48b2105502e03283ff074e481c0e99238a813133420d91aaa80f19ec7e1520b85d2482aa02c00d20c949660188f0703be496290ed401243a423aa01cf8b0b6d50062458421025212c29ffce250a9638ca817c591040a40ba9fec211085b122c21644f18ca2193427853fb84221a242db53f9845e4fde2c993f5831a41929f9c689025612ca123c6fd048d4fc61a0836a890b192c24253ef83ba471a9f1c03101e60a1c09693e31de93f0609180f3050e3f029f6c08721fd4fae1c493e99e2e16d29f3c58d269905fe0a8817e9ec3048c7b053e5a34a1c8a9f1c00d017d3d869ce87570e963d827ecc1511fb21c7a9f0c12d018105fe091817ea7bf16341f4878ea2f700c407990c5084204bc8bd51f7a18a3ca4866442d8d1247da056c42d01594f562fd850127a94bd609592f4a46f4314210812f246e1e9a9eec67505e14f6e0a8848d09b54f666c493d782463d861749298815b02b47b053d586be1a0437b53d38e461e8c93945238322148a7e1c5911f853ea6117937c941f0ba40918a0e86b30d647d453d186be1ad437a53cf8b1a16ca9e6c357045e080c12f5133826a44ca9dfc58d0bde4efa3f5c3e90fd5094612887a8a79706349e14f019e024e8a7d6c5f91f59)) (q (ReplayFast.packedGroup 6 0xfcc1d1844525990ff621584390d7641cc0348517217e42ac24c83fca1334e4c0785069805e426280ac2331d850efe1df8f649dfb015c35e84011dbb179c2f0822b0a8e4362764c3ef1d8e1e3c005910c9cc71414a2d81469cc317f44bb4e598a160a62728c37727bd391e1dd92949bb300040028ec899b305344fb4c55805e076403a4b9d87121f4c2594983a9ca076410083ab2376471a2d9c58d20d204020d0c20f03410a662d982991cb24c9c0ff89831cc23c6c6ec81db031a2e74205840d075613e45cf8e630b32473c723935f078643847288c55090e4b6401787231f4a1d8c77e90e4973f17cc76e4b9d8b6609341fc83f719b2091473182330be625324c1d32703fe16cc5cf8b9d1306391c80a8fc7293e149466c935f1ca246741fb8e6302023dec759519d9306391ca569015a33a03c462a901507560ec472883f325d140562d98c5503be260c7239327049a0f0480a504b8a9608bc82550159e26405449449839306535c62a498393060eb42318e50930753e42d985f9130553e6a6b83c718a9535e82b85b2a6af0f0420753278b6609349618f1918aa07a4a6b8dd8a5cb07a4498519d8b6617f4365824d06de40428aac5e116d2400a894c35f01e1449e1ed85c09c23144c9554d3f875e439a2d9ce1106c70a6472c83631cc216cc723912708160fe41f98cd91ca248d48b58c5500820ebc8b98d3ea24f0a6472c85b31c8e0d8c73083ab23ea48d48b5821f1bb2315400a802b0082023c69f811f08424314079917308321ea43d387ab19b21dd439f80871d7e4844060822b1cc6001c894819700ed16ce1b190c31cc10d8e1b191f51bb10d8e1b18e47078216ca76bc0771dae4fba2d9c20906c6391c9af8e5108163b341fc8e6322aa33621b1c5b306c624761d592a486c70d8c62a919119b200e401b852f041216440c68eff27861cac3d081d70f5a4b9472883678ad63eaa1b1c0370b6608245cf8b9d123a3c0477f822b0f524c9c8ce836706c633641fc80a31d7e03a4893519d8466144c7318d9587ee103248ec3ab075e547c20545b381e21644104891d19b2464462a82991cb21a048ce8d95024a122c2d98ffca33b00bc14c8e590d0214048ce93051a7e04bc07984b70faa1f4427a87250e7a50f42da80c1018e398c003819b1d9a0eac03b491d8412164414c8e5901e21a04280891d1b2a46749828d3f025e12dc2d9c7d509ea17dc2d9519d88360a6472c93051a7e10849128e46923b024c72c80f10d0216943558105029a059448e42999e2a0a6280bc3f123390a669a98cd91a7e0a646ca87cb1c8e405c1fb83f31cc63944a7a90b180ae1cc43d88e64a02f0a646ca901725613fd67fa8732a02f0eac1e3914918a91f2e1e093568d1b0ecc80b4299a55a394414c8e4707820e448168c551bb253e41fb94b31cc50a662869291083610dc69f829907f2336401a92ad1ca204ec93c8c55075e03cc8589100853310d42868495173e2e74a9083e3004a006c1bf813b0d1a0244264811b0f960a62a90c4371a7e00d42148435255a39445cf8b9d1f9a43c47318e61075a428ca228c5503fe4b0aa8fc3f31ca10e16294858d06ea3de43d187b9070a50caa8ed51d1d0e17f470f551d8bf217dc7115049a5c64124a78c5eb0a9616341f485dca0ab41540dd4b1395ca090a56ed51d15ba2c4ca78551d8daa1b743678ae296271bbc36c86e516251b5e36686d715b14fc613482db27e1474611691d11015546e0979164aa330f044f2551780ae455a1d3c37b0276125428680af07c61abc31b851d074d2a86034844e933313fc35a891515422662883c437220d545609d821f1285544e0539102aa23149494347e582661f92265d287128616fc26550e5a50e170420d90e49d8308c412f43c589360dec1e241fd9d8207f2150c2270541543e00a8069217e0e4a3dec1390f79543609f8f1eaa1716342f79398aa1317bc98855078bde3c22a82c15d09e5540e1e08eccaa03089c34c9202a9ff00e46cd54fd840a08b483a93811f3153ee283934ea9f30f0495854f782724bc228fc793061507460e8851f0ab153d60a691a8a7f308049fc428f858e02f414754f38a723f1a071c0e101c6027aa78c6cd12f553bea248998a9db0eb462d4af187f240aa572c0a1069a027a272c4e509be0f8a284c6972405105e5728a4309a62bc20c4c4010a11039e28081888163105c07380b0a3fb010c8fe53358a1e4cd29a9c50d24e93fb602793528eef1d4c3bb8feca9d701941ff83a6a9d31d2c08454e583b25392140c2af054607b414054e78f5a3eaaa72c04f1d964932a71c1dd29c50a06140827d008608940db4b19806200d458c54d38b3247faa64c2af05465324a69821903d9538e0ed8b1ea9a70a0413e853903793e9e15782a30502534a76ecedd045e3e9c12e54e181e623d2a6ec22f29b9537e3648708a3a3474412c54dd845a2d2aa6dc3571075536602b9086a9af0764100891ea9ab0d5c50754d384fa07b40db49e18272472a4decec1274505c60b8817502da28420b8c9e102e226f2a68c95312c20bfc4bd54cfa3a23c22a66c045044a532284ac4412129532e1e984b49f130de40228f88a82709fc1419412a93306340199498a517086c0a351cb855a0ac413f8283022a472c94554c9850209f429c81bea98f082c9bf43978a7a0e5a6a2c23b080a) (ReplayFast.packedGroup 6 0x47d42bf89af130e24d42b98567134226a41b98517039a0ed42ac4987935e15d42c089b28aff15d44d989870afe26ba2bac04122d647d46cb89871b1a26bc2ba89a09b2f47d4020916b1b2e24d44d78dd1135236342af89a09ba30b8c0e683c703d5365e6c689a10aee26ba6c6d12306e534e609f90d699a3448c7434c4d85660a940f24b9b8ec23b6a5ccc22901192e5e24483ef009e41c25cac04f071b00c41c649fb8b2627ea4c1c02f130527ee2f9904a8fe3129c3b58ed28f330de48d791248cbf1fc408044198eee1f5a1dec49b23d244cc0af94f7238500ee01d94fb1c750b2e17489fa80ff179c2f081d30ab100ee1658e2d00764d2c668403b859638b41f9865f1c6a0dec03f8d3907de1064626803b00be0ef41d2844509fa05545d287db0fc61d2c39b882b1b1a02ac0148ecd003d10661f7865f1c6a12245cc8b95009e13f40aa90410e5e1ccc7d2874b0eb61f7420c8d8d024a44845d790a5001e02a431281810f71106603f8d3908321e623dfc04922c20e4a3ccd1231c45197e87082cb80fe34e41658e4100820f9c1bb808b260a543408f8d8d01e2164ca1b4361891239449c7433b87b2365a165c07f1a724c14a868d8d01e24f5c891874d1d9a1e941e383ab1c46313401883890a4a3c1c9398e3f0f7e37420c0c65f02a24a6426d8181030a0cec17c82cb06c21e7c2ca879893cf126c7ae41a7878249da03fce171c461f2c1e092771c6a488c71d841b00fe544c6c6407f9c2e388c3e58e35078249dc71d84fd1e261494911841b20c6047c78881ff008a2e5c5cd813901e23ddc6e88033050e279c07780f3189a527c03f808519a201340eb81a7222a1d827bbcf1b1c7e155c34485912041279e0ff803313cd3dbe104905c9c2f3dbc62683b31ede313470b8cd11eee45246c64f779ede10646264e179c2e4d4c71a4f6f9ede38ec70b8e35078e2ec27b7cf6f023e49e27b7ce171c6a3dbc95f8d8c9edf029c2468f6f1eee04227b7c74f0e66385c71a846302a238b41e38f530a1a3344204809d07ee3dba7bbcf77029240dc6684e17a27e456471d84631c2e377a8b2c3b31bbd4566a2b913f989a44061d9917aa1c34ab47164e17875a38b221ac4351c2d436602b91dea1af089c9a84fb7a7a6493220ccfb71c7e3c6c20c81dd1ba13ede1d98f0708321e9c0ee8f031ba2010c8c98e3525e604d409c8d3901e2377c8b984211c7633442ab84030936057480284f91f6d106620c8dd11e36010ca7b8e3f011a464c0788f070a5207fc71a87a90d1213d489f4419a60a34e401883b30832023c0ff90d7253e4f2c71f50d783fe03c4143925c883300c408f813b027238d40788421050e03cc20c509f85aa4ce284cc27d05aa0afa82fc34302d52ae60d6932c86130c241808ab8a08f03cc9f046c78e021b1a55dc6d90dba2a3217bc2f7060e0c0c55d43b981e64402041c03f0772017c041502d83be076c6174add8d622b7236bc6d90dad3ba602594c89ccf0eb48ac4e5386f2466a724c377256d1d260168748903b0fc440e4e1384024c1a315c0ab208d0a3e315828e815f12740574ddba952527a6cbc37921ad315e1f491da8c6f0f8431b47b58b26469c9a443fda692152ca5c87b480e7365c1dd8e5300e60ff4709919118ae392473394b323ea376a724c07307fa384c90880151b2e0f0472483ab00e60ff4709919118ae47d40468ddb03fe39860ee92c89cb7417c1c44d979dca01ca6a0c031282d336e33783e292170b840ef890a87fb0ff4126851301e20dbc93e8e6097430f0481643fda4ea01ce66d807307560f041e383bb1c92315c729803107d62e8470981df18b644f476f8a9d1cce0a64390814d07ee141c1fe4ba199b601cc1e38c570782392401883ab23ea376c0ee913d13eb53ec14c497f8a264902039ccdb00e6394c93b829913ea315c93c811f12fe396c95f850d1e2a365c2048d41014e0fdc76182331ccd25fe66d80731ca627d462b9279023e49dc14c8057174235047748e1302aa13f4966844523524594397873301de3e943ad808526ee4e4c72480f11e26144c9208b3112fd3ba693b8299091227d462b92c303fe0fac1bb8ecd23ea399c6ed8ba384664fda5d0ccdb00e6394c4fa8c5724f2047c93b829900ae0fac84e93051c92365c0b284fd1742384c76691f51cce427c6ed4ba182aa20b448a87550a2642624fac05724ee0a6488687310f6227d47248ecd1cca399a4fad2770532448c6a087cb1cb6015c079951a93072034774898287fb13bc24d8d9680e701cc14c817b8a0e4aaa039c46318ae336c86c8e1307fa392402790e1221a1cc4392919d00e6396c966844508fe03bc346407399b6118c62b804f07e6438488687310e4a1cbc3a58155099e0ff4724803117462e841d38d9702ca1c7c6a08141076601cc4fa817b1481467686c8e1308c6315c1fe8e490836439602790b2a1c30fbc2318c5721b2384c02783f309f214342898e5b01e21aac1b78489259a05548d1910d088a1d5439983a525de061c9c987dd003a00546a080ef023e136c06986b108da2b7286cc46318ae0ff4724803123ea49dc6ed829903ba0ecc89e43fd97462e84789922307fa0a647668e6721b210e42a3851721c2384c8fa853ca1c30fbc2318c5720c21cd440185f326d943665d08ba31e26488c1fe82990f96396c2318c57009e)))) (q (q (q (ReplayFast.packedGroup 6 0x30d2067c1db03ba3112054c0411e2a022c08f80cf011202a434186890296099c11a82c1011a07fc174818d242a1dc43d2814f07ea2bac2058e9107560ed413d414f85d2063490a87710f4a053c74583f308164d7c1d5823e858347d46fe8ded19722bac9af8df71bc612341f78375256508d6133814b0112033c05486890d06010478a808d03fe022c08f91f506ee08d4575859105d20b046fb83e7216d0d8e1e392a485830ba40a7818d19ea48540a683eb00ae1dc43ba810b0f4a1cd475091471d9a31cc1d583c3047f3bfc73b4235846a0fd411f427b9dfe39f2133c14b0112033c05486890d06010478a808d03fe47d41fc823f881a141c28982359d4637f40a7c2e927ae063480e92148297022406780a90d121a0c0208f15260a02340ff91f51b6a35dc5758daf0296070c653414b831a0fbc0aa945307ee0fcc6d982671b4d02a6020916b1e2a4c14046808b023e033c04491f506c602a46d8868528a636fa054c04122d63c54982808b023e033c044808d23ea0d8c1e684d90aea02a48098e9e8217164c8b440a9831a0ba40ff868509161a1c33f80a902161d443a687750f62526c0fa81fb0456162c20583ab029616547d585470bca3ac45758eaa82971034051828d1d7e03a427081671d5608fc75640a985d207fc0a4814d0296053c2ca91910146027c7a7822b047208d403081f5081610343b8877307561ec43a792e104f602a42898be317ca2f846418eb1057e4b5c160854f0aa23b622caccfd15d634122bac40b20260eec74944d9a3ea37e46ff868515d6381a1e6c089008245ac78a93050116047c067808d03fe47d41b193d70e9a1e942ba91f5079a37e46f886852556144c70343cda7ae1d2c3ed8ec50f9a1d443ba848d02a20ba40c6949b03ea07ec1e685950b2e1884342868709fa429426c84db0c92104435c9453104a2f7c40046219d1a3a9430fc3bb1d9915d62ba8df92246401c73c45758d0a514c703900719a10d8e0ff83f307f20fd41fb8363001a06346bd8e05197a37c480a8dfe86c70fe41fa85750c3e0d8c0a68cfc8c3f36dc0aa8caa8aeb0fcc1fc83f707ca15d46d58dbd1956099e2c982668aeb0fe41fa83f705d20d8c74f8dff1d5633f482c901d20b90d8e17483f907ee0f949eb87510e9e3b143a587750e661f343ed8e691d4a340ca3590a509fa451c758841b09b2320422280fd0a2650c20e1c3f928a50226020916b011201cc067808d03fe4c1478a81c31b26448c34080f11b1e17542898d91081a399c1fb8d98838715d4020916b011201cc067808d03fe4c1478a91f522460dcc30f86210d0203c4575836302a213f428981c3148918868fa8e451bae393c0c68e67075a39749e18ecd03ba0f1c629461f808245ac8fa912306e615d404493052556141c9a5836302ca054448b45d587e647c22bfc233209115d6020916b011201cc8fa85290a56448c6e9452185520ad41b644d38c2e18442504339805e4fba0e1c40d269e070a167c0372881064e01381930c2e18442909446859b15ac542428d87f23f9c75f40dd86f60372144c233147228d42e98a3684cf08cca6c41ef83de099c5418561150d099e2bd856f15fd07be2c085670ae62a020e1c3f902c903761f983e2819f4c14020808d1e2a02248b591f5049a02cc2ba86ab1e4e1b2c06780dd04ce1ab433381c3108626b44d886690e060fd41fc899512d2059448c84d3265a0a6417a895a8387093435586cb04ce1ab40ff81c304ca07ba133c6350c5a0a244b5899f0586099a0f7c6110cce07bc146837b07e619a2146c6ab0d963c9479d82cd0abe259c4a5828d13550b364b2894913460a36404879b0cc907be84f88370cd20fdc1f981ef1e4a25642af895683870d4c355824d04e2070c14486ad0c220a34381932d081a248c1fb866b0ad62562146c84512ba19a499c82a7054a3bba144c62d0c7225720e1c6ab0d960b0c0e186ad0c6a18b44b5899f04cf202417a879d0519070e161822b0d561b2c0e1880905ea1e7c0398787051a0a240c691970b223c2c5de41c38c22249441c866907ee19ac2b5896681bb033c1a98f15011201048b586ab0d964c1479391f5049a02cc1338271059a070c06e85811249070e0598f27059a0d4c0e185811245070e32986ab0c721ab433381c2859b1aac3658969108603744ad863926721ab415382a51dde19a206ec2cd01b9099e06782cd1e2a0224020916b0d561b2c9828f2723ea0934059909f04ce25a406e895a84cf47d4044909f019e0b3478a804122d61aac36593051e4e093405985731e4a25944ab80dd8c42208a067cf15011201048b5808d23ea033c135897701ba25e42b98f2512e503764bb86ab0e0610341fb83f31e4a07bc4b9855f12e9033e78a8089008245ac35591f501ba033c16082cf058a4ce44ae870512a50376355892712621c1449985731e4a24b2067cf15011201048b580cf12ee09c406e858112f1070e289870c81bb25dc35586f90e0610347dc83f707e6184475d856b12e9033e78a8089008245ac35586cb260a3c9c04686fd04ce1c1c382934f081a0fdc1fc8165019e26b448d89b5129e265c2ea84d319fe05346dc40cf819e16044a640cf819e16044b440cf83864d3c982840d07f2059413b83390b02265448c89b10c8a209c40980dd0c3e240c067898a8aeb15d44d9804122d6) (ReplayFast.packedGroup 6 0x2c7c30482fd0a5a2dfc1e08ae70f16144c4bf92ab172252cc5c142fd92da2e34a7182af032a0a8c0f2827d14c209fc533896b032a089c5bc82e915360bf45b2813513fd25b6a718b1f005e129c3b487a91e0e10bc5bf496b832a186430482af0546079c4b58b8d0a7a14ac96194e3041229624b5d2c329c62c7c7888b7f031a0a8c0ca82af03ce186430482ad04fe0e0429683b30a82299c8bc85c303e216641218a5a8f6b0ddc1f487b492d308cca554967a3ea2dc24b2c2430145257e35a84ff14950a365c68b9107f2186430a82af055a010c97b82430b4648e40458b7901460a345c1811f090e044c1bb83e925662d924aec3bb29d5254e5c8854b1705253ea6e8b9104662cea4a5c23107e24bea4a4c6cd0da22ac249ac7ed1e16384a492ced31ef6202a48dc52b1259240e1da8f12907313d47694837845a3b4c9c0825c904f1dec3b79080904b24cc49785611259208e1d6872a90270f1c958480986ee0fac86c4183876a060a400c95f05ea25b23d9c22d137a20323ccc5350f311e7e2f286c28f3b3adc206479b80ba02023c3c3c7010104de24d81368e2f52041b94711868a0bb237fc3450dfe0dc2386c0571cc9192620186488e0f3b1c39c4703824a3362362c59129f91ade092812f1a1d1ace73c852b1bc51a1e35a8a308cff055c90e4665857640ca324c063013d19164ff8a050ae6280a310ca230aee28722cbc22d26f9033616b80cc8b2b0494650457b8c96193438445698ad2402403945698d0a1a0c73c4483890629d42b4856d0b0a2a1a2a8c5510af628042b38a028af7160450f4551940a288c2b58a20895b15ac4d3448394ea15a458585711519045608a8162819b033408143d58a4a120c1ea44ab8956158c2be8579151112ae255856d0ae22a12255ca810b0a2c0208ad47b0229120e2bd857310f10f5643d88e70aee2362166c1ef1d722c141668b0083ab12b425588ba8397315c62e41c78396071a0c0c3ab13c903d6277872080b7016c1e380f5187d016e02d946d1c1d03d602d85511c1d016e0c0805b24ee0a6202dc595187e49e402d8e0b2446106c08f80f519860754a8b8e0c80b703d40ea8e0d00b634ac0f9c3ad1bbd016e07a81d51c1a330c0aa85970e6602741bb83ef09120f542ca8c3f24f2047c961803909fa133c98292dd1eca03f46bf801d00b6120c20d84b10f9a3b140f990ca8907035c16a81ad265a3cbc241860708a9165e2ca8c3f24f2047c961803901ea330c0aa84fd07de3c0c3ee9377214a2e94695841b088a4b747b280fd0906007455c80d68b2b03d4661815509fa133c77c87330eb64bbc695930502ca244c89181d50b2a382a0c0c181078e30fa07ac3f916fa03d47058ddb187e060420540f596fa2de407a83ab030638341d78c3f00724d0a0c1cecd281503d6a7d829916fa2de46ef8d2b008202340c1934b268648c47068c3f0a2603d40784595875e38322bac12f22ad153e3408fae8a9b141c2774549875e50b20ead2ad1c1e330c0bd82990a92111430f81d48a93111c2a641d585320eec1f983a3074a017c0ea8c3f1df21cc485f87b11e2615222a6c463187d152670583b30a9d111e02792cc830306041dd8e0c830306041e08e0a83030eac0c0443b8e6e3be220fc1dd07664b2220ec15528c50d7602b83ad21b5060e1e38c3f077638341e08e0b07f210ec7078ddf1a56010404680f528a603c207ac0311bbe34ac78f811f231e107420f93051afe054424484fd07ce03d426d85750fb503d61f38b7b16ee1acc35b85750eae1ebc1cf92130a9a152422388010e2e0d7407a81828aeb0dd43d1906d200e01cc1128dc2830300c41ba8b7b16ee45ec69593051e3e35fc08f848b29f60a642a784fd07ce05448c787af0f66107c20e8fa50e961ee43ad87dd0966061426d86d303011546036946905324ab421d8e0c8a9f0a642a78e0d07764ab4707917b1a564c149a58d7f02ca0544489454f80da4d241f3843b1c2a0e7c70783f70a8e153c8bd84fd09121f0469593051afe054472484db0b161ac42f0454f80621c843d090a71dbd14261f592691dfa11141f0909089ab07fc2d4811f011d10ee61f843b09aa01ca21dc43b044a370c28481ff067214b43e58e0a8a131da439492d888770ec421d93490a12166470a443ba3de34ac3db8087076210ea284c3e7099e4d241cf8e150a8e0fdc28492030bc22da490044d5987e0ec41f383770b22153c7058f070f423b1c3d693671c921e3c9098e0f1afe13548d491771985153e2c883b107ce01441bb87cb1c1e12243c78721224643fc69543fd8be20ff226cc599047a08ec6a28f390146179c06585c0879b015c1f58edc8583055480b41c7838e00a213dc66f0d8109c61ba913a84cf101477b4089811201cc8b58045189e0104604821f011e00541fc840d08160eac73182991bbe4d4c6294089a3ea0fe405b8c2f189e0824297808918a201949039211045631648c183ab081502de1fc83c1081502261bb82670f521e843d387690eea1d6c04491f507f230246178033031a082429793a3094e069411581d71d7e028c138840d002a01340a4835309f2022c388811f016e060a133d1f5200e30ba11fc697099905a6281848f08a24a4c7ae928900ce05a211ac6c506a205940b5900301ca046a0a7c4c1064e1aaa0a5c02f00e1033e0678dc903be)) (q (ReplayFast.packedGroup 6 0xfdc5f1c1d31e7217825f0d2211f7d2f7e24c92b4979f38841168ce8979b077c89e4bbd856615645b44ab981ae2ae49964ba587de12248384b9da4463c4c20d8525280612d25c8c02d08420ecc90c496b85c225aa37cc6670c5a1be43534b67817a2d9a5c6c62f0a752e2624d84032a091eee94b87ba97070d0c1a080a286430c847a14b7d8e0a25ca413c591104d2dee2df902896f3130c2a24b77835a4aea5bac2db04d60da25b8c48f09912dbe88983a896d718c44b94b67858e4cea4b6c4df12d92d96410936883a717840e985e696c3086c96141d183a215641bf802896ab4c5c26d4b3b8a02519258fc3c124612c66830823107e2453a214c53721e210a48ec4b0b806e471a2e3c5410b8d2c1673383ad1a2e4e5c6c544858ca212120b4d29502d125ae0e4896a96033b1c2c6878f00163baa07dc1db01f52bfe29d82cc95fb194432783a295f740d43464ae795f62bf43728ada95870aa4152816a957351e40694ab1827e4bc254dc2511dfd2a2654085c4950f164410485b0950b0eb4817489f88ea227a540c6910d3e145253dc3d30b5d29de244868121f9209e413825c94eb00c48e24a73989a406a14dc6390535268610089a094cf0764017872c94c3029c2458421218a1e843d38ec50e7e3c0c7f04a5b8272086c4a14a598b8a170c33d8525173928e627f922e946b14b48e347a588420dd425887cd0fa21e3c3d2858b216a3efa518cfa50f7247ec25949f5891250fa3c8ca311bae27d46179191246a4b0ca2b83c708c632cc03981ff05323b349528dd507d616442448ddd01e20ddc3c884f5287927d60548d1b1462375c0168a3500e6430c10f8dd3011e108408f8a3913e928d64fa80a91a3628c46eb8a3522ca374a51cc3b3231d28d65188dd71e22418c0d383c103fe047c14c8f131d9a4a942928ddd01e217b45114a31a6a632cc51a8d730152346c5188c2f246a118c0398dd50b220ddc1f59457270a0a6251ac13b092a464c00b910524bd28c69a98cb302424524053865507562ec414c4a238d02500c2a74a21a77a1f3250fc2330412454a50ec18d23790e3e20d838e940b083c02d4997841e07644cb4a0387ea0f8a500c32306d91956921865493ff53a439749e587ea125c1f1482d905a1f324e5c1df124126f61e0900a936717cc0ef92f893572b940b349a38be6268a4d4c22d1f59268e2a589a1845e4b523fec54b045e1ff2396c04f249a1cb4775499b8912421434084fb23ca1fca4cbc5ef25f126562c8820b1fb9262e788928b20c5261e0b383510bc625d62f3851d0ab113661fb92750476481c26c497385be1e2a4b6c345200525ae1a693a68517189c182828a884f104405e84268e8b126427642d98c664cba14ec63305b20a72076c0ed24ad112e135931281ef037c20880bd08961d1407b4967a1d240aa4a9c27b1e92171221fd0f90a72430421f84c3221d253e20d95108f87051494f45898b260fa43e1453d843e42e21cbc53d07f20fd44a78031072e0a34035803d0c32182415782a3076647d42a081eb0b122f4c4b38b4703ba44f229ec40b0c320abc1dd8559051a01ac01e8609054647d4206854103d614f24a7c03d00d61864304894f23ea15024a7c2a3055e0a3401e894f23ea07aa4a7c28d072e2cb401e85898c320abc10f85d521721564206840b0a7b11d41664397851a01ac01e86190c120abc15185a523ea150c0f5853d163617542ac8b27059a0eb4803839708ea1e8420687ad07f20fdc58a92e3166514f6146803d01522c6403591f524960ecc1c487a90e320abc15181eb0c3218242d2854304fa17542ac853d059a07bc23a847108f610341fb894f214617aca228b6f0b122b0a4a7c27d16c22dd40ee8a6114f602f44e5453d872e2b9a203c58d07e21f0a17fc20b059f063429785911dfe0b3c77a87a905fe2f3a1cbc60905464a943c5428da8ae0ac401e9191055a05ac13f828328de0f1ca17811d258649e4054928a85130a240aa81511686504c59c4289968a2f340a6941316cd0a0635e8fb880d701ac01e41e588e211ac38741818d6a5222035c2ad056209fc14180451f124d7c86180a923ea3c44045821b030201ac25f83c124ee051c205942f07f205ac08e406b855e0ac4207840d07860fe403541818c3218241cb404ba292060453b403d83ca2dac30c8615055e0ab4158804b163e00f483b828107ea0fe41fb8b8902d62cec5c886c9049215740aa82888503102c02583c7163d012e03681e516d6012c1408b8c80971694036804b03ca2dac02182af054607b49d7404b83ca2dac15782b1009614f477495030c1e3e24146806b07e60ed48a283a308ae101a29ec1e516d653cc5c683c306f24d0476682af055a09045c8860f129e17ac9688953156d07960f2853d12d6183c968496b92d61cbc29e82af0c3215745c181e5032a18244b694a916fe15042968953133525b65c89189167525ae29e8b9103ca25ac0ff876f12da2ceca4e92c492db1dbc29e8b91261a25aa29ec1e505fb0fdc8c641e5832a25ac30c860929c60bf429e85410b7e0f0415782a303ca2c7c4b683f3080e25cc3048619055e0a8c0f28b1f0c2a0ab4158920d0a26141c5aa803b05da0dc408180f315ba274a4b9c60905464ba43c5496d8c32182415782a30ab22e0c24183b10f1629cc4bf895285fb0abc0ca82a303ca) (ReplayFast.packedGroup 6 0x22fc23c8855051e1e243e28461084e231242cc14f0de623a2425c785037d150e3178542907f4cb409f829c8feb0bac37dc1f10d560cbc2a6433186f2379c0ce888685d708dc0f8814f10b620fc43a886705d61bac36f886910d618b433386a485d721d443382eb0f0a2162175c86110ea219c41f823710b607c40a783df06f2006c1be83d7004a0a1443b884b01a2219443486ab0c5a110c35286fb10ba0bac336886b017a0cc436e8d4d1a92343c0ff848b09661f542c887f490cb08dc42d814f0dd2219243bc87508f2219a43ac23710b6053c3778864907f08dc42d814f0a1a218437988648f3f239c47586cd11d11e2e1ef83d70f0f0d04a2e46538036022a11bcdbf046d157623a840a846f006c3c3823704d6023211bc14f03e20de4421878706fe0dec2fb85f11d0a194c2ae836d046e0b7c2ac883f10811e1e0f883792a3a210a2aec3df06fe0f5c1bd86530aba17921eac87d116e15f446d429587aa25aa0dbc37f06f2009c00d83730a760a540db419986fe0dec15382db0ab238d20cbc881032e06644484659915e053c1bd8d931156201c37388a9114a0e6c23088a28adf365c45b43b988d622f2171cbcf046608bc66242c386fe0dec1dc88a883e307c4706814f07be0dfc1bc83d706f6222c17185fd0be22dfc71082c30f160a9c16f86590ab214542f088a90cce1ba447142c386f238340a782e30bfa2dfc44581f106fe0dec2b78d931bb62a0470b87871e760f5416188a68f0f23842b988d48adf38341bc814f05c617f42f88e210ca607c41bf837b0ade0a9c16d85590f0e2382329c3df06fe0f5c1bd8bbc8adf38341b842e383e238341bf837b11be3cec2ac82a705661e2c1ea82c306e222aa0f8c87505c6194c0a7888b10ea0b8c2b785471c1a0f7c1bc83d703e217f42b38b7f178222b446c8b690bca0b6c1b581c910ee06c40f341f1829e222c43a82e30ade151c70688d711ce22ac2b682db116a1e7c0f882af1eb51e7e0a783df06f20f5c2e288e903621b3490481e711d60acc0e4879e91170f7c1eb9251176907c62df88870c6a2a0428a93f10cda222c0f8889a8adf20fc2b788e685c71e2c17182df115615ac4384875829e2a2432587851c461e2c17186591c5a38fc720856b0dd221d42df887c9c8338fc46b88790b7e15c447488b50dd611d44664e3f8abe159443c4a898586194e2b0855f11cd0b0e1a98e0d029e0b0c32942e385c61e2a329c37906fa239c6c988d90bfa376c2df8b7f17022a22161c353029e0df432986ef0de21b646c988d7119a23ac2df864d0cce394c95a82ad0a0e0bb2145c2c30515385605e8d1c97830de41bd8e210a9638625dac37b06fe15541bc8bb51c2a2f02661c0270036330a71dd319036d38d647388df0adf15bc43c4e2d86fe0de41be923b0a8243ba3c5c3df1e661e2c31785c09c470a8c304878a9c2f0f7c1bf83d7201a199c7a34e158a9617c446f4e0f91c6238437288a89c1b006c8b54d939b2623a447386e511551b8e37188cf11a21b844664e0b90d2219437088668dc71b8c47486ed11d91b8e37386e311cd22ce45988b70dce22d26fac88f0dbe225a6edcddb0dba1bbc47748f19bea1b7437488f09beb23ac36988e89bb722c436a88ac9b2f01bc42a4d939b2622bc37088ac9b271bbc37488ec978b1bbc4674a899ca6199c95a487b842203c243bc3df15112136397874b0ede513a25cd401097205d4847483f8ace15ac43d47878b0221da2aec36d054e15621dccf3b10e10b3e0e6855c829f053c1dc82cf00360234045916b26250ee60a7854d043e089c1dc454d803602321dcc03b06ae03c2167c01b011a053c2a6821f044a00ec0f48bc510e1053e3c3884d107e0ee41bc801b07ae47d4046808b06e620ec29481ff043603c4a0f840b1756053c1d593b9059d213641f854d0036320c6c98e070f0e02a40468d6d1076086c079826b1ebe077442647879b260ee42a687869b2720fc8fa92f706de20ea41fc83f1b264bdc0784d93a3ea0d5c01d483f87720de441f478786f20dcc01d81e9178a1e1c43a4bc583be076c61e454d87720de400d92c30a9a03c46cd8221107f0dcc41f87878a52364a2a6d2c324f2153401d931329b5153696181ff24f20ee41ef837f06f2006c1eb837b015247d48b583730f0e099479d93b70bca2f142a68d971be92f166b68d5b1cce35ba3c3c02100361e1a4b5c8d710ea160446c454d850e14b444843b987720f5c8c643b986f20ee4675802107ae027c75f8c67178a0dec73a8bc30a9a3544079882f12d645744198e8903be484401d454d815254346ed803a87730dec1bc8e7518ce0ec41bc8c6706f639d402883b91aa202a401d854d1b4a53d4398872518aa37ac5588ddb81e20dbca6d454d86f202a401d837b1cea0fac02883dd003604d48f491330122052417390410e621c9462a8deb044a41ac74343b986f2319c1bd8e7507d60f741eb802d077203cc390908b02aa15347414dd1840e082c7034dc38b0221126dfc01b011a0c8c0454d979c0e399c7044d938a5a381a6c8c3df043a2a22167cea7059e37f26c7c1df0e5929860938a609b1b1c947f84a61806a29826bfc6350a7535ce10493949a8b07741d98fb69a5716641fb85e6813b08cc04e4cd9a22e3f2a668c2190b89330e98c920e989b0f642064c3f98ee2fe49088c4497cb))) (q (q (ReplayFast.packedGroup 6 0x6dc05e8893207e382c23b885302da21bc57684e7242208d205ec19701ee053c37080bd08ee214a05ec19701ee053c0e2802701a6117c37088c3036e19340a1824d072e01bc1a2819906da3644179861d0c860dfc1bc80df03aa1e0c3c487c90f8a11ac45e8411017a112421284cf0cfa1c440f886030a76235a0ccc197029e009c370819900dd07565b383b8836f053c370806f038a009c069834503320dc20cbc027108903de1eb840a81a723bc37088ea804f009c23a802708da01bc0e2814306f603dc0698989065a230444b9319100e118423c887f11ca231c42b82c5051d03de037802712e6180c2838f20804f01bc5b5814f01ee22cc03782df038a09d437f864b068a0db40a1824d072e364401381b70a86085498c8941032e18bc1908652836f050c0a782370dce0a7445d40f788f611c40a780f70f0a223c373889281ef0a1403782df029e071413a86ff0c960d141b68143049a0e5c6c882f307ba006c01284c501ae03dc45d8851119a02f40db81d50d0221845008277032e150c692819d119106de2fb8d5e81ef189c37388bd10a612a45b380bd0f121f142329281118501be0db814f00de229437388aa80df1d1c0db827d111a227c0db8461114611b445081430706229c98c865910e211e4162884f00de03da13ec7850e8d09de44186e7110d09d647586e711a507160a786b1038a1e7c36a86cf11d90716358814f038a09d4236827701a60b0c44a814306f6118423a8479118a22dc42a8383058e236c98c880710fa0a3c47140d388da09f406942c3829e1b3c13a846d04ee050c1bd889308c211d423c88c3116a214c11b82c72632201c43c88df051f01bc1cd80f684ef22fc36788bc84eb09d436786d1119909d647486db11a1034e32583df07ba006c01284790c66145433c833f062640fc06982d883e309d429685270bfe0a3a0e2c1b703e2053a0dbc2c3036e0dec0e29319100e21f4471856b11d107160db88db028607144688475116e0e0c23688be838b06dc0e288b708f605f442a41c591b6050c1d58383117e18c432e83d4836f053c0db82c308da07140a786e9028608dc17541c5829e1ba41bf837d06f64c64317880708f223c445e887910a6237c2308f310c4a0b2432381c51186226c06f8277066e0be43c687831ec61e14449432d917223741c188c085d711d445a42c3829e0d4c6c9429d8706232211bc8d7070622f20f8c8af0d9e22aa0dbc1b711d21bcc46841b78dd21bac466419b853a4bc416c41438286047c3294143865a08dc0f8814f06fe0de40a1853b0c6a364a0a1c19b065a050c16181b705d608dc0a7837f004e006c1bd81bd1e760cc4372856f0de20dfc1bd8f3b098215342d64331865a0b0c0db82eb029e0cc42608563119d0cc619687f48337066c196c14303e2009c00d832d28760dfc1bc8b8c865b1e140a782c303ae0cc498c8143032a06dc25182eb084e1ba43758893119a235c314828b097e11843c488bd11861f142088422832f009c00d8e3b037d050e0db82eb032e0cb4996814305390cb60cb819b858606dc175823703e2053c6c9814f09820cb431c8f450335065e11b814f032e364c0cb82c3036e0bac0a784c10ac62f1446645638de61bc4473454d8ac2232a0cdc19b11a61b64467419b8de21b7c4774197858606dc17581f1029e1534260862d032e066c37c865d10e61b7c43f433185d606dc26082c3029e3d4443c86f310e5066e32581b706fe0df47118692832f153431682eb036e13041988525058607c40a78379033618545b686a7065e065a0cdc62d0c960dfc1bc837d0d26145437c866d1bea066c6e982f511321b7c44e454d866214942a6862307aa188c45b837f06f63cec2b14623836e0f7423884750989153619886230586053c37586e9036e128c1758893119a118425f88c3117a104421187c70e3a481423c885286630b0c0db82eb03e2053c198837f06f213042a694110b5b232437888d88a9b150c46486f311ad0cc6161814f0662236c37488d6866307c41bc8372858706dc175823703e2053c45582c3115e364c11b814f11561b9c45283d708ea4ac2161c4c1114a1b6c37688b1115a051437c41b785d606dc11b82c30df622ba161c23703e20de41988373114e22ac2af857705850cc642c814f03e20de42b48785046e22ac0f88379004e006ca8e8215198606fa0dbc2eb03e2053c1bc854d0ad206dc1948859066208541af8f2c86630de40a781f1107e0cc437586e906fe0dec2a188cd11ae224c23088c3033621e423a88b51e7616b241fcde70d02378a2d6c39b11bd0cc61bc837b1ce21a0473641b7829e1ba40f881b710b2150c44388d7107e16b41988892836f0de40a781f10ad2009c00d884b036e4152425c0270036216498c884a90b3053c33d82371b25153617586fb0a9a1fd611b87479b26053a2b7c8db0ac2383a2a6c2eb0fea1534213856f06524cb22b7c427112a15bc32e81f10a86236c1bc801b004a18c445f874710aa216455c80bd0a5635323a3c37f06f611ec79d88b70ac7158c471456f912a07c42a188db0c520de443e819b1bc615bc0a784790a0223422b7c37906fa215442c845b0c62110c46280b301be11c42b7874690b321541bc801b004a22fc55c8e148a870dfc1bc8542884f07c41bf8379171a065446d8785112a18a442c88d108da) (ReplayFast.packedGroup 6 0xa7c31f85350729071e0e381e690b313fc9aa474787d6015c3a343d787ce055c174812b00ae0f5a42bc203145d2156a35921f0619214e1af80d280df3bcc03746e18e961dbc370480b844e4c820eac02f03b2202c76581d50e6115ae33e856a83ab0754038483586be14040c24747829a0f5a309c74710150c861908f4d1069110e30986030885213e904884e90a318642a0484f89a61284303854090970eac93b4849a626258229cc2250a71073623d81cd0d51211e8b183e2908b0d7c49348438a263652256d3b10b0212b2420d02d00b515ce498892d0ae624ca41fc05103ba20ee01891b7071120d684c81be90670acc79c8b688a7314e477648318b3a3d6200ccf23003120be58980a0904f13bc3908ff0903f122c9f94807a47a1eba367c59d0d9d148e2cd85228feb0f648ec47018e02342211fc50f047d19e633c8cf88f9327fc8d440c5814e049c06247c7802e44123e2ccbb232230da3cfccb9232230d23c6cf791f4a1a249cc813329951e2e0188d451a4d1e2601694b08f073de47e147479f621cd238ec269042230ba388c0f3005a1072382cd6b246a3052380cd271a4a139469146ff8e420baa37dc59f1eb11b8610186e08df338c478d8dc8850319f414046f381122fca376cc310a56318a375c03322fd1ba601c8d9b0dcf051c04546e5980a4644644442580ae1092371cc25246a36da370c14d05d2048ca3f46df85d2478a36dc52b1bd11b4609a90f8868710041a1467d880219f2367c49907c51b1e73d8dfb05fe3972353c68901e11a4e2b48e7c858b04ac162468ba9ee016a33ec4990b420f8a27bc4f7129e155a33cd19118ed13de3448a7b0bfd0af661494f718b10ade15e82b702c613da1d0c3a1263a176a334c74b0ede51fa333c74b0e3d19661ab80d28ca71a5c2bd92c08963166c258464d8b1200ec1ad805a8c8f059451f4643891e100c1f144f1857a0adc0b184f08c6747b42624631a5a640c221ac69d086918ae351814516e118a616982968c4f164410586228c4b1e4402d46238d12011491183930836149481085568c3b1a241bf45ff8d123e6a230c135015618ac23045e981e610722f2ceb30462533a2d6c22f03ed0e8e1d187928b2b04c459d458986ae44a22b7d117017915ae20092511de20f8a2b1c131175d153609885948a8704c40928c1c8a7711ec250401b80363c3a293c01b1405145600d908c81db006c07643bd80360ef20e3c01b038d099e00d826689cb006c88444cb8036139225fc01b29a512c600d90e288f7006c3344465803647fa230c01b225d113600d8ee287c7006c1f140c9803603220d7c01b035d00a600d80288893083c4134441840e417221fd2bb2905109e863940d0f4215aca73437f8b22081c1bf4425a486434a1eec22d021f0ba4246815721ea1cbc3a5876f07ba043a211d4070991104e117800503ed104621084b087bf28c439743d18b2608bc101914109160f44a0243dd801a07d21ebd08920b10f5617480a7203d0f2e00d90cf04ce044c93c43c98cee0bc21dcc1db20f903ee01b80fa874f1d841d1cf0b03f50e0e3b78e1286ff4daca4c437d8fa21cf406142c58b26122c174877705890dee0178d4486f3081ca4c436b868a1bf490043438d7a2f8a19dcf8308820504822833b0995073630384a082e3073479c416f82e205dc0b9816f137d0cfe31d8412810717a49688fc720f22cc422e8082866f05048f7849501d106de27c840c8357048c0db40e9803602ac0209133022e18ac0b58ac301c203a487981ab01a10cae26781551331031e2c685ef1631030e06380030185035619580d486632b0c876816a865b006c8018cdb05d90c969d9899c86270f044bf42d987e60ed41d2950f07450b3e1dd927a852b077c0ee8dca85170ca416c41d1860a0742134c213140909560a29334848f17e42f58e32846b015c5d241d18c4e0a2c40f868a829f04e4a61414385b62dd40d88f4a804f0a8c1568026819746ac78b9370804f0e5c126837080370c4c0a7941f0036009c41d884302861bbc0658845106211e40b9882e82870c4c0a7801b1076210c36e8848822b199c31690bc8037210c01381d1068a0454333864d0036075c1bf837d0286186c31a862d0529050e0a1802705460e5c126825506d60c9441a41d1822a053c013884910861b541238844822b006c01387051b86210a00dc0271066006c11a82cf1092210442181150e0a0cc208ac027029e1b547a88844803720cc00d878b022a0b6c01386fd06e104561ef837f07ae0dec134832c804b0d0c07081148043413c3d0401b87be006c01083d7004a0dec0e981d10bc1009e4238313004d0cc62b38844859f0dfc1bd82ce865b3cec2f2432185524a3a189c513283d0c260169046832f12440cb416d825605b2183c3e122dd0bae01892848593080c90542c786fa2792144c14905110b161bb85888587533421f429d876227ea044d19101110a3e183830884fb0fcca2141e38a06078a13bc04126f109d61a286c6848f18b45be42378e0225b211ac345048d009e33d8026842b0eec1d341f1805a4caa0eac76521f507161f58efc836f082ca2a41999d8a4bd20cbc613089905b678583ca81ef00b41e440df805e3f02069c1211fb102f6098935a80df08348a54027829e009c37180f7004e01bc0e2814f0042034c1a281970dc2)) (q (ReplayFast.packedGroup 6 0x1bde3f086f68e771dac543444188823ecc1bc44d783b62502149cec709ad01e6016873b00f10066110938b027e0a4c0c880190371256e12681e91f0d25467218d391a8d253e24d83e29293093461a80cf128306341008b9e8e5b077c016872c927709340ef92e4927304fc609466982f223e22e3ceeb27421cd21a4c7250d19045e09d91fd092a087c7c28117220a479c1a482ef08c2180c30885c683f714bc3cb410785d20534334872f23ba0024003810703f524d6297885c924b09c483348f18cee30940a68bfa8a87150c62981231845239610993c691c7238c137485988061b3c0ae87bd200a44dc0514831a30e21aa287c6972976143c2e293370af6131428c88308f8f125409d91930f8e1322426c12d10b120861bd8dfe8d5f123490d43a783ba081c1d346a1840e1a8220cc5910831058e24487b4815f02bc0b146378412082c3c843c588ca19f4281859f1eb24a4215bc123029a21348ee41e381be4344a5b40af8276125405783fb08a2140c1e286af1f2e460431b416387f6114424782b703c623941f1882106a22dbc0b182b9089d23be0258db291db053488c914691d700bc0168d1c91d300bc0168d2091cf00bc0168d2691cb140c97348c185724eaa35dc34708c11066092848b083119de0aa88c08ceb16341198209031a4194005908688c30bbc33a8676876f0edc23086ba91c72c3c7aa46a78d021a9a17dc1a305f642a2470c47b16f23c9494348df876e1aec7898461a0e601a485f40539126014a229c49b08c10ffe1ff806508a6114443548dd843e45ac0478041028d207e2448ec88833207c174820b0831236e7268f7b202d236605380350916049442e8fbf210605d479548d78a520dcc48b48d386de1aac4bd46bf8bde542c11887f70f023c222f2c6890a5e46ac2f287a907a64e1a2f2d2212355073e09884fd11a505862f785e48193100c02c916d02c23f4493c86e904863f6c35f81cf019123560ed852b26e9234e0aa8cd9058123460ed852b006642047d984a6919f1cdca2c42918d061a147184157824e055c053922f29420a42466cff719ad232e78b93fa906f1ad441b40fb875a03ea3f8c52b0fe1232634090928ebf4a9c7df46b9875a4e5a2c7c52906e62c1a058c3a5003e02c2128c03704a10d561ba93f8868b3b147e4433d868a537a02acfd725dd014e1f784fd09123e7c02987cd0b1a3b22029c15509123e7c09887cd0fae3b1c3e08ec90ebe4434029809b09b6163c0c280550d720cf41aa48c7a0861e82462c3e72085230e6698123194523060a88bec84a314bc12891aa8197163406548bf87de22f62fc8529227208b449287ed00124f1245dc12f10fd226e1ba889b20c122e61d689a8916f048492248b586ea226c160470f8e5e026a1a2c70f068a1c22459c5ff1f164fea458c89b1d65135e26b8b00915f14a4496479b8bf21e6a26bc81d09ae405a456c52b197106860ed852b034122ae07980d2838307049bf4449845a1122454c20f03e11e6e295926082e33ce40b8879a914f0fbc2448ba50012002c2c88205045a4192452c52b0a523792451cdef050e3552450c50f244d17762b285dc913f542c3fb87810bf24f3244ec935268d226e39b84068fe3076c3f8489988da11d4911489787e2451a319c6a3043a39ac99b86328e8704942088743219922562f88a149127055477c911710b1224613d86c10ce20f8a447c36f0c9a2b5241bc22f106d22367f4830a91170eac8e7488783b2474241bc593106e384a434d4710ef118c62c982330c62110241bd2d30bbd124e5368abb152107360e683e289230f842498491256a1702400c54b156d19de33b83e2860b25dc182895a8c8b4f7432247fd87b245523a3c1250e8d1e1e24588688deb17cc9d646538a021bd2135c50f0ca5050e13581428ddf081437746518402268a19fc651067d199615786648a4714cc2914785886e498a25cc03509711bc61028836842b0fcc10a46ef8bde1ff236ec37520fd15a636585688ccb0ae4332410b87e2042a22ac6050c221aa215dc2ab057607b2076c0ed08a9074e3c381d28db31b5c672814d1b3d1b5e0aa81511945125e24b8bde8dab3ffca2494ef0de226d232ec7850cba06e2369c9ad13621b344d745738ae61b4c37786dd13691b4e4d686d913610c0e441862101e10bd618182f4816302c401446459e3a4af458845e79566252455a458186a20cb22bbcae70dae2be43698ad686070c0c17d926c8607254418189608ae725dc4bc86d512f90c962b98241864a16042bb899e83a7074c12085e68c43534440082f9060a25421a6c351069a179a17bc6450c42160450d428f85ee2a641478abf05f62b2a441cadd136d0bde1a982f715310cee84a833a91030804585406f8a5a01ba43fc52d10b921f61d990c487bb080c1ee46778cee0bba43cc0f3009e546a43bcc4500b604cc60348759e3a4af4177487380b60a1c6454871808204d404842f5927224ec17a893c90df081c20f43a7806e063451a82e9074d21ae4d5809e90d304940a683ef09fa0efc9ce406f80de3efa1dfc7570eaa1d2c763923e80bf017c1df48678a02053490e4865845a055498848618a82170242ecfbf0fa6104242dc42117c10e560ee8394825708b4086c2e9040604ac186810d0f251836300860c8a6b482441982ed17c50e5610392c883cf) (q (ReplayFast.packedGroup 6 0x22fe0d283ad16bd069671f82fd0c3e069462188bf18d506960d28e3f05fa22e645c8c06834b38fc17e86b9034939260538121029a1f220d2c03500ae311c1d68529034a0e2271fc3f705fa187c20685071c763b341d58e3f181a39066348ddf18d538fe76683ab23ea38fc2138c049c7f38ec76683ab23ea0fdc20685130a52109c6ed4e3b87ee2eaa71ac50707ee212c2774b5fa85a2d7a716c3ab21cd27d62c888a7091227d401d87cd1ff9288e2948a228b5f14a42fb859120861fb42d74a4189fe290270bc3f710253856292875e8aeb10842ba4e0f8c9a2442212c0a702421092706c3ad084d382e27e923696cf16445b341a5a22a1e8205dc18d041214bc01a83750ec61e8c37581a5017646aa3cdc1e90f3537d60aa93929bb730d461e812f08423efc3e9c7d323152f8e0c6919884a3312c1288c3a978331dc60a8c3b0bca31625dec3f70b3220ce5f1883306590dae1b581d2843b0fdc2cc8bc10a6a3bb410e8bbc96d30fdc2cc85e116d247025dec45500fe2ef49004dd981e2364c6334dc39b4a365c0784dbf85d236121e4d3dd07920f8a6cbc6891f4511262fc84489b271a2455a4d9187de531a668c20519a135ce0ef8d0e9a8b38c462a8df89337106c4cd4d2ba04e4512687c20525f934262fb8a2299b714ac0ee82091dad33461168cd099b313bc1f08d3e894f083c0c684a71f6646620e2c3f70d7a142c0e246f18bf21bc2668c25d0ef61de43be876f1d8e1c946ec924c99871a042fb85ae98af075ca484be5892a0f8a5f0c59917c92f7e1fb859909c20f8a5e2c3f70b322f1429a822324052f5e31a85170a8112f62cc83f7097a0f8a5e7c21f011d2f1e2cc83f707c649e425ec4bd1b2914ee29d83e2976b2ed42e04bc597c620cc9004bc187ee166466885350b812ed65f182ed0ffa0acc79c487585620ab40b59412866316641fb83e3093e1394055813510ea0cc21a6c3ef1d8e1f0404d84db04561ac46954331a67e0d3419848d598ee23546fd48ef91de31da5c6ce0911aa32125bfc14d02aa36e2140c50b0501165e6cf85f90b2d2df60aa935d0eaa4ae24c0c22d0b2205541f7809b0e5e3de489c8981189d2de62c8822d0f664204635877502aa0fbc7b348d5809e2de23e7c125296a1f3c41a431f8bf6425a18ac5f911a9009609a80ab063e0c540688025267d2de60ec8ecb0295036606c905126712dd662e8c4f0f664c2c61848d1840a2342309c2050c252dc6116894496df361c0258d3296d731946a791491b452d9e105868327d51cae295833984120ce2213c5910a5200dc104818d084e1caa59dd4af18a5233e7c5918a8e8f1fcc78194b48a130ba43a341c5838a14241f087b7119e13ca229c40108a52cc60f582cc9633528c1c948018be62002589cebd129d2c460a4814d02aa308c8f58c7296171cbc3b78fe2960f34e42294b0189ae30ca149c7d905252be60a09278929f0fd44a749a79cf2541c7224985940237224c0c107183d24ce9a48daa925f4d247464929a1aa037201fcfc7078600fc0b89079125e24a44c28980925f269c042892f08e615b4499449d893a127c95a91f28c7f43ac14f863f250d2bce88c904095db155c10594bd0fa92b9e297943495bb1f4c1c54ad59cb203c23ccc3f5058e1e62565d1d70e5e47720cec12f0b1a17b4340918b0faa1f4427a873d287a16bc0ce80c28cff30c4602867f18312aee13887a0957308444d94ab78a5e46ac10993e8956b14ac01781dd1ae52a662c68bc68aff387c2bf8e189513122c02b8c5685270fc4149458f8702163a49dc06d127519d61f88674819348d406448d5841e2352195c6cb065503a609a80e8936f00dc4db47eb875a1faa08bd515022d0f169f183c48e87122c3a149e589fe279210ad3e3042926be1d689ae8ffb0f843fe46f587d21bd2475c03111d519961538664950f127494d432b8b960caa3ddc3750f7527962fa93d092d30fc44b444b9884212e207dc5f301f522c61bb88b1090e2792352c47b0d492a0602b804f181929ee7a486c10ce21312500c3f11401179e2bb8bd70bcd29b61228946946b318c37685eb15e528c67c5943493b737b46fb8b0d1bf927661ab820d04b11c4e07989d6879f0f3c38941fd827644740fe81ff05ce4c2400b91e693af00bc02781d921b907f61f88593046606340fe809a85f3276c4ec82f913ad28be179814d121e2d944a24a1ba3621cba50ac5f30b1a084481c4a0580620ecc6c74a038be6084478493811e0919461f48650940308cc7738f6e827b144409e496184623acc4a5d14d29e1041e09181068003076c2f9820f12c200044a5496183b608c42f9820f12c127fe2828b708217081c08549fb842650a2369c5f10da50e0e1c1872e819717bc065410b831a042a4f2c5ef0b1a08c402b8eb325b61cc435887b124d613b24dfcf6920c126de2978213273d269e1d581d70b0a15c40428473134d26067e383c3259e26024dac05721b525864a5825d001225843bd43fb87f6123c1f148e391c609ca4d8c3b3219126be2949492935b3dc46f149aba79a335a4d1ce550dc236b2323c64d0c8d267e56193c0933314b4220497d9e520312148c05b052200ea264c495099125b669983371b0d17961098421026617924b5c54f01e125863b181a091b3108446c44c9827613224a0ce7300ae33a215ac2b52665) (ReplayFast.packedGroup 6 0xeec5be44e9a60a02d21c3c6ab06de193407886810bf62b7a19ccc7316220fbc175c591040a08b483790650e5e205a15dc09302ca309460d8c2b02aa13fc1af8a3e834b3c5405ad4fb05d602d40d2859907ee494415d8b571a960fbc77c81550a6a1cc439983e31a5a1c943ad87dd090e0ce46a484fd2572136c69d86b1044e54042f08eed2406354428b86352726435435b4339a55a12f46a390f903be23ac76f42bb85760bac05a81a50a6a16641fb83e3005a013c92880f3067221e4597812f070e39bc7088e83079b039c0ef93250eb10e1e5db8487009e0ddc1f58e491b3e08740ea8de4867300b473b88bf0bd20eac97442bb85d600b415d42eb834a02d41759277078e141c9558c5d0b32015c1f584e5183e302ca60846518bd0bae05a82eb1d9a0f1c1dd8c5c85d738ec05a81a507ee16641f580571d9a0eac1e383cd18c2317c358910d02aa122408ac4fd16a902d60d280b506720bac28392ab0b320fdc928811516b20dec1f18d1f092e169a08ac599006249dc1d5850708ca0fdc39386eb079a1e8407783e309d20e1c1c4841b0a4a120477685c1044e0452175c1a506720bac05a456387564522175c50724ee0eac95584e50b321194079914922f60bac6d34339867202d40d285990126158c29a8d330dfe059468a814d0e0235541dd8e111ad217f41d98a428e0300c41f583af1ee62a7429281d90b4e348a37fc59907ee0f8c5ae92510b4a172c082821d06f61c022b1ce3b067202d4018804f034a16641fb925101261bfc2b183bb07c61d7c0b28ef902aa1cbc39887a30e4a0ecc72d8a428ebf00c41d98bcd076600c41cb821d227a077468c456387de00c41fb85631df20554399875b0ebe2a7441381df1a5d209e1f7803102aa2a7477c87330fba0fdc2cc83cd0d62077c6858d3109fa4f6a3afc3ab075e4ba46a98d2f1a22356c09293928ac700c42cc83f724a20f8c3af83b30ac634bc5ac913d03b2087468f45638b320fdc01890e70e421e843e6924d0712149477685c10cf6089c0ef856300b51d7e2cc83f707c649445ad8d531a6208741d790e7237e348237fc5350349127610c849c8a6b0fdc2cc8ecd043e47d41dd88430a6a3bb219cc1a5067202d407986eb1d9a00c41d583bb22f617a474546eb87ee166437f4339816a00c415dc1a50b320fdc5f292ad25620eac1fb85990bd251f48a4936f1b5102d6a7d80b51c760bf460781a5016a304415d861f18190aee0aa84fd091216641fb83ef23521ccc3ee84db0d620eb41e640b5834a166405a84e50a0e49dc95583ab078e0aec610814d262a119463442bba4ee0f1c1d584e507ee166439387a1218a12fc6118e49090e0f8a05ac0b51c763b341d583c707763902159c07f0ab20acc19640b5816a365210ec225093902d60d28e3b00ae0e641fb85990a263b341d583c721ce1d543d090c51e3608741ba8c4518e631e461a910d02aa37d43978187016a1baa0d2c33905760fdc6a681a50ebe39fc93b817b075639c4a3e87270e411d7e01688790bd21d7c73c4727880238d493b83e11c591ae61d8882681eb03d4a3e464b9b0236740ef85f90762334215dd4fb06720aec6a583ef034a013c77c87310e4a1ae43258d2c8d733b348fa83ab1df63472327c04f03be4bf2325c1df0bf2343a15dc1a5067200b402788c705762edc5dc8e1d01e6077c2fc80710e461c84393874b1d8e1d6c8888d9f095639dc09780e71d0625fc1d58cd089570fdc45c42bb834a0ce446382bb095600b435c897e89570fbc02788bf091241c459742bb834a0ce41fb802d0a1a0aec25586b9283512aea8e83ef009e3be4397874b1ae61c7c6c042bb805a01b4049887517ca0714264859f0c9e192c15d8d7f095617a2463c02d009e231c76691f501e60eac66d8de4918f00b44634b2f90f2387245fce1b1cee1bec73e4339a9f60ce40d288bf1aca00c41d98b29a27a2c9e0ef81dd1a6a47d469248bf867206941fb85a917a62f541d9914922e636dc74f88b98a1a071219cd4fb06711f4e5ca8d2e8aeb1f4c1c344d58d0217dc66184d50b6d109e1d9857485d710041d782eb19b21c8219cc1a511720ce45ca83b31a663b348fa83bb1a46109c6aa4339917238ec0d288bf172a3c1c2948d310f5247d43b483391a4122e60d28e3b11724404592cb951e0e14a471787a923ea1da419c8df68dff34fc37f48c78d723b3245fc48907de0dd44638f06917316a40d2475f87564ac237dc0f302aa3be488b8186849f0ebc1f58031009e4a44264841b0cf60e1c3d487a10f5613d476380870132493412793b48d730eac2f4467da34a1cbc77c45a9806216861d985e88aeb4f94a3e4235875e00c42f441a585fa069411a83c5a9f6318211ac61f05fa069462e8c63078a31042ba823518bd15d617e81a50a1a302c30f8c5d07ee2c8c59281c5084a307a1e2c3eb06ee38ec62f848918c647d442185912086319c37687ed19850696a7d81a505fa31ec30f8c6d00ae304c1e2857518e90f161fb8b2f165a14340e28425184d07165f292910b421bea0d2c2fd0c3e38fc0d2867d038a303462185f90a520f146348fbf10721ea21e2cb27165211941e2859f18423d649c6822d26fa31420e2ce3f05fa22e40d28e3f05fa00d445f86b9188a0eb429481c5218a00ec3d486810bee13d43af85b70b1616a44a781291835)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f240784801a59e20024c0c22d15551776018804f07e2026439887250e6a200c39787a3076617c492685dd0711036e06d9348924312241ba858d124125fe0278a0092d7013c1ba88e58b262b2a3a9c5292865002e3a9800b07e223943a9c48b0b1a0fc45658407000e1d4ca30481f9f3e207c3e6494b840626ca490d15f0fc9243609c890c8e1f1c3c00588e5801e448204dc22d093647ac899814905ce2c2c04d48c78a5a3efa07bc02d01e6450c07b48bf875e0e2245cc5f327991c3e0a691d70e1d160e0f4892086cf08b476787310f62015c1f5820306ae4744923858306cd229e119894b23110e862a585eb074121d656e8594905b084ca104827a18a1e843d683f10dba1c3461046dd8b261b7232dc3850f5d03e630880f90cb520866d18d811b3a47d47b88d749037319460f8a8918b91efe1dd90728d870eac4da4351834e2eea024c3b5009103e61dd929300d20fd457e84510a0e519c27683510d86509c07c8f8e87370e5c5df404980920e6c3df48179a9e4abc6b043fb87760fea403c1551c7112161fa85070d9e12123e7ceb30e6a200c37a47c98bea4c423c3cd232966355230dcd811a5a441c70d4485890a186a3c2c489171d1df662d8c4883130fc42c981892175196e1dd9293002a41cc22883f315fa183c3af9427253a196c850477787e238bc01d815517b91d7e8b383a4830313fc0c047278a8e013413e4479810a11e424147158a3242aa381cdf5222e4432380c7310e4a3fca1fdd07325262a841fd46ff92d60a62256c55b1619090612092cf09591b862258c588d7b31dc61a84d718891a4e2258c808c9f0eb4621464b9cca0eb440345ff9d5617d475645a7aa163e2c2ff459785e60ba41e489ba8adf01ec3b79195018100160ef856f000a2e7a2b7c22f0be6077c12e8b9f0efa00247be451b83b200bc39287651f9e3152218c5ef2a160d5c9c1411587de055408a8ef8873710c480c40ed808a0e649118f13085641ec79285170a3629e454580ed073629f22b4c0570a130d7c30944e99b76012c6b4444baa0602d221dc5a50d560dbc63c8c530d0625ea20ecef90e661d6c0aa83ef09fe37d457980f31a610ce609c927884b30fbc21d8338834b15bc8d441898e6e0ce20bfc7250839046e80080f081fb3ff41e98cc281ab076412c40b58802035405a80930662069415940d5812603f42849457016a3db408d80d502fe387c6d08c631cf205ec93b814d024a122c0ef8e7107560fac3e48003153905fe07e850901aa02d47b68093023605fc1fb818907921aac1b7864d12f61a4c2b48dc282ff024ca2b80b51eda046c020813f156202440bd81ff02fd11261f583b1153905fe0bf8591045a1124225864b024a122c0a68a1b15d1112e61887b318b9112606784491bc505fe6208dc5143a386207ec50901aa024c27486d90b4e02d402083f701fa39fc70f8da100e646341f7848d02460efc3c3835718c605fc73c865501de10dc0a08f9281fb024c27481650db2169c05a86bd01fa08142cb40fd878e03f493c92c3010a25fc2258e0e8b2f193c2cb82988c9f0fbc4c085f90c9d1af66c08e1d00b606946c88e1a8b4f543405a443d87563bea06ac0d5080310048094281a56a169a0c4c4010d7a062414043e18d560dbc01d864d1ff506265b2818907c2074a08dc507008202b420081350156126c22684530122472c08d8f971f9a0c6421e8fea869b311460d805b0b22082c174852909161a241a6453b875a23921a6c7770fee16d206ac0b5012603541988f1505673c6c2cc83f707c634e442785c10a76210c3b641ab87de05544f9945f147d03561598031009e142406a834d0dfe0a640d58e371b6e077c1d980750dc21c8a0d5cb951e0e06ac6c346ff8a1219f433180728dd73be439887250062013c03683b31df644f492a8dcc8cc73be4397874b00620ecc89e81df27b10d3606a82b30a1202d40208031026a02ac04881ff069a0a643318e3706ae0ecc0ef924d0e521dfc933466381aa0acc05a8093066e04d4055804101220d3414c81ff164a1a2401885290766508a1a6c0b500820d3220ec0310cc638c206ac2b30a1202d40208093027e2ac404883730dfe059406a841d1c6e37fc1d99358883b0a5403681e9114a28a40a68b951b0d0356018804f06ea3be439787310e961c948d280d50dd60d3405294610e2a06346bd40d5806210dc286878501aa03bc1d9841c8dff02d402082b30a1204fc55880ab069a208414a804f114a0ecc41d46eb87663512284c0a901690d360278ef90e5e1cc43d187250766206a0d5c7a90f421dd476281aa86730dd482d42b386720fdc05a8f1501260cc48c68d390a86059405482b3184a31cc14c834d1c221424635434d988e0a641ab814d06de2442159c59907ee0f8c26980b51a7202a4421859907ee0f8c24387fd0c9a0d341dd82b2866334e40208871044a0cc215dc1e90126059415d864d029a27cc513812310810d3692084f902aa0d348114339834a0bf405a80a9012613a40b2833918ea309c63d8c4926460534092878707de13f403983bf027e4e4c381851319050ce604984e902ca0bf405a86eb0672229c612814d0f9e31fc4bf83ab13510ce605a86eb06ea31cc611848d06711bae0548375188a311c60d81250dd6016c4168f9e8dd7049427e80a9027e1c0c28989f48d6f) (ReplayFast.packedGroup 6 0xe9603481d701aa112c7108c4b078241e40b9c08508de103a034c1d701aa112c03483a51896515c96e8e3902e634da1d2c069089602a41d28c150e0a4b0ca2b927906c614a40ff8d67079b047c6848d6e874b53ec8fa8069089605cc63e8e0108c648d474a8e0d1d5505ce097848909fa377c2be885c80d305cc03480bd22ea0af68fa80a908961e2a05ec0d5089638e424484fd10f2045477c82591a6e1ac439787331f4a1d6c15e805b026202f45d78185007619ec1a985130e150af669c85911c7901a606a844b057a01a48ba8d3680d3010415e83f502e6075c06a844b094607746e78ab1077a016c6c583a51c560eec228929320e61d7c00f8069217e06ec11283c91c7a3eec6cb43a587663dcc2b28f6a857b112c05491f524ee0eac8b992a882e703542258149029a07741d9917301b205cc69b91f51a4d05ce05491eb1b1503660aa80d50896359c054880681ab0af40ef817301aa036415e844b07620e940188b9506f6112489e8eab1c021b445bf43a582e6035489182bd08963a0427e81551df244f4399802f0eb637a495c8ab11c9505ce06a912301b20af422583f50a0e077c0b983a51b46126c1de86b9005e37a21d2c2bd01b2077c018880f1dbd035615e81df01a90c1e02283930e2a488a06ac0d9057a0354079802d009e203c03841a587ea141c24d80f481ab035406c82bd0896359c1fa850703be0ec40b98d17129e126c2c586b909de239c18387ed29ee35ac6a185f9273105ce1f5804f029a4484001844881ab035415e8093099e13f40aa812b0a2605cc0b2891482e70af443c844b09fa055477c87330eb64ae46a187310e4a133c06c94f71a4e260c770851881ab036415e804f08960d7c0b9815510f23be438181a50e6a047c6a1877f25e2349c116820101a905ce06c82bd089605cc6b383f50a0e1b146b581df060e1ae4224849b029a345a183c03111ce26f46a7417381b20af409780f3005a039c6c6875881b30af4027844b02e60c1c06c812b074a359c09780f3005a0f321d2c2bd02e60c1c06c812b08fa013c2258879088e1c0c6b58d59088a047c09883f30776350c0c3c3a5002a530a095c44b1d5e21e46b740d988fa0c1c0b9844b01b23abc74e84db09fa1ada06cc04108fa05cc225835f01b234e409f8eab01220fbc0ff860481b3197423e830702e60934225836f02560364755412b80820af4027844b1df21c0c3998131024a1d6c6cc80ab030d03661af804108960a640988685025636e409a80ab21f20364509465da24605cc15e804f0896106c32e90b31d01197620d8041224611f418382bd009e112c1f784fd02aa3be4399875b2572136c1af8703023e02440ff86052166392a302c2bd009e112c69c8ab1110e381226dceb11a7203c223ec2bd009e2e94183817308961b14757418782aa1c0c0c3811f1f790c1e0b982bd009e0c1c23e84db03be0e3428c89030a4a1bc228cc44b1a9e21e474044ed871a3a0226dd123057a112c26d90571d01136e5cb82bc88fb05cc15e804f08962e9474a430782e60af42258e111d2a3a6427e815510f23be46ac87331a721d6c95c8e5482e7141c95583f5060e05cc15e844b1d323dfc0ef81a7075639cc0189173249a35643918b071a72268a183c507049a112c049830703ee114474e8501048a08b42fe8aae860f05cc225830708a23a7474c8dad0256122c092814d1caa20d469c8757077e35643a58bac860f141c15e824d0896024c183850108fa36b41dd88df1b460ecc122898088fb0c1c1af8501045a07e2183c1730a0e0fd415e804f08963a7475883bb11be41cc3af8e890c0a145c1bd90b31c12106c112865d08f907de1fa894f09360c1c24c84ec82e7169415e804f0896128c0b98f7903ee05ec6d6894f071a17e42c58e73273201141e083932446136c28c94f720f507de0b9876f0e960af4027844b091604940a681091eea0034387870903ed1c3e6ac838d224639ca384c2bd009e112c04988df049a0e34171465783d227aa0b9c72f057a3f1415e804f03be0e342fc822d02e5136e6cc8ba701f239520b9c77b0e5e1c8c15e804f089640ec1308f0904ba05cc0ff8071005600b404892a1224604fc72542bd8896202450382bd1c2231ba15ec44b140e08b440483eb101a1cbc3d184db06ce1b8432b8c810b221ecc38782bd1875195e69c8f7f034e30541d590c518c9136e2258a07101a1ccc3ee875b00ae0fac11688090a26024c126824518fa122427e8155174a136c95c8a330d261ac437081650d321c24113814f29ee172432b80450e2d281e1b188098126112c1268245140e49e412692c32626118c225822d128a16241af833929fe4bdca868d6f1c123a746e088091d61281e50e80930896093412286e1190a14041af86c5045a1a4c0fc82271a7230a415e8c15027230ec0978201140d2876049844b049a0914179835706de2dc235bc3f30d6d046e2d2824d09461aac1b7864d201e046a4ecd2bb052e0b4c139466f83b2276224cc4990cde0f8a50dc3f11745196e1d6865b1cc927d610289b293cf0ddc62e45dd8466164c2ee49bb8706418220ac04508290e3e220807282bf0e3c3e0878481f3126c28383f5077611444f3875f09da057c07c47538ea63c5c783438f8f9a1fb4a1a838f14ed26d62f98a5c935317d49bd47c984620fc40e781550c9a)) (q (ReplayFast.packedGroup 6 0x1e620e7c1a502720354a2b805307e2073c6968c0712d6342a0e7c0d528ae01a401d805307e2073c43394c1009e31020e7c0d528ae36048ba8c1a834b0354283806921f2073c69c8227128606920e7c03b0a02016c326836f026228420d2c0d50a0e01a401d850100a6225406a9457025e34b4603837b1a31068e07980c0831334e414c40d580ba062470e80690076014c06a8e2708c61774623418980ba2e2c034803b007a014c225912307823c4c9118d330a4a18ec20d812f025638dc4de90ad03120174029806900760f0478985252446106c8918d33025e04ac71b84a316de1ba462341899b9614c46998045171600f40a7863f1252016c326836f050e389c967854b157904ae518918a80d30174034812b1c22389a095c06900ba02b470e80d586ba014a056c51326ad01a60c481a507ea515c034803d00a60fc41ba8189015a515c06a837500a60fc40058c49009e239206ac05307e2112c25181a3025603520d1c03d1c5203e46c4412b876616343a98529095212943dd4069825606240d183750256515c034803d00a60fc422584a3039e3124714804f01f223946c441cf83460dd409583f528ae00f402983f1015b1b3c7bf8e1107562e14621924f22f60dec6978dc7015a2c1c1408d830b162b2a0d1c12b034606967bf8e11078238620d1c12b0313014c3618f7e8257144c02e812b26ae3872095c05d00d238dc0d18e111c4e144c029844b012604ac0b28d87029a062452485d10b9e17345198a4b148e0d3c98d41a3826204bc14c8d391a65062602b837700a60fc4565412b80ba3844713805700a6112c0498233048a144c50481350c9634ca034c0690a26017402983f10896384471380570a96196c4c98e1d259e10ba034c0690e6e014c005805307e240f406ad457007a014c22584a3183603e44538c4280d3014c2c68513007a0fc422584a30fee1eac40287b70fae01a41fa945701aa04ac24d80f9249e06241d08c428313014c2259349094600f407c894f0b4a17ac7838e19008a0f0427b868b163104ae60d93491e0e360c46f8d8081ab002c029406980ba014c049806902ca361c245814d10da101a034c7d700ba014c225809300d234cc09780d51c3a0f04911841b0aae0a6409c824501db08cc50440d58fae1eac21082790aae372ca7b829880d3017402980932246010409a8e1d01220dd40748487080d01760aa84fd099e014c1f8844b012601741189017039e1ccc3ee878500d203542898a6c81ab03c4a868245121e05945618f57121a512c334894480d3017402981550462133c225809325860f1c93c81ff254a1f24122813902ca243a02ec05d258607fc049844b048a055427e805307e2164c11989470a2600ec3c287db0fc61dbc39b881880bb024c225824502aa13f402983f101aa017403483c11e2603b42c98233025600ec2898e11259e310c2a58aac82571ad43c287df100617c42ef40ed8126112c12284fd0912014c08a86b5046600ec289894680bb03542678093224654349828c4100b6059402e40d5899e014c1f8809306ea03b406a80412a1a4c14046805b02ca07fc02e8c1b0b2608cc35740ed924a014a06ac0530312301a034cc4110f234b202ec13102aa13f444989150a2600ea029c44b00ba03540298c4b01da34dc9828d8b2a1a01a4a7d8e3908c60f5c71540ed80ba03542258053189653ec71c80ed1c42118c0f98e2a81db49e408f84631c564b0c89190791f8e34dc20d80ed1c7a53fc4de935703ce16fc02d8dcf0a260dbc143803b0c9a5312076ca2121490176225805329f6017425180a9025611f4223812f23ea02a496183c706c648d45b0843f03fe03b40d18eaf05323a04280862681db128c35583c708c64b0c0398e851c0a3a64758828706b61a147e380ed02862afa0d1c4791a12382430e80f0825747d4054844b00a653ec0958c151ace1c1469392c324f20d8c29781ff079904ae225805329f603640d192a50255068e09791f50896014ca7d8c7d1876122427e887e825704ac09791f52586118c91a81ff1f2a0eb474a8e9d1a123a62095c421006a04bc6ef8c7d1d5e48d42ba8eaa81b30eac1e38ddf18f902f61e0830680a753ec029409585220f82029c05301aa112c43c8e39012a47d4700409590f203542258e3900ba00b402780f300e21c8c3a587211d8e44446dc94af05321d8c03d812f016602fc143800d0186068c20d84210a4a4a1c28c405381aa112c04a812b00d204c405e80a9034a2d8c0298d66817b036406a844b1a6e02f48918e20834b112c05482bd1ad6430c28c412b81aa112ca868d37057a086c788851880d3350c054805a80bb112c251806900ba069405491f5074a1464861898b295e04ac6b58d431ace164440f412b8946069402e80a900d2112c8fa83a50a320f0495290c3131652bc355922308720a7c09588791c023aac14c868125950e960d38f90834b017403480d5089638845c9803d22460f0469b8879009638e46c583f50a0e253c18384990e8a114471583b10349017603480d508960e9402e847d1c42448c69b447d81521c146a78d67078250ac27e86271a850e96a2b81a718c9017605980690896128c1d2805d088f31f463284fd0782430c4c58c81295e189c62c405d83ae112c23183c70072020402e855b088d11e62928fc70db5111e1e38479081d) (ReplayFast.packedGroup 6 0x33650f8e7480d304bc0aa848900ce014c1f887850fb63e943b793771ffa318c98692c280cf000c054805307e2112c91a90c329f6087c5e7811f0baa01a43ce85c50b9213e4289858b04f64b3c0338489013202ac3d280bd98ba2c3463340ab981a2c3460b40998912000c054805310f2045412c86b51aa1019e001821f00d21e740548eb7081611dc1d585c9218647d438b862f089653ec28985c504f6175402980670f0e03cc8b98907120a24243668e8280d3000c22584a301260092033c0030baa53ec861923500a63184a3b8c6a80bb292452585d3148d00968b58017179e087ca7d923523ea238c193831711ba017413691b905b62c3c15c802480bb53ec15a824b0682009682f836d023a144c626401fa95e3d1c336811d15864cc4137827303924cf2001c02500a61f3c02e801f00ce3844001836318d5000e001802500ba014c5028e6f224626f46aa87131bdd019e00f8053004a17cc001823100ba019c8308a0503be1cd43bf826106be16247418d39008a053c2744067803e014c012823100ba112c049806708c631fc280835f03f2091461284d7186e53dc1b7894480cf31ac74b92c324f20d7c9898066803f014c01285f30462515c00f8069013202ac6388c510a020d7c0fc8c2129ee2c02055c053004a0fc41dd87bf2526151c02685c6813301a42838053004a17cc001823107e2112c0279061140a077c39a877f04c20d7c2c48d390132114446f81f71aa253046d2409987ea2f2c5e48e7507821052034c01f28ae000c01280531efe38441d583c100d22814396895080d3000c708802500a6314462e8d39181a2c04a7b8826803f515c1fa8003004a014c1f8801f0ef61de43a587a31d8e418441580691efe38441d583c11842317458390c5181901a601280530462112c04982f306de0d5c033c2451289007e01288b900a5000e0298025046201a400f80670132418439a877f000601cc1ab85f325fd000e029809920c21cc43d8934900a6026483087310f62112c2518a0513660d440ff8003015604e407c89431ce102ae49988df1b41000e04c8053009e0fc489080031096363a04cd45700a60fc422584a3165a02640558073017a31b41dd929301f200540268c270122530449c40bd8f9e014a055c3570406014ca2b85f3165a08c41f8844b094602aa04cc05328ae17cc596823107e2112c25181ff013201cc1ab80aba622491c0a68c6d01f2309a04cc22109ae30e2033c069003e0174033836318f5019e034801f00a60094118805d20c21cd43bf80671b6e28142f989b303be39fc0ff8261008a02441ab813900e50256020813501d20242033c04f00d2007c012805d00a60fc4a608d652246281473f401f80a600944fa8053004a002c35f85130896128c04a83f528ae026460e89610002308460c83bb08a24a4c839801f008608849788ab10ebe019c28b81bf253a033423f4099a8ae014c35f844b0946026459080f9013725846284099a8ae014c22584a3297e53dc07c8961160102560298025001617bc35f805d07e20a6404a833929ee30dc10289a114021c9c5bc409580a63094961846325ee07fc6d489691af101a6012805d00a601a404a86bf00160a6404c86c51b760ce463f409980ba014c01286bf0532002c4cb80991b7653dc7014099804a014c83087350fc21cbc7bc80c7286a15849ea409580d2014c012823100ba112c75685ff0a020d7c0fc8db7012a31ec83087350e661dfc3ad8ec104c207fc0ec8dff0086024408f813501ce03cc6b2409580a60094118805d2586118c0ff92471d2501a601280530a0e515c93b92ab075601a404a8c5b18d902561d5805307e2112c02790610e621ccc39287b10eb651f404a8933024a0534890883500063fc474d40958756141c0fb844508b2119c1ce82771aad01a693b83ab0a0e4aac0d3945707ea014c01282310d7e002c45880950132418453387350e621dfc392806928fa1f4c6a340999f5a317204ac4a3070d01a6020805304620fc409f8ab1012207fc7cc809b1af9009601280bd01aa515c034803b0a02014c1f88095091604940a6800b077e31249778d34812b128c03480d50a0e02f4a2b83f50076140402983f10896024c12280951836362402786810466222404c8ab30e5e03b483684870a4d0256251806901aa141c05e809507ea00ec28080530896024c4a7849b03ee04e406884f301da02ac7ab82a705be08cc2f340ed8d4a11ec57740ab889601a406a850703ee128c05e80950272034401d8501015615da068c4eb0ce60462055c0d528ae112c034850703ee114492784a3017a025409c80250076140402983f108d2066c0b783350666025c0ff86730e5e285c7bc812f287a34d2012c4a300d2035428380bd012a515c01d850100a6112c0498041027e2ac404880ed034a07dc8f580ab026e0094275831d063215dc23480d0834b306c6c4897f1ae103b6049844b094601a406a8507017a0254122813f00761404029812501d902f606a850707ea01a401d85010896128c36780bd1a72016c326836f0d0a2b6484d86a91e8e11543168ad121422b5c2aa856115a502f60d280d50a0e01a401d8501007a112c25180bd00b619341b781470d0a253c07c8ad90b3616e42aa8ad1111e157c56940bd834a03541fa86cf0a0e00f4049813909e2073c1e08f13017a))) (q (q (ReplayFast.packedGroup 6 0x53dc63a8ea51abe36c444b804b0e6205fc73c405d889603d4001805d18ea252c752405d80ba03a405292ad1b550296074850d05e6112c07a813b0d2a12542649291220a106c052810f18da355c74c83090e0e4182087c21507e60eec57e405d845a47d4049844b048a0414049805c81eb03a48fa927925ee047c03980f5257e3c542318dab1c52355c0539457045a491474940e9a3ea03a497b807328de03d693c92c30006024c718844b28ae08b41228e9f02aa0d5c487899f128903a61cc91f50006112c0748ea518ea38c44df892e81d347d45d080ed18c60eb407440ed8896024c1d880ed1c7a387c2a580311ed6456c8ae814d02aa2c9c7b6896c81db0ec40768c5b1d0903b601881df1b1e3fc4224872102aa152475540e98efa1a4a06ac5f50e661f7439a880307e21ad427f8155290a40c2005d4fb0015021e1d780f480bb0d5c517400b801601740018df9010e51bc61c4087801601746ff80031bf21f2c3758de680bb01743e5805d000637dc0018dc9089637ec2f983ef008a3c449ab8d9b03fe144c326886480bb000c04980b500ba378c6e48df71bf608c40438c3529fe375c122815506ae03464878ff91289021e0018dfb140a372202ec0b500ba373c95687c31be60d9c6ee405d8a1a0174033c3c7081d017602e8c371bca28146e5405d816a143402e8067010e132488392830d2e3d2468c8d290b120dbc35a84ff15b5021e0688087140a3062068cf151a31021e11882c10e661f7451c8087140a3012043c1411a7210dc8f7823f03fe043c07840678126371468e83371a7235d41ee8dd280bb143402e8dc518620b0437d872f1bd61d2c34b871f099235d202ec50d006a01742d08c2d163a30cc16082150e5e199c60c405d82aa08d48d48c2d0e5e1cd43a587e10e3e3064264867b0d2e279461e400b8152000c225800b1c0a34946fc8dff0f9648b49568de70f2237c411a8c39257e0d8c6bd8e0709fe055a005c00b0baa2f3c86192350006017461b8de51bee37bc09d83af229235e202ec00b179e047c8b5802b043e430c91a844b0006024c0aa8053187630d42868967027610343ce8c3d12a6059429e8bd709fe0172029c04f0bd203cc1d594512235002e5e7811f043e48d4054800316a62d446918d21180a14344b386331a52224c3c8400380a60fc400180a923ea019c00580871a4a48d486194fb043e2f3c6028d1d1a46047c77c8375091213f41ef40878016019c00191f50152014c1f884a3025e021c1e090c31316069c91192a5295e37fc20d8e070f2213f40aa86850f0a45f425b40878016019c00191f500a60fc4043887929f637948b885d51bdd021e8fa94fb010e30c491a8de6810f47d40439235124a37fa043c12f23ea30dc61c848909fa087c3d2400b80ce000c8fa80a900a6128c005850728ae2bac0d392ab00d2021c61880998a52376a043c053000602a48fa80670016515c0d38507255601a493b83ab22e645746f04069980a34748518d1e8017014c2c68067000647d405483f10016348c0aa80871a3a0dd412c934d00d21f347cf8790810f0f04952815f1a51002e029858d00ce000c8fa80a90946002c27e80870782262c78894af03fe188c3c8408790f2019c00191f500a60fc4034879106c2248461884631bc101a627e8067000647d40548b61295e19fa005c00323ea002c292842f1149002e00191f500ce002c03487908017019c00191f500a652bc0058d7880d3014c119858d07e21a2410585b50fda3b1c785881080cf000c0548053094601a404380450782262c0d392230726418c95294af0836149408f829900ce04ac344837f1ad1019e0018087034e01a425180a9131652bc14c804507820e4c292806700a611046b24087a9f602640348067000602a40298d651cfe00cc210852d07161e843d587ad010e1c349768e9308c631ea04cc09900d2000c05480530bd614ac06880d501ce23246b440e7825e236421085e502560a64a578dba81ab02a47418d4b286a1e5c3f982991e0652bca5a8d9e81a314ac033800323ea0dcc04c80a90a0e515c93b92ab0756035407380d11815039e00180a91502014c1f8838521be1c8c77d8c0c81ab49dc1d585072556515c04c805307e204bc01980d5070a10848b987af0aea1c3463840d5800649dc1d585072556515c29580530bd6019c8fa83730132112c0688c6710361e5ca578c4e81a34aac02994b31322140473a409980d2019c00191f500a62bac1b988a50bd62672034c067000602a4029848909fa01a443c8ef90e5e1cdc3d180d101aa163420380990a2620f206ad2731a990346029848900d2045435a887900ce000c05483c101a24a946b6406982aa13f400180a900a60fc425180690782262c78892a5295e07fc06a858d02be188c07840d581aa128c033800300d20f04054898b295e01141c98525071e014a06ac003094602a4034898b295e0f04952806701a235b403980530be218c2068c155091219d4029406982aa122403380030152014c1f8806901a2035433a8d4c81ab4b0c0ff805306ea286a068c4891826302c2c6852f06ea00dc3dc878f0fb61e843c28389123a305a034c4fd0912019c00191f500a604bc0348513254a0d8c1d58373242e28d2034c069025e13f4244806701a2320c49a8c6681a304bc27e848900ce014c231887f1d0e) (ReplayFast.packedGroup 6 0x4de2688aae81df029c45b40ed8ffe137204bc58d0a9626bc2ed40699cca14a41d691b4803f03b422580ef003e47d45d08d37035634b200fc0ef01da112c00f8d191a6e1f2c0d28d2c803f03b43e580ef099e002c2258155012e007c0348d26803f133c00f80ed01de055404b81370f96002c2d280930a5e14341b98991122e05f4561944b120104de3e5819a812f48b404992bf02be059409b87cb012d04de00585a50702235a077c0ef01da007c77c835706be1cbc3d1813706ae1f2c0b7930b140a34ea0b7c00b132e28140cb41378016112c6a18d6f0f96143498581450d36353ca048d2681df03b400f844b01de305493c814506ae350a077c01f01da093406a80ef00160b0439a880304620fbc54c81550bde133c04987cb026e0f1c96192bf03fe05948e98571122504de00f835701da002c6058c09031222d2077c64d030e305a076c00b0896000c6b080ed1a6203bc607846312c2354a077c0030016112c6b080ed1a624184397876f132e348400f83571a7a4bc4a7b811f1a26195400685ac81db000c005844b01da358200fc00b0896000c00f8d6101de34c4076d1f51a4203b44bf8c0e81db000c8fa8d210016112c0768d6081df000c00f844b1ac20fbc09b8c0f258607fc077410b80864c2200fc3ef0016112c00f91f526162e84085816f117a34da085c10b1a5905be00f91f502de06ae005867d180e4b0c23181ff1cce34ba0b7c16f003f1f2c005844b003e349ca378069a55a01a200fc00b0336007c956946f1502280200fc00b08964ab400f41a5a55a51dc697419b832e025e005844b012e353a085c3ef0016112c6a7810b1a75065e3e58d1c82df010c985816f0016112c0ff82112612350c686848d116906461e3843e8313121c12a4187828a49e209bc00b0006112c6b085ef026d05fe108816f801617bc76082930ef1057e005844b1a32349c3e592ad0c6e34747338d1e826f013c309412b82760594488410b842203be0aa801681db118c50f8d52812f4ab450f8d46803f38346ac4017801608c4a84400b802e143400f801701da002c0ca80930f96019c04b821f081a1e7402e90b90d3a214204bc00b032a03b400b801f016a1f0c1b78096816b1f2c34b8aeb254a10341ec912723b24824238833c812f005c04b813b01da1f0c04980ef0c9a02d49a7816481df1a5c952840d03ca1fd205ac9110016065400b806703d2025c09d814d124e076c0ee8c1a812f03b400b840f07561f0c3e3808b00562f3c93c800b032a024c0f480970d2e19341b79469057605940d58295124d025e00b840f25be103202ec50d1e2a1f0c3e5821f179e1034287879d2172238c34e84c312e63d7c2a084810c2e1484946401f802e03b425e90630169005e22580170016000c00f8c77012e3114077805d18e503be00b844b000631dc28381a72556317ca768c68812f005c2258003003e31dc1f880ed218653ec2ea8c5f18e631a40aa80572162025a00fc44b01da000c049923506c653fc122864d06de251411682331c65005e22580171df21cc4392800b009e10f4085801f002e3be439987dd0eb60554267813701de03b4001812b254a05bc01d815f09fe107442683f30eee047c02d8445030d05be005802f01da2f3c08f805282bf000c70d82351c49042e00f801702aa04dc02780ed001602a469c810b00b504ae2678d311a92087c95285d512a6358c0958d52803f005c77c872f0ede04dc709800a802f04dc076800b0006057c00b823113ae418407987350efe19bc93b81891ab9005e09b815f24ee04dc0af83f101da000c0498e2f0152087c5e7916b0816103c952942f1aba047c00b853d1d6e13e407988ed003e36ba0afc00b00060eeca7d94b31d1503be076800b000601140af816f13ae299c07780f30756488c1c9863b0a62448c2158d5d16b612120b7c0ed2186000c0358b871c5e0f041fa841482bf002c0ca800301da430c03680cf009e3be43988725029603cc0af91231a61057e00583831df104de0af800b032a04da0afc003001600bc07680a9179e53ec6b0811f00a63a8209bc06d0006024c1228e33045a07a44e540ed8016000c09b844b01da38c4752815f137631d20afc00301da112c752800b2586515c0ff8e5f1d3d03b6956813701da057c7148c4928ae4afc78a8e371b12109469a415f81da057c22587cf0d26515c95f8f151d5636f42128d6a82bf03b42258e9918da08c493c9457257e3c5408f8e931b5649246ab40ed889604dc00580ed1c5226ec74c40ed826e1f2c076415782823cf209bd4fb089602a40058003026e3a7c7558d650f9648b473f899900e504de22580a90016000c09b8ea51abe0554019815718ea17a477c83ab0e5e1ccc952874b0eb63a9c38f884d1b6252bc03941578016000c2318b611d1a01cc02b810a826f02a400587cb255a51b41d583c7026e015c0ab869321be318a0abc0a928da0eac005802f0bd22ca209bc00b1ce2355c63680370bd104ae35a83af131104662fa883681ab0b0411880d480bb0e0c160400b80163c6c02e4115832e0b1a07ac59d0d1e1712074c523032214cca1c8553064206ea052c50d0d2e09ac2e2857b092210a202ec0f501d247d400180930896017401e8e31189238a49858ba1015e043c0398e1f0cc638da02ec0a500ba01ca052c44b01ea47d4001930b1562)) (q (ReplayFast.packedGroup 6 0x43c00b8511099219ec09e80d1257e002c06685ef0196093c0b781ff02161c72065c00d002e144402592910836002c06585ef099219ec09e816f03fe084498480431ba90336006804b021e0332060c357025a0302066c01f006a003400b851100964a4420d92bf019a2a1400540cd88964394637404b801a007c1f784cf0016024c06687cb009649e41e3816502aa047c06a80ef06ea164485740ef809649e408f801f019a00343e583c70126133c0b2815501aa029c231844b01de38641718ec281df49943a78733091a112c1608e491ce50356231800b089603546c08da312c2367206ac463089603546d683ad1225035696181ff08c6112c049824501aa08c448740d58016112c5828d828097012c00687cb0016112c0aa80d501ba307c61488db02fe30649858c1c81bb007c016804f01e61c0477c40d5809600343e580cd003e36042d48c1a809700343e580cd003e0fbc005844b01aa012c6258c410b1a057a025c04b003d035600f80a702421952066c00d0f96002c2d291f5002e14441b98363081e0eac00f84cf012605540b280cd122e1c4437640cd801a1f2c00585a523ea005c288837306c6103c1d5801f089600d429485e9071226743d08ec50e3e17ac6144017801a133c00585a5012603341c0801723ea03440b2815511ad0346286819a802f002c06880cd001a112c04980170bde08c416088b50e6a200c40e850d048a04da00bc00d0a1a005c93c803b09fe034435a8155001a133c225809301aa13247a4895f14322b0c7ab944b15b605e44f440d5802e49e401d800b019a0fbc00f80d10b1a0dd49c28155099e112c04981651836257c11a86c104f619c406e8d82802f0344006814506de143400b40d1819a0034267809302aa034401d850d09fe03549619279257e4c4c0a2864681ab112c006801f1896013c0798235223638ac090810f1b1503460aa80d5019a003400f84cf0016112c04980ef06de1934068812b0df617ec93c8c3b03f61b82077c0d5019a003400f800b0896051493c80ef0a1a4a4420d825101e61bec5c640efa4f20334006801f099e024c0b281870a1a03ba0c3c00b089638246428dc10a5e076445440ef82aa112c37d84ff185204844fb40d5801a4c2c1b7801f099e024c0aa864d01aa00ec02d850d09fe04b451f931f142103560aa800d2616002c18f80d182aa003400f84cf0896024c078812d0256030493c8c84819b0344066800d0a1a1f2c077818726160dbc00bc4cf0016112c32680170076016c35a868309fe2b6c7a48ad8802f05541f7800b002e035443d41879bd603546e240d1819a003422591f50a1a1f2c6f5832b1bd1033600687cb019a003400f800b0b4a54740cb80d1030e06920cbc19700150336006850d0f964ab4a37819b081e0eac066844b16d50696005844b1d12513472540cd86560334005419ba45a1f1a0cbc19724f2066c4cb80d518cd066e00687cb003e0fbc01d818102aa07f46c04197801a1f2c00f83ef0016051409d8269032e00ec0c08d80832f05541f780178b12005a077c44b0126034493c8463023e03bc71089410e063a22077c7cb00190346006801f0f96112c7108c650df63a22038c00b0a5e0dd403891f88177399c6194071883616c478b91aa80a7002c0018f710bd6393c4fd8e6c807f1dac2db400d801a47d401f805300e2002c225800306c64a941e08c77010b0eaca458c5e80e3000c1b18c3480a7003400f804f005a3be402980850e5d00fe00691f5003e000c01f804f005a03cc77c872f0e621c940388085223613fc0ee8dfc810b47d4126800b0006047c096808f20c6086c72280bb0c4900fe00f800d010a47d4126803e810b47d4005844b000637ec7548c7716c239742fb944c807f00fc9618b6103fe118c0058003010a37f450f8e90810b002c27f86b50bda1fe4001862512d2393a01fc00d23ea007c1f7800b000631e461a81810bda14ac61187971675003601f800d003e002c00180851c3616a462292c308c602760ff8e671c49021601f801f001617bc16082310e6a1cc43bf87251e12021404e8197009e4c0a04ec03f001a055400f83ef000639142d4819a810b00fc160872f1ef2002c2c6800d00064b0c04e81ff1e1a391201fc01f0896000c71980d1007e0212068c003089638cc0aa84cf1cba0d5c2258093048a08b406840c182aa03cc7fa8ef8801b007c1f7800b0896000c0068e33018200fc72e83570422091c432403fa9ee00fa060c01f0896000c042cdb3009708b4077403f8896000c19c8c7701e62352006c00b0b4a012c00692c30452003496184630782488c21781b1010a11cc225803e801b012c1e092230836055400f83ef0336013c01680f31df21cbc398807b0e4a01c4006812d03be016a006c0f3005a013c005858d018200340ef805b0466082c843419b8006002c6228c5304220622025c01f000602740cb804f005a03cc77c804b0e621c9403881a5003e00b4079804f1df21cc4392819b00e10696a7b81df1b09066e00180ce832f027400f800b0006311416082310e5e03bc3b78c2329ee3dbc61a409d803e002c00192c308c60ce4110809d0e5e1d2c3b7871f1ede35da04ec15500060b0404e8e2483130d5c00b417f80160d5c0bf417da522132420d867b156d05be00593cf05261fb20afc375270901a602b803500d1) (q (ReplayFast.packedGroup 6 0x12e025801f001a006400b800b0896024c3e59457164602bc066404b802e252c006401f801a007c00c800b28ae005c00685ef0b1a0fc428180570096083c4cb93bf1c9a01c41d587ed0276051476381691d66314202bc00b002e2e5498580190016112ca2b8017001a024c59080af0135012e00c848f0016112ca2b8017001a17bc1f8809300ae2c6c61780af028a4cd461985691879003602f80570032123c1fa83e30b16515c02f804b002e002c22586e1028a4c2c9c689ff1876106c33d820f0019017e02580191eda005c225800301261f2ca2b8817177e392c63280af2616013c7398de906ee0fac0ea404b8032123c2818f6d002e112c001809300961f2c1fa9457102e2efc63280af005a1ae4739404b8016005c5ca804a80af017c00b404b8016005c1ab85f90016112c00c945701262ccc0578c6f00ae0fac309801680330004005844b0032012c63e846324f2204c95f8e95028a0f946dc8057056e0a62025c019002e000400583f10b1a17bc3e5850d00960a640a2930b24f230dc630820f00e1012e3e58019002e0004005801f18c2118c0b08e6e803f005c1188a030015006600b80010016006414c8ab9002e002c000804f08961f2c2764019802e0004005844b2616006470087cb005e0764740852f094d00669858145002e000400585ef20c2265c3978f790f9614346f2889b090e108a00bc00b010a0064000801700961f2c70e83750a1a16341f885eb00d234cc0a0801f23dd01a604280010032005c02587cb1c3a002c03d8c4708c601a4713407b810a000400c80170f9601ec70e40858032005c000800b010e106c21b84330a1a48b48fa80d1255a0a6404e809518c230446128085186d0276a378016810f005ca3780170a1a005c948809d07b2005c3e580a9245a47d495684090756021c04ac00b0b4a0dcc00c8001114a0a640498165012a4bac48b899102ea240204ec0170032012c000800b0b4a131c2628141028a19ec14c87cb23ea22941b99053255a02546308c3718d617ac29d40958032012c00089570f0e457445140878032012c000800b18c2522c61b4085850e00cc4be91aa80f7109c005404b802e00042258093009600f471c87cb0a1a3db424783f528ae388469b8c4b015e021c715404b802e4ab400b80010016112c00c8e950f9648b48fa8e81053238041d682fe803351a400bc0010896000c00b8e331d4247d4a2b8dfb034e31dc1bd8e7a802f00040058003002e00646398e2f08c647d47458a1f1bed006600b80190006515c0258c44802f0064000806d002e0a64025805a802f013c000800b0006005c71791f5140237da00bc01900da012c005858d0896000c123801700a7082c81c4017803201b402580030896005c70d8d3111be4574712404b815247d4001850715d6069c93b92ab075601ec474800300a6012c6f6407b8016000c6298c3518f226dc62f404b8016000c85189ac80330064000800328ae2d8471740198006006402594af1889012e00c804f0272002c00194af25e2261200cc0010016112c00180191b5e308c28392ab034e20848518da68033000c00c804b00f647d4622407b912e1cbc39887250e9601ec02782210086053400191f501222ac4698811f014e00b407b8f7503160f3a025c001000637246fb8c35015234842b19276803300040058003003231cc0d3808524ed00664bf800a802f000c89180a91c35003629793e923550006006801707de002c2258003224600640008e7b06ea0554175800100320034267844b0006024c243848d012a36ca000c001002e013c005838d002e000483087350efe002c4cb82310032003489185a50006378c55889a680330034000801723de07fc4d9800d0002005c77c872f0ede47bc0ff91230016112c025801917c637a202fcb950015012e00691072246000400b804f00164c2c1c680170896368c1ee8e4a802f000400680b307de002c2258003224602a400b91ef02aa07fc7f687330fba006430d8e211472163401d88a1020e016a00cc15500023fb439787a31e0e002a00bc00d0152448c000804f07de133c005844b0006024c7198e1b0b1a0dd477c872f23921ee46c2848701290006000800d0016112c89180a9002e050488392791896306c620858d06ea4724956924e802f0034054912300820004005844b000638cc70d8c45011a017c04e4001801a448c00681550016000c00b804b0002317c23189611cd90006006804b0462002c2f783ef0b4a05048f7927903fe474c0c4800103ae313c00c8c308097112c0018e7b15f2319200bc01702aa024c2678165049a002c22580030096091c48c404b80160dd4006815507de055c24382ea803f10dc0ff91f8802f4c14006c00b001a005c02592bf01a204f4065801f0f9603046208c4f021e03360b08c5c8183003400f87cb0196012c068800b0b4a03740878e19076215fa00fc0cb002e0034025813d01a24afc00f844b0f96388463280c11c95032e006804b01a24afc00f844b021e032c0668c4b046a38aa066c00d0096034400b813d0196016c087801f006a1444948841b257e002c2c6817d019a371c6218043261207fc77c80f3025a08cc2b7872e819b0334005800d0096005c28880d1027a032c02d858d02fa132433d92bf0ea630b2066c00d0096002c021930903fe399a065c00d0096) (ReplayFast.packedGroup 6 0x515c96181ff08c60d8409b814d053207cc1f4842c86c300640738463091213f41f585a706c203ba1f5c3e1258607fc2318e6702dd0f861c8801901ce49e42318183027e04d41f043918032039ca2b9279258607fc231858d07d60fb424483ef01ba05541bb938509fa169c1c843ef8032118c96181ff28ae24941f5c1191cce053200cc0e728ae0f1c96181ff24f2118c036800b002e04ec0a2801907de0fac294811887d714a49c48168803301b4005881307ca49e409d8141078e039c00b9457258607fc231801903ca09441278377091a16ca00cd27900da002c09d80e7078e0064a2b92c303fe118c2c683ef07d604640a6803510450fbe1168e6703f50fae03680e7078e006496181ff0b1a1c7c8f0875081cf01b4073946f0015039e1e392a50bd61694961821705a202a410d945724f2047c0ff806d0b1a16c43f98f030dfe3e7c08c833701ce09421f0c0dd02d208b40aa837707d24ff21c8c22d027205a219cc3c31e261494911841b24f2047c96181ff00da16341c894572246002c1c583e106720faca28862287d74a94078433986722d8410a824b2a2604da1f0d279023e4b0c0ff81010fda1fcc7858f03214a384c04a43df87ae17bc37784d70182118c4ad819687bb49e4231811f24ee03740a692230836263c3e5800a87b301b44ad43d78dde0f5c1da83c303aa0304107852b0a36197a1ebc6ef07ae0eec06043d78b4a0dcc377824d277e0374231879a879f04fc93c43cd842210c21dfc6172545003e00793e6874b054452243a1891213f445d439d8a523c1c2fc88ca87274ddc04a438f840e4ca21c5c8cf28790e1e117858d0ede104c2b743858e3e054427f8fd487070fa41d686dc86ff0ecc8fb437b845623420a5c0f30ece1da439f8729017e001c0a5405589fa1c7c0a8805486cf0f24507435d805e015a000c00113550d4600088cc86830004461433d800221ca19bc0010f890cd600086f28667000433c432b80021e7a190c0010dc90c7e000854c863b000461f42d180020b4218cc001168d0c5e0008b48861300045a0430780022d12175c001195d0b7e0008bfc858300045ff42bd800233da15dc001194d0ade0008cf0856b0004673429380023332148c001199109ee0008bf084ef000459e426f80022cfa136c001193509ae0008c9684b3000459b42558002324a128c0011929093e0008c868497000464542478002323211ac00119e508ce0008cdc84630004650422d8002328a111c001195908560008c9e83fb00045f641fb800232920fcc001167107de0008c9c83e7000465441e78002335a0f2c001192107560008bf6839f000467641bf800232c20ddc00117f106ae0008bf2834b000458b41a3800232d20cdc0011965065e0008bee831300046444187800232aa0c2c00119f5060e0008c8e8303000464c417f800233fa0bec001199d05e60008d0682eb000467c416f800233520b4c00119a505860008cea82bf0004674415780022fd20aac001198905360008cee826f0004665412b80022fea08cc00119c9042e0008cf4820f000467e40f780023402077c001198d03760008ce081b7000468140d580022faa066c001197d032e0008cbc818f000466040c1800232da057c001197102760008d048137000460040978002338a04ac0011975024e0008b14810f00045a6408580022d0a03dc001169d01c60008b4a80d32234854405f87da046202bc5f90fe1013e35a83ed09fe5222025c01d008d007e01681a2803317cc00bc00b1ea6005c2f8803b0a22103a00bcbb1002e00ec00c86b10002332c95f816500020e4466285110002384466383ad082d006600080170076332c1f6828d0722331470880010b96331c2a58097075a33349d2826a802f000466583ed0b961b2c35a850d09fe4afc0b28c9f02a206045258c8b086e29ea005c00300160034000919119910036000800b2322003491a8cf6801b0004005919106c633ec2f691f5000246441b18cfb0f3e02a45b08c9319ae22b43cb400b80022fe493a8001000631145fc83f9001631a433285cb0a0e31cc2898c79112212b2005c00126962fe2001c003232217cc12685cb048a08bc4a64003800617cc00b400380022fe462f85f30006002c63a8e6718d2019400692aa802f00045fc83f90b964d7c2068c69001a152c03189a4801b00045fc800b18ea000c1268ebf045600343ab875d1ef2200c78294f118be060c634400d80022fe41fc809f001631d4126800d25e6418c61a80cf03d20dcc48d400d829213e408f818506be144c63c400b8006002c117825f0ef61dbc7098f1b1869002e4a4835718a6088c78c400383fe4b0c0ff824d0b963c6435e4001802e002c00f8b95003e002c00b824d0006112c00682470032000463b8c73165616341ae8c690f7e03e42a391511845007e00c800d002e0004005844b0006007c63b8c5f18e6237c4b08c68803f006400680170002112c001801f1d4239ec28383f511be448c7478d61005a1ae424d88ee803f005c4d98017040a002a00cc017001a0004005844b0006515c2318ea112c23a2a006c0190016003400b8057018e151c3df87cb0096007c118804f01b6390a027c019091e002c00680170bde015c4cb804f0f96007c1f8814526164cd42848dea80af0064005844b28ae1f2c025801f002e024c59180af16e9))))) (q (q (q (ReplayFast.packedGroup 6 0x3f940778a5f1c221932029cf15260a0a441628214805f076c11785cb048a08942c14009805e14b41d981dd24e629d441d87a90f42002400387691d8a0bea01fc287003f052c1c7400f807e06540078339041e169444e85251e260b4200cc03303b203cc8d9801e801f00fc0ca8001003216942e5800f04f6014c07981e90a563dc40ee80ef01ce01148a282d911be117422b813709fa2722073c15506e60882029c00f0496014c891815480a7003c1258041007e006413d8053027e0e44048405384d25092007c00109461634054800f00a6060c0d383871e22094412381ff09fa4e4431183b503c9014e007803f0002128c00c858d00a604041c394af033a046428392ab01cd067611684cf09fa1b5ca43804f02ca21b40b6c51302c10406058858d0032000401f800f00a605a49af82168163163400c8001007e003c6c980538946055c0d383871e2204ac19a81ff09fa0f04311400f815200fc00080190a5e003c06a85e511b206aca5781fc801f00fc000800f295e014c09780f30842179413c819d0f4e03c47818aeb214a0a62029c00f295e02a400080b1048d003e02980a90002093c097800e80a7000401f852f02da0e0405481950b4a2364029826d0e8e2b9a029c6cb15d6144c029816506e60e92007c0a9007e000400c824f01e610840ce800f020105b627e850100a62364080c1f315d60baa029c0a904da2bac128403f80021694080803f02da014c0d181bf03ee02a40c482d111b1014e0b68019007e0974080800123ea055410a805315620dfc1254053a3ea00fc080801900a609720b6c03f02da47d4000810102aa53dc02d868900321d4c12e416d803200fc12e81010002068c0df94af0f2202c63448752807f0404058803f02da415c0b4416d82da000201fc03f016217bc0808001003216340d5819702ae04c434483570422542c0218f8d0fda1fcc3fb812b1e161e543c0822f07ea16b4188825b077a062c14281d701aa38540de403f8162000400c8351035607f401f950a86a3415c05885ef02020d8411640b182020f341a88ab100020064058815703fa0f5c06a40b195624bc4021824d0002128c00c85cb0162060c116805502320fd41db80dd08a21efc1dd875f0a7e154c1df851720aa3e0485040b1956200040589101049d02c600080b107af14a446c40b19562010c2e590a3071a079402683f3077602c21a8c10100320d421e6c101003253dc1a8c1a320ae065a080c001003204041a885ef079a0ce40cb8f130a4a081411787ef1da50f3600084a3070e0064a7b92f11562047c1e69519001f42943e687d11d8a003c39e912b03fa007c12743cd823e011400c83cd0b9604ac12883b701e605348a282d908ba091411788f8879b000400c83cd03fa122c00c85ef0b9610bc46f852503aa0ddc1f491ac879b17bc2e583b7078210bc46f92230a4a07ec0f2841b014e007c41c8740876f0ec4377435189460e1c2e5825d037e53dc5588215049601548ae8351026d0e1e0548a5b1315040600080190b1a040412e838703363c440ff81a7292a02521c3d1f500b647d42f580010b1a172c10589951f1a1fb409b87ad26920d4646f80ee84bb09ec8fa81968203000400c8101113e06aa080c101000105b60ef83cc820317bc2e58205045e227c0ef8b9f053a0974008816f0ef244ec46f8298807f05b43f64001807e0d4414885ef020202bc00585cb07ae025c1e09123085e488c12a841b005a03cca0b81cf076e042c3a482bb29ee079c0008211025a0e1c3bd43d786a2002c01f8291020202bc1eb94f7142a079a1ebc35107b20f5c12a43d986a20aec01f82910bde04040578ab11f52079a1ebc351001600fc14880f315f63c1a1b0cfa902d10d461b08141028a04ec1a887cb007e172c02983d7045a05a40c1835722ba22ac06e83fb02310f5e01f87cb06a20d840a2905700a716340aa805b0bd6014a1b0c3510f96040401f858d06c205540df85eb2072010c980436186a21f2c08085ef06c2068c98581691f520a74116810f01b90d8608087cb06a20d841c8c1ff28490d86048804303460ecc1ef43518f96040401f8019032e09ec0ab930b035608bc501433987560f5a080c03f02021f2c00c833902ae09ec07d92ad03a90ce60ca85a50f960dcc00c81e90a5607747b884d702aa03bc110c3b3077629c2080c03f003206540f485eb0b4a172c0058291019e3dc410781cf284a0eec04b92231e260f6489182d920f6095422d845d0a2e03cc4e8856d139900fe01f922d04363c4404b91f5015e002c1d9948a807f006401f81010442084c19c800b255a399c0ea4339807e088410994250201088601f8019066a079c95682179ee205ba01fc03f23ea00640cb81a3015e4ab485180c0820300fc00c8157012e4ab4073cf7101b900fe78881ff23ea02a41e087cb254a10bc057835103ce061412a85250bda00fc1bc4019a586006407382170671039e073801907863c4c2929223083649e408f92c303fe01b42c68101002e016c34485b50fe63c0c25a84b70916122427c8215162604da080c01907863c4c2928381258607fc03681010fda1f6437a83dc81cf006496182210671006696180e707220f8400c82212a1a06249b9824a80330e4400c80e728ae4b0c0ff92790b1a0d8409a82510496091c2f78f8c86c30f841ba801901ce) (ReplayFast.packedGroup 6 0x14e03684cf066205940548d39044a014c0f3819b00b608c425e81d902a2195a029c3f71a720cc432284cf02ca02a402982150522054417484bd13e1014e19880530282365415d84f91ec1014e1ab83f71a720cc4322822500da133c0b280a90b32012415d81f703b2143421b81e9099a0dac4fe404982a23f4a017c00302ea3c540c04013800600bc0c08d39002500be1fb84cf09fa0124017805d1a72014a02ed18d01a9014e2cc83f707c6133c054833102ca0bf413d867703560d5c0fe81ab0c8a0ba451e8a3b046e074a024c131024a012418f8331048d01262cc83f707c649441138d392a02480c7768259049e1ff431a851721a900be01884fd0b321224009822707662962009c4fd09460e04267800300264c14054802502fa088c7b08232804b4c1415940139e360e0400181810312091c29a85d5031a081c125918503c9000e0098003015247d410f85cb004a045ca34896702ca254c0178189048e093c128826d040e0544343402f8006087c012896728d2004c08b91f5009200bc0fb8095009e031a024c0f10532013c118402f850e081c0098003004a045ca348165015247d410f89d9218648d412685cb145a1b641cb805c804b000c8619235005e00940ab81bb124a53ec0954025805e000c8fa90c3004a068c07985d520d20372012c02f000647d40798025015e175483481ce804b00bc07980130006430c91a80a923ea087c2e5842129f6175447180250f3a172438b851304ea4b3c31d8f5f13c500be0098003218648d405491f501aa060c0c4886f048d004e0019235015252bc916801301aa0954127848b0baa1ed40f24013800647d40549235218652bc916802f0026055c0fe81bb0a5a2362009c00323ea02a491a90c3295e48b4017916b0056004c116804900a653ec08c4053809e05b2024c003218652bc116821f269e1e7408c8699009e0582009c37500920aec0c680a729f6175408581cf0e3e01440094049809247dc6ef94fb03e501261d583af0816103c1f984f9039e1d0c0fd402f832e068c0c481f706fe02ba001c5cb00a6000c12280e9014a03bc060802f0312012488080ae80930624351814513fe4a0c04a816503ee04844f6402f8006012407485cb048a00bc96181d904020402077c0a501d200bc961800301de0122080c1e914a103be2e5824501de066c100822f126d03be2e58245045e080c1ab8a9514e63f9452889d503b203cc0c440a5805e4b0c0018053009234e4052822f0b960914077810101eb3d3480d40a58062077c8ad80a481df17cc55440e9805e3c62060c22f009102d64e989cd0ba6273a052c3570b1238440b74003809200bc96180a51a7221c48f7800303fa06ac2e58245045e080c1e882e907ca0f2454940a5809200bc96180a50356172c2f98245045e080c54b40a5805e4b0c06a81a500a601242e580a5008603a498594f7000607f4492812b07ea0e0c0ea83bb08a21d7a052c02f2586014c02481e9032e076c29680a500060514941850d0c5607f40958165024219dc4f540a5805e4b0c0cb805300923efc3d487691101014e024802f2586014c0ab89bd09ae065a029c049005e172c0298d3910e2091489182e302d208b4101938905d2046454983f50d9e0bc2029c02f258602940f4804903be172c12280b5008a08bc26b818900a603cc16c914508ba270a05ac24505c6068c1008a50814b00bc02185cb00924b0c2f981df053a26f4171830901ba164c07483f3077638443af816108a20d7c08c886904c1012602481bf014a26f40aa40a5814a0a4401792c304f60ecc8bd824b1a7221c410a848b016a38443da80ee816b00ec1b7864d0be225da052c049037e43e4021802f258609ec13b803d23de0514161930901ea092c02d80a502aa0854178915d06de19341d982e901de0eec5634049805e4b0c13d803d0b96012469c824b016a03bc1f980c102aa01141da92231e260b64150814f0a620cfc14882150d9e015409b40c1816a03bc024802f2586030414882a1028a1a8c00a8291032a09ec13b803d0b9607a40ee852d07660eec286827d204a29c42a990be8183012469c824b005e4b0c880827a816b00bc05a4049805e012407780b5a58652cc13d404980b6081c0ca802f258609ec024821510e2092c19e80f303d2077452992eb138101261f98593005e4b0c13d8277007a078ca5b824b0ee61d3c9eb81370d9e01241d3815480a7065c14e80c0805f00bc1e3802f033a4c14029806d016a000c113840b07ca0fd40b8829907a207ca0b8c053005e118c113822507ea075c107938902e1083e32881fa83af066c0fb938901290676029802f00da02d400185cb08c609141129277033a03040c48095045e24940d188011f8d06760178225044e10fc1b18053005e172c2318245044e0dbc3268171045e384c553876f050e1fec37a81e482e319440b740b580a6172c11282270a1a02d41b785cb048a1934117894480a700bc23180ef044e08940df803903fe014c0aa83c31f8e05c484e81bf08c603bc02981550a960cf431f895880a7063402d852d00a60eb419e8ef4829717d4570410183be26d2002c3b3000900be2e58245044a089c01781bf0336065c1ab822f128a29cc4e540e789ae016a017c22503fe00bc13d81e9083e0554891827b03ba0894113824b067a18fc07989c520d2)) (q (ReplayFast.packedGroup 6 0x4ea708c531bbe313a004c84308aa15643fe40038012004c001859907ee0f8c2438019003611345f2802f003e06ac14c81e702d213f40978b90805f540c001401f8006166400d844d0a6a0024096800307ee166400d8be5089a006400980b31e36007c0df827b067a04dc148815501e64ddc210837c803f000c1fb859900362f940098009003e06ec057802d007d007e1ab8009025a000c2cc801b089a004c00f8197012a068c1c980f309fa3d0200fc013001200cc143802f003e055a017c06f0011006e00c80030b32004c004801b08ca069c01781ab03ce44040b4402f8012004c00183f70032006c059859908ca051c87c8bcf005e04b4143804503fa09ec0dd80a706ae08341748068808b0024009800307ee006400d80b30b3211940a390f9179e00bc1438033008a085400fc1d9003d0116004812d0026000c1fb8019003602cc2cc8465028e0f8c87c8bcf005e121c06f83450e7100be059819703ee06fc0cd80f302420d5c2cb8fe506cd006e00c8013001202cc017801b21f22f3c29290eb008a065c0fb8095037e066c0798658808b05940598045025a0a1c4f78049137223c2024cfe5141619340bb8513141901160b2805b035608c414c81d901e604840a881f101a6095c4fc402f8032000c00480b3097a051a00dc019000616642e083f70b323654421801b039900660228003044e3bb429292030d3e166440583f707c600240178019009215ac28b85e109be4d3a024c1f911b2021200cc045005e0e0400c8003044e3bb42cc880b07ee213c1f140458006089c901869f1dda0fdc2cc83e324a211344f090d50a2e2da2017c003044e480c3488eed0b32202c1fb83e324a200bc04280970f32409c022402fa9f60124001822724061a442cc880b07ee0f8c0049027005e011600182271dda540402291451779012600182271dda149490186910cf61664405950107ee0f8c2439251002600240dd8093025e216c0ab80450f32211c6958bbc8033000c1138eed0a4a480c33d8599101654041fb83e3090e4944009800921f2010c8fa85391f4e087408f84970032055c42d81ba803303cc00c885b005f08b402a81188033042c148818510a60aea001c0130012000c1608019010e057c017814500b900be0018049019a47d40be80130582077c0018049019a47d40be823306ae089400480b30032080c00982c101e600bc05285c90a6e06cc7a18a56814b0a6c76a82d51381021e0018049137a0332024c0190006004c16080090092089c0a2817522023c440af40498006004c160800901e6065401780b3046618a4975905325760a5c14f82a50c06081c17782f9043e05f40ec8357138d00660018bcf02fa43e4066800900260b040248233044e0062024c003179e05f400982c121f203340ec802f050a0024016801e807f076401f40199286057c024817f003205d4351850d25061334111841b0e910066097842126ee1f44392873d0031012611380031286057c00982c10012012402ed10102e90126286862a805f000c00982c1001200bc11982270f864a7c78881750272057c1bf8222805f000c78d80cd00120a1c017817d043e3cda017c0031e36033400982c103b20934004828703d2248a009c00900064b0c93c923503fe0894113811f05fa05f4066823300660a1c0c6802f0092004c17381db033e1d843b38f0b0f2a07d4185830f04a60c12024c2fd00064b0c11384630092057c7e390790786103c967846d0286120a024c35300064b0c11382fd0466002411280cd050e49e408f81ff0072012429283790ece1da43ca87a906163efc17481752326088a024c00300124b0c112822705fa00bc1199271019900be05981908027004c7e3926f02bd004e2df86208013004c004859907ee0f8c024805d258648d45e39345044a089c6ca846304aa042c04b80af08a6079c265850b005e14b432282bb17c219341748ac880bb012400483f70b320f8c928805d08ca1b3c27282c704aa021415d81bb050234e405480af03ce0a440ec835705d20fdc272864502f607a40178a6480bb012400483f70b3249440098251021604ac69c80a906620cec25e91ef053207cc08c90f9014a191414a81e905950126004801309460124128833105660124009912304a1014e0c180a902a901262008008805f0fdc2cc836f03a61bf41a192528013004c001808702fe060403883f51a7202a4583823302fa088c1ab81232246057c7da817528ae0b0400481df019a08941e4820305d22a7c07a8a548027000c009802f02be448c0c0402f8026133c0178d390662448c1a082fd02ae0acc251805323dd00be2cc83f707c6494400984cf0306096486193450a72092c0c481db03d210bc189916304da093c0b285fd02a228aa009c013005e0fdc2cc84cf00ba095425e8be51016093c0b282470c8a048c024405d9a72017417e81ab1a720cc406084cf02ca02a41fb859904f606ec33b8357097a27cc286843706d61332060c11f24f206ac09181fc80bb02a469c83f70b32133c036805d044a014c08f80a503ce066c02d81d90a1a10dc0f484cd047e14b42df836b0c9a29aa052c11f044a01b419880a907ee166409182bb042a07dc1ab81d90a1a10dc0f484cd0a5a16fc1b58a6a80bb133c1988165015234e41fb8599240647bc14881e705760d5c0a8836b10ad) (ReplayFast.packedGroup 6 0x55c1fc8591295e543497b81391882302c618808b002a0dec050401182ae0fe4206850d012a313c0088c6502ae317c02f8c6309b2310410183f9006604c40048c1f03320ba43c9830d1086319a004c26707f208f424f85990012210c5da4095a696055a02fc03318c21644105809518ba017c7c640958b2200cc9c88c6080bf0044632815702a617e4620404f840a16443a39074806700442008c648023055c0558c4100be002c008803300fe307c117810d15d6319a019c01100be002c0558c4118c200cc631858d0bde08447c6403382ae00cc0279274806700440ab8f1b18624c14605828705e602ac62083f9014a07a42f981db17060da41698a62802300ac02f800b189e00440198c6109120fb40558c410b96055c97b8c312816279c9fc403382ae0fe403f804f08110046631815700660044630807f009d004602f800b015631042f78c4f07da12240088c1f260a4bdc09c8c0b186204bc43193f88067017c0058c63189e02c463083ed0912004427e8c1f189e017c00580ab18824c1497b8139181630c4097885f27f1004602f800b09120eac0ab83f90022052404a809e80230fb402f800b0b1a02ac62092f72a1a30c46058033025242bc82780110ec20682058c3ab0156310463185ef00be002c2e5815707f202c460f848b25ee54346188c0b0252029c060814902121d44723871918ba152c1dc40c1aa1a302c0ab92f71862017c00583f9102a027c62e804d06ee0fa48ef40b1a00a05745c4834b01461924121405f878a02c402f80ab27123102058c4cf00be04140ab80ab0b96313c0a2808b002a004a02fc1570156310460f807f232645dc6308043027a30c402f8c66814b02940558c410be6404463340a58a260292055c0ab01624d3a05ed0050ce62e22058c5070157029428985d502ae0fe43328c610b9601ac6338c5d0b9612b2052d27502ad02560ab804d00ca072a027cc1f0a0e318404a8c410152302c0278092812b307c04a800b09f2024c0a883ed0bea1ad4027878518161f7ca8687e1261e313a04ac5050a223c546308c67009e302a049c51318cd01fe1fc815d200a1ef435d80a280f700cc02b4071aa1a01040548b9880d70fe4448403d944a2b7c9898aa4804f53ec035803d049a009c1fb86190c2a182415782ad054649d48c6840b108617540f683c108ea0bb42ac807f0b322bfa035c03d049a009c1fb82af055a0a8c158827f05060c1c001918d063205ac04981ed0bf2077c515828902a213f40fc8a7f023a144c1b8900300f6388c249403d804e1864157806b007a0e5c137823b240e156401e802700d60e5c137823b0c2a0ab42f1884305d9009e013807100d60e5c93a826e80e3009c93a824d004e0ab430a86c9055e0ac41838071049205ac30780950be613f41448a37149a17645274095849a0ab4157824900e2183c2f98af515ee17645574027855a185436482a30a260254183807100f61ad4013826f00d609341af83711351025628982ad0c2a1b241fc80b7012a2f0c5f38397231a175459a8d411791025604a839b007a0e5c1468b2323ea02a45b68b570baa03cc8348bb2812b144c15682a3049a0dc41fc855d0ae5009e1cb802706be052a043c16f056e02c411a408587ee0fe41fa84fd00bb05fc024c003001e041a022c0a7006a108497090f7018900be05b80028057000c05b800c80430d3c196400d800600342ce83f908f617040068f1b2411003600193530019004e1fc88311d7d00360068013008a3c6c010884103d2133c02d800324ea24c42fe8ad48043000c42c88dc802700340018f1b0026166414c80210056016c31280a9011200bc69d8e4b01e641a42ea8e42805f0e849398abb1a8500ae78d8599008a00ac2448f1b005e0fb46178355189d01168c88002805f000c5d48ba7294e3162015c02b1c960ecc8e78ddc805717cc49d40219e3616646eb8e5d01ce166472e800b1e36375c0548d3d01e641a42ea8e4e801b000c78d80130b3616642c583db253e366c09c80151d7e2b9404f814929f621ac36482a9057203ac0709187081a102c33583a90756366c015929f0272047ca7f8d39044e16940f5836504e611d41a983270b9214941208085001a00bc3828d611ab2345c6a792a1004222fa017c05d008a01240178ea880bb377c02e8c651d1200be0798384801b02d401780f300d20032017c0ab005e356c0b18d62810b021c05a80851ad200be2f8802e810b03cc00680850dc5021e7508d671b722364740408591b23182034c0ab1bbe02f202ecd171bbe368a02ac05503ba37ea02ac1dd13b501266d38db307fa36d2022c00d066500be5488a8d0d9a2a3a00dc1df1049004e00986070c2e00bc00d403f905e01840b38964805f089c78d85410b85006e00980031e3649d428986170c0e1db4430401380060fe41f180130036000c1fc8f9d24f248d402c8fd10192044c418401b80060fe420680031e360fe41f180130036007c42081e9285e016c283851308ea1b041b780f10bfa124a00fc00307f2087c20685c30b8a144c7a3401b80060fe494f8d9b02720054250809f09c24d3a00cc00b18ed004e00183f907c63654009929f1b3604e400a84a117be027a009c0031b2a0fe41f180130a0e1282009c00309b2016c76683ab1b2a3c6c22683cb260a0a6423b81e91082004c69d91cf1a35))) (q (q (ReplayFast.packedGroup 6 0x1bc04487e514c2311c03f8c1a80df013c019803707f2004497b8c2d0a5e01bc00a93c90141024e0198037009e00441d580292816193a01bc029009e0044019809900320fe405491f5006e0224a57821b011a017c00a8ebf013e08ac0a4809b075648c427c8093243a3cd204dd3151e02301201bc09923ea02a4014801900220bcc5e080370642026c5758925066d00de2c6868906ea00dc29785e5042620b49f587ed07564f9c93b8c1081370c8461e820b084204cc1c54099a6a6013a04ac08f09820a3a014c04f080a172c0088033012a022404c92110142027c1158149041600a460393051e2a306c2a181c1063900a60198591009e022410581490166026c43b831d0bca108461692f300860f5460d807f0222311c01484fd03162bb204dc033009e02248bb8c1b025a0f5204cc033009e004404a8089080a0054032808d011607fc08f85910132310c29483ad0136301c01a93eb0d122eac622409b80664c1478a834c8133013c04681ff006602540448405015247d476683ab05fe0c8401a852905fe16449f58b670d1230f4815832a8113022402d4095809e00cc97b8095185a484410d92c6812b013c202852f00de0054050822b1e0201ee1d58ecc80df5434019808d0116086c0a28139188a301c46c8c1a809f00cc00182df04f6029412e8ecd075608240c6804f002214bc17f8f0122f20cd41158c56809f540c05240338066143402783ab081d013e019804f0f96004478d8f1500de0b7c9cb80d480df00cc78a804f1e364bcc09d805f0f96004408f92f707f201ec8178035205601ba03dc04f0066010c04692f302764bdc1fc83c900be3c6c126807306ae070c1748848809f013c0199353032d00ce027803300063c6c1fc807b28a630f203dc0331e36013c61a802f002200ac1ab80d30d0a14042fe807b180a108401a92370b2a21d43ea85790ded01ee280802b0d0a000c1fc93050082017c046848b03fe06649194033809e025403d8c39186a02640198f110782069c21780e903fe488c61b8525133630f204cc04f00f630e404d950d180a02ec61d8843013102ee01a85290fd6376c7088c32813730d461c824d185e1c74344835701ce30ec2c685ef1f1a30dc0bd80ba80f7093497b807b18ea0064629884306ae10ea03dc0951e324bdc126809b00e60d5c06f8c7b09fa070c64186ab06de1a1456c807b18c60f0444c842f159e2b8c0d8858514dd01ee97b809b00e602549a58c6d0386320c34280df18f63c640ff92f3023e21541748c27260a01ec1d68e0a81bf4bdc04d8073012a4d2c6368f1903fe4bcc08f83f900fe017c17481990f260b141868c811086320a04dc09526964bcc08f92f707f21644a7d809b28a6037c03b939118e1037e12692f7012a0fe478c81ff269653ec979811f0136514c35583570d1217ec01e409b8b220a6462893670fda1f3437f80e92272004204ac04f049a0b7c0dd8197014a4bdc78c8843035616240ff86ab06de1a9c04d85910bf614047c68ad90a0e04aa03dc0d51826303c6048c0d00fe16449c88c1080df304c6048c170b220ba41ac404f809e01bc9a9809480df013c03d806f014a0fdc958406f80f6395c027c04f00323b34027806f18ea01ee1e093650021013e02780df0022222c03d40ef874231ea06fc04f078201ee7728094809f03bca8680f520c604e402f80df009e01ec60b40df81ea03a406f40f5802200dc29780f507562a6a07acee501bd03be06f80ef00224e6c1d58ee481df01bc0ca824d19bd03a62898b1e81cf210c11486ab06de2a8a06fc0a501be06ac34480e7002214bc2f280d5260a210c02f809b091617ec28088b281cf02941fb806f032a093483188e103d217e40ed8a8e81bf543403d80d480df0934001802f00dd034e015811f026204b478f8c0e80df0034179801101a6037c0378d950baa141c004805e80df034c00c805f260a063410691cd075a01bc1d5940b1819037e008800d01a60fe417981050792037c082800d05e63654421850705660dbc0a394d481bf0fe40c6820d003206645cd40d3831a083472b83ab2399032609382e90dbe147a062c1dd03be371a026c04d28e9030e21a802707ea123c1f1811509610306a12800a817f393c72e8f711bad02c6001807302620af2055c52b0a5a3a1a03bc0c11c0602c463f81dd015635a401680f3018a03c40968287071e1d9c3b4873f0e5202fc0618007083601dc1d583b324463a0a062c0c5007602c463f80ab1ad248b41c394af1d463a0c1bf8dba818b030470180b118fe07740558d6901ee0fe412681e929c2038c08182dd124e0d5c0158ead0bf224ea060c0c123ea00ea060cf1b1d5a02c463f80f720ae02dc74140b1a32203da055c0ab1d5a3c54054950d1d46046c01d40ab81563a5c07b8bdb17b2448c741941918fe014478a8f1b004a380c86f8eae81574d2c07b40a5812a003c160409580060b7a02fc1fd00be3b92049c065102a49ec57280eb09c5017e0498c230756017c00883bb012a13e42898507185630949918ddf1806029461385290bee02a4a868c1b11663072052cc2100be004405480251e36306c61480fb1831025693a81fc81274d4c0fe405f816e07f2008c01105e600ac019c15726a600440ab950d1816017c60f803318c21c7c76287cd024249d46318c5f0a9e024a02fcc630022) (ReplayFast.packedGroup 6 0x3741bb83e70006468415a405f8092005c000805f04a205341d690c50f5213d400181070a52210c26a80f680bf122402f81e507ce000c135884304da1a04001826b06ea16ba02fcecd0756377a02ec68102c1005e00b80498c3e000200bc035002e025c12a8001039e0bf40088003057a3c1c3d4876924b60a448fa872b015d000600b800100ba00d400180490302003c13540498092057c00782b4809300141e3848908c649e4024811f08221f3413883750912036c4628234806b00d4a81805c806b005c01a805f039e0ed4766800080bf00d4a818005010608d4001800f056d00d61e08ecd006a4892024c4f9010a102201ac41b002e0f042178001000a4b0c01a81b102e500d600b8001000a49e408f848900060f9c1bb8035233e036a01ac003001e032c01a8651052500d6001800f019609ac00b8001000a10bc1e0839928560d8c21f8073259e3c9404e82870a961a145624001800605d400082bc802f1f2c0378017006a017c125804900224ab492c81e48093012402fc00304d5012670b84a30002060201ad46f0022000c0378017255a07941d791f505a220fc0c44017a8de38ec0018017255a004407984a300be47d49168001019641a40434017800601bca3484a3002e004407980350776043c03a805f0002012414981870e3e0d243a640758a1a506c03a8165026e085401d83b302a2290201ac011004e51a401a807504ee0a4c09b84ab1e0e3f7c10a407581e6009c34687230e961e8c7838107062e1c7c2558186806b004402f80350946000415b94170525005e001806f28d2128c00b8e17257e49e40a2881307ca01d40008049030e4e24039407586ea036c0bf8223277608ca00bc3c70946385c036801702f901be0378003056901be007815f07ee01bc409801080df51a408c818304de143418483f7038a08b438f8ec50eaa1d3439281210db200b4079806f09fe0584a0d92ad075603fc06e406f9da2060a035c52b0e761caa034c7830ef5013619688828017002c0ba4005809a418c0268069001e000c00882b500d602a40208293012207fc002406b800601a400782b5002209ac43e87a71e06000c007837f030e108418c84a3025e4294024917101f20ada026c00300d2003c037826b009a448c15a404d80d2000c007806f04d602a4149801100d601cc08f8135030e01e4024807b0e4600c4007800303be505c1d982b7009a01d203dc0690006003c008806b00e601bc13580a9052604d40c3876f059101e61ba835709fa0fb49ce87570eba1d547d2874b23ae1dfc3e08baf25324f6c18085d70b9e097a037c069001e000c008806b00de440415a406f80d2003c001801101e602cc03984a30782488c03791f5034e4a94065863f00920274355828709fa1a144ef846f158101be1e0922301e600b4001800f0526505c15b88df05b2012422b845d048a13f411789dc80d7003c001813f027209ac0c3806b0836108491282b480d71d24a7d804880d3017c0088069023e05d40358233027e04e40c0822301e6029c1bf815f0782488c1c3841b02fa440c0ef817f00f2237c1d8823480d7000c06d868900d605f48fa8ab5019901ae00180db0d1217e4108839d02be448c1e09223173a060420d8489005a1e340bf872311be3fc411a406980be05d400180db002201a40be81df0bf201ac119868904220e740af842f06ae14949ba406b80be05d4034817d0022000c06d92f106ba0332034c00301b602a48fa922b20c6060406682330bca057a02fc01100be0604034817d0006036c3e5905702bd01a63e5815f0006036c8fa922d019a26c4119405f8022017c956823480bf000c06d87cb02be02a492c817c809f2bac1fc866504761034051936309ce25d2022c59d006500de2f9852d0a960eb42c387e90fce1d8c3d688851db500ce1fc83e28053030c34b850d28390066230815b068e028a008c033009e00a41fc8019189200ac78d802f185a004404c8c45040e00dc6039305183606643d0934b200e310a01bc0330032013c0148c491e3630b40158287013231140178011008a306c42c8c47124a377c03d8c4a803300dc02783f9015247d402f802b24ea13645e7821f22d60bcc00c9469205604ec4ec80150792025493f809e80bf47d4054804f07f200dc014803318ea30e4609922d15e203440c680891906309c0968287040e0d6c17480c906160f4c1d14037a3ea02a40148037002201bc0348c391826017c4634069809e0fe403785cb006e004433291f5015200ac93a821f081653ec28985d523720eac035941500d208ac350833680bf00a402787a10f4e3b14138873f1e0631ec03f84b900bd01be01b801100de47d4054804f07f200a404984d91872304c206850701dd024e60a94fb01b101be772804e806f00a4017935f006e540c64040378b9600a425180a9005e304c8fa8c390066013c788821b01120a1c31f83f920c62384332855b18da152c5628685015a320a014c04f016e013c0198011006e0fe40378093075600a404492f7028a30b40458015226a3c02049ce57009d00a60198037009e01bc008802918960fe40498c2d136e40ac01d4093802200cc01b806f1e2a301c01a80291896523478c406f806600dc02783f9188a01bc603950d260a022460d81b7083101be0498033006e31140278011218a1ea43d387751e06)) (q (ReplayFast.packedGroup 6 0x540009353000500d60008ee50baa47d426783f90cca007c8c8847500be00d42ad805c809f000400f8061009e014a030c00107fe0b3a029c00107f2199400f823b2422028c03089868047014c01140658002110c1df90270b4600ca011c00123ea16941fc8665003e46441268ee524ea53ec0118625245a0e1c00180151d7e484404f806f006a11d402ec3731661008e000801f05e602a4772927523ea169402e8381004601540018147002a023c75f921104ca0192037c0010cd61474034c4d30065019623a8373282a0b32011c0010b4a01741c0801f07f20bcc1e4927523ea02a4332806502a62054903886b06e614a401a80eb1d6a0a5c335844f0066134c25d902b00462b3202ec0011dca49d423b805d000247d405483f9003e464400890631aea347409180f30b2d017600082f30152007c9a9814680a700049a98003002a014a001c0a9003e000c046405380024644029801080ab4d4c00040539d7e08ac9d187710eca1caa01ac2a92259007e026801f006a01bc2174035800201d41dd83ab295e0fe4898801f0d5600d403f832d23ea017402991910022103402a806908ea220c36380bf1cfa3744060405d809a00041fc94af23ea128c0058053003e00d433286a70d5601bc03a83bb081a01a423a855b00ba14a42c78b030ace2c2202ec00100ea0fe401a801f295e01bc217840d08ea128c355800b065a47d4029919100ba220c6ec8dea80bb128c02e40759dca0002037d1f500be0dca029c001006a007c02992750002464400884f90a0e14342898e9f1d4e01a475285f107fa1ad41f68e8d12ba0b3c40a8547088a0524076910a80d300041fc866502a608ec05193630ab218442cf8b7280cf000428380bc80a700040e184a300a6017600580558002017c013801f006a0fe433280a9295e47d42059275065a175431486ab06da0dcc22f846b08ea0aac16d8641059a2a1c2ad823b2751014e00084a300aa070c00083f900a6057428380a3047602f2029c001003e00d41fc8ead295e102c93a832d00a5015625184cf009a015402e405f816e000202ec001003e00d41fc94af081649d419686ab078211d44418e8680ab000402684cf0946007c01a83f9232200441d98ddf015252bc2059275065a35b4029c6ab08ea220a026c1c300010126000831b00310116342868100e500f6000806102b2027a00fd4af0002011401e815929f600d41fc840b075649d427c84d90cca464401385d50a1a117c23583c10a2611dc23a855b150e2244024805d057e007c16d940f00be162c878805300ce46e411580a900560b342928f47009a01dc3698ea11ace1a1491b404d800200ac0549191002200c41ba83f909b249d428988910cca17542ad840b08ea11dc28683ab00aa377c1c494970099015602a80690da623d40798d6080d3358c75480f30169019e2dd85bd0c81014e00083f909b22244332855b232200441668f470152014c6a88e891bd61e2473a40538da6353c6f480f300a5017e000803d24ea0fe420591910cca00d41e0847509b217542ad804900ba0564022801f00be009c15f82db0066044c2a840458002127c022401f80020fe4a7d84d924ea144c448840b08ea15cc00f405f823e2f3a026cd271ab24a846b083770912081c9fa401f800249d4286851300be3cfc00f800107f249d428980f10032013202fc00124ea144c078803d02b20fe43328027006a464420583c108ea13642ea855b0092017422f846b150e006402f90f100ce18f484c82cc80cf19042dd828e80bf000493a850d003d0176155860d16610126000927507f2102c23a85130a1a1754a7d803509b24644008805d05561804305836d0d52012202ec001043249d41fc840b08be11ac5438027007a056401a8665093a078401982730b3a503c95a81b880a7077447a404d8c4216f417a4049809a01dc5e58be902c62f4201ec00107f2027c00a916a806b00041fc823902b6028a016c6b30a5251ca014c0290156381a014c5290a5637aa007c00f25e5005e783838d0f564fb4698400f800201fc97b8146801701fc00040058002190c2cd84030d9e123c2828f97004e00a2001c21b0dcd000602980170006002c0028001224602a4007945724f24b0c0bc817d02be05fc08f81ff0bfa288a001c00b002e001402984a30002000c05480492586036c04e82930d5601cc058927d03fe17cc342803c802f005c01a800307ee014c000802d013a00ec02e8ab126ca031a02ec09d007617e400584a30d4e1aac1b7864d15bd00b600584a3005a0a4c1af805d00220124355836f1fde01ca02ec2930bfa00041af83b300ba2ac48e780ca80bb0dbc4bb402d8002010400586810a5217dc8c680111e0e1ea43d384f51e0616dc0ff8091023e03f200bc0350006014c00584a30002448c15a8161002e05541af802d00220124469402d8002448c0ef8315005a068c558816880a7144c6ca800b0a26019c0024049879e000201ac0a9000100b600091230166014c2fc800b04221a241ab806904c5002e0058f150001002e016801105fa002a016c0012246025c00180a9057a415c1484001a9f6000200bc05d0569000601a805f0232012406e83e706ee005c24481830002000c15a884302c213ec34082fd002200b4028806f095e12cc08f80b925e61c6c0d1406f806a005c02f81190092) (q (ReplayFast.packedGroup 6 0xa9c4218000801b01cc0018357260a00346af8d6509fa006402680888033357c4b885130d5635b4022897a801b4c1401a803d001a03cc00c802505ba0b5c00a82f4803300c447b80158026021a005d4fb006a00740298021011a0024045800b026a032a005c021011a003c0458087006a00740298147022206bc011800a801f00d497b800f003a0084029808b028a04e4a7d88c10196064c28a400fa5ee017c001801500aa37e40ec800f10863a9c0088373005a17f4541400f80be39e401880071d4a003c74640158006543497b8035002a0064079812f11e602f448580248033017c0188018802b017ca8694fb25ee00c409c801501e60066692841f1a99005602f8003094600d401880150066006c1df88430b56007c00881df125a247c47a8029064611bc23986d4802b017c0018031002a23dc191832f11f6241c1af84a911fe144c74384211ad9005602f8061094600d405e80cb004a018c15282e505c2000400a83730ab20062019c003127e23f4191832f06520c6c05e896f131a25544b1802506be198417081d103b224aa018c1ff011a0084001820503fe023401080030082023c78c805f040608040398de71a4a051409c8df900c245c46f84027804602c2004c2a901ca038428a800903520332012c06d0205004603680788017002c008400980120042011c3c70021008601c8010803b0164008401b80be019200cc01b0005003e0ed8036801b00641e4400b80b20202004c05900f9000e2ea8002800f0eec05b4003802601b403c8007005e000ca86805b260a015401a83c9001202d405f80cf14d1002600580510012001c0018041011a07fca86805b260a00140068e6100dd003600290df058a024a005c0090006010404681ff000a017406292c880130ecc002400780060154003801300e1001e00283811b2a141c0124003809a00ec001800501060ebc0188007015214a42fb8b6700d6016c97b8076800f000c0028083075e00ac78d839500ed000e003800300aa53ec0514003800e000c02a808480070f9c0288005075e133c01a90ff0e461c843a587ad0e3e0e7c5d58051000a0ebc00380b300da0e0404a8003016a003c05380c7108601e405f8009178a3e82003d101000b017c00280a5001601fc003809d28de51b400883ab00a2003478a800f00d223ac66d400d800e0274a37801101e63c5404d4005801601fc003809d006a001404f946f0a1a00448158d9500760ff404c4005800e027425f80048017001c956809c800f0074006801d001600840a4804f012e0494011809907d2001c27080330b16413a003c00b003a008402780970046026476281492452001c3d680b107564132011c4010039008600e85071b2a02ac008800b0f5a4d2404c401d813e02840138021003a00e4061402180163b14a86930500b64f5c04b401d8022026c079800f00f201a40ee80d100ea11dc47a400d82f601fa005c0350016514c01d400b80161f34365800d014a52d404b8067003a027a006c00d29f6027a006c00b013217c441486b50ca60032005c4a3006a0bf4421803b001602946ca85991d9a00ac78d85d508ea141c41982f3026201e401282f70012051a005c7cd296a008404b800b013d00863e6801d8a9e047c78f812f0135004e78c92f30026210c05780ad00da3c6c02192f7001e3c540108035260a0f242ea80d100ea141c23a8015003e220c2ac803b0b1200fc4bc81ad036a07ba009c06d1e32010c007930529f6004c0688075003a018c235847708ea011c06b807b036a0c92010c03508f615143558b7b0d5a210c31c8023004201ec02580d2801f00d45d58f1925e64bdc0a3800f019201241458b770649012601a8f1925e601249798f191e364bdc01f40c99e324bcc01a92f7028e01240078f1b036a00fe01a80d100ea144c23a801f015e1aac18140178192022449340038006005a000c003007e0002009c00300260002062c0030189006600c800081a7000c4178000806700cc000400980120002068d2750001033e0018dbe819b000c0e340cb90d60002064c0030c99031e00186f88187529400040c19706000205fc003019d016e001805a8077000c01d40bd81c6000205dcae5000102e68988000816f000ca058000816b000c9ff40b1a4620002057c003262502b611e8000815740dc000406380c60002054c0031a69029e0018e30814b000c70f40a3800638ba050c0031701027e0018e1c813b000c70d409b800634b204cc0031c41025e0018d80812b000c6c24093800635c2048c00306d10226001836e810f000c114408580063892041c0031a5d01fe0018e1880f7000c0f6405980b2000203cc00303d101de0018d1880df000c6e740698006371202ec0031b8d014e04f8000809f0574000403587f20002017c001282a47542ad40238002000c0de911f031e20ba010c00100c6072475f401f8002160401080a2802b00042cf80688007013c00080150152000c011801f23220044017922d070e53ec74f8e7f1aca0dfc6db402f802a47d40548003004601cca7d8001003e46440088d651b6e3aac0f18dfe802b00048fa80a907f2007c93a802f001a2f3c8b5821f29f60052001c00107f2007c26780a923ea000c93a802f001a2f3c8b5821f002b0bcc00a81470792276404f902b24fe0252001c00124ea00041fc8035013e) (ReplayFast.packedGroup 3 0x2800100563c6c00182f303be00440268016800300040068013000b008c03a40018002017c01a92f72a1a53ec00388430012004400181df06e622bc0024009806a007401080530176022c046800926c10016002837311d6077c008800b29c224b405e802505ba2114014400780be4bdc1b98007005e01d4068802308ea0044166400b80ae3472000c035001e002c0008f15017200540218f190032007402980bb0012523c013401980260056007800d8062021c04680210006077c008891e8017023c9798086800353ec0058003001e01cc0188357001a000400a893c800300d406080910112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32523 : (runProg 6 (evenMask 217) (s32523,get4 s32523 0) p32523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h70 h72 h80 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s32523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1096 21),Z5083,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1998 101),Z6747,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2930 121),Z7559,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z190 u72 72),Z4320,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5403,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2272 108),Z6881,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3172,Z7761,Z3172,Z3172⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4745 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1509,Z5854,Z1509,Z1509⟩,⟨(R u16 Z2451 16),Z7166,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3300⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4863 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1712,Z6456,Z1712,Z1712⟩,⟨(R u52 Z2665 52),Z7333,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1138 70),Z5184,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2135,Z6770,Z2135,Z2135⟩,⟨(R u57 Z2950 57),Z7650,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4520,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),Z5452,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,Z7057,Z2325,Z2325⟩,⟨Z3203,Z7835,Z3203,Z3203⟩⟩,⟨⟨(R u16 Z672 16),(R (R Z4785 u8 8) u72 72),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1538,Z5986,Z1538,Z1538⟩,⟨(R u121 Z2532 121),Z7209,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3351⟩,⟨⟨Z906,(R (R Z4892 u8 8) u72 72),Z906,Z906⟩,⟨Z1791,Z6522,Z1791,Z1791⟩,⟨(R u101 Z2740 101),Z7359,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4032 u8 8) u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1195 u85 85),Z5270,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2161,Z6819,Z2161,Z2161⟩,⟨Z2998,Z7687,Z2998,Z2998⟩⟩,⟨⟨Z481,Z4620,Z481,Z481⟩,⟨Z1394,Z5636,Z1394,Z1394⟩,⟨Z2371,Z7094,Z2371,Z2371⟩,Z3258⟩,⟨⟨(R u70 Z715 70),(R (R Z4813 u8 8) u72 72),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1584 91),Z6132,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2591 u116 116),Z7245,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3418⟩,⟨⟨Z935,Z4937,Z935,Z935⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6564,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7397,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1226 u8 8),Z5346,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2255 108),Z6843,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3112 57),Z7724,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4700,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R Z5749 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2412,Z7128,Z2412,Z2412⟩,Z3275⟩,⟨⟨Z770,(R (R Z4838 u8 8) u72 72),Z770,Z770⟩,⟨Z1628,Z6226,Z1628,Z1628⟩,⟨(R u52 Z2649 52),Z7281,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3488⟩,⟨⟨Z1016,Z5005,Z1016,Z1016⟩,⟨(R u101 Z1901 101),Z6706,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),Z7522,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1102 21),Z5108,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6753,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2934 121),Z7566,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z4395,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1328,Z5409,Z1328,Z1328⟩,⟨(R u37 Z2278 37),Z7039,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,Z7768,Z3178,Z3178⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4750 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1518,Z5860,Z1518,Z1518⟩,⟨(R u108 Z2467 108),Z7174,(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4867 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1735 u38 38),Z6474,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2673 52),Z7340,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3569⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3887,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1143 u85 85),Z5202,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z2144 108),Z6777,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2955 57),Z7657,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4536,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1381 91),(R Z5538 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z7063,Z2341,Z2341⟩,⟨Z3207,Z7842,Z3207,Z3207⟩⟩,⟨⟨Z678,(R (R Z4789 u8 8) u72 72),Z678,Z678⟩,⟨Z1543,Z5996,Z1543,Z1543⟩,⟨(R u52 Z2553 52),Z7214,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3357⟩,⟨⟨Z910,(R (R Z4896 u8 8) u72 72),Z910,Z910⟩,⟨Z1817,Z6528,Z1817,Z1817⟩,⟨Z2760,Z7365,Z2760,Z2760⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4048 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,(R Z5294 u120 120),Z1199,Z1199⟩,⟨(R Z2193 u44 44),Z6826,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7694,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z486,Z4652,Z486,Z486⟩,⟨(R u27 Z1399 27),Z5657,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2379 u102 102),Z7112,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3263⟩,⟨⟨Z724,(R (R Z4820 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1591 91),Z6160,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2597 52),Z7251,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3441⟩,⟨⟨(R u91 Z967 91),Z4945,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),Z6598,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7506,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1232,Z5358,Z1232,Z1232⟩,⟨(R u108 Z2259 108),Z6850,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),Z7731,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4716 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),Z5776,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2420,Z7135,Z2420,Z2420⟩,Z3279⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1653 u80 80),Z6285,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2653 52),Z7286,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3495⟩,⟨⟨(R Z1038 u116 116),Z5041,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1970 37),Z6712,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2857 u120 120),Z7529,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,Z5141,Z1110,Z1110⟩,⟨(R u57 Z2067 57),Z6759,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),Z7638,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4448,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1347,(R Z5414 u120 120),Z1347,Z1347⟩,⟨(R u101 Z2307 101),Z7044,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3193,Z7786,Z3193,Z3193⟩⟩,⟨⟨Z645,(R (R Z4773 u8 8) u72 72),Z645,Z645⟩,⟨Z1526,(R Z5870 u120 120),Z1526,Z1526⟩,⟨(R u104 Z2475 104),Z7179,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3317⟩,⟨⟨(R u65 Z866 65),(R (R Z4883 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1760 u102 102),Z6486,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7344,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3984 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,Z5221,Z1158,Z1158⟩,⟨Z2152,Z6796,Z2152,Z2152⟩,⟨(R u121 Z2975 121),Z7675,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z455,Z4552,Z455,Z455⟩,⟨(R u91 Z1385 91),Z5569,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),Z7083,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,Z7852,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z687 16),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1547,Z6021,Z1547,Z1547⟩,⟨Z2573,Z7232,Z2573,Z2573⟩,Z3385⟩,⟨⟨Z922,(R (R (R Z4900 u8 8) u72 72) u120 120),Z922,Z922⟩,⟨(R u52 Z1828 52),Z6532,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2776 u38 38),Z7385,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1208,Z5313,Z1208,Z1208⟩,⟨(R u108 Z2201 108),Z6830,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7700,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z506,Z4668,Z506,Z506⟩,⟨(R u27 Z1404 27),Z5732,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2385,Z7117,Z2385,Z2385⟩,Z3267⟩,⟨⟨(R u16 Z728 16),(R (R Z4826 u8 8) u72 72),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1598 91),Z6178,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2613,Z7256,Z2613,Z2613⟩,Z3447⟩,⟨⟨(R u91 Z977 91),Z4949,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),Z6672,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2810,Z7511,Z2810,Z2810⟩,Z3745⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4272,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5376,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2263 108),Z6855,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3143 121),Z7738,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4732,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1498 u85 85),(R Z5785 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,Z7142,Z2431,Z2431⟩,Z3283⟩,⟨⟨(R u16 Z781 16),(R (R Z4852 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1657 u80 80),Z6390,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2657 52),Z7308,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3521⟩,⟨⟨(R u21 Z1044 21),Z5061,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1974 37),Z6736,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u52 Z2864 52),Z7536,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,Z5177,Z1134,Z1134⟩,⟨Z2112,Z6765,Z2112,Z2112⟩,⟨(R u121 Z2943 121),Z7643,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4488,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1355,Z5431,Z1355,Z1355⟩,⟨(R u101 Z2316 101),Z7051,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3199,Z7794,Z3199,Z3199⟩⟩,⟨⟨(R Z668 u69 69),(R (R (R Z4780 u8 8) u72 72) u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1531,Z5962,Z1531,Z1531⟩,⟨(R u121 Z2519 121),Z7203,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3326⟩,⟨⟨Z896,(R (R Z4888 u8 8) u72 72),Z896,Z896⟩,⟨Z1765,Z6491,Z1765,Z1765⟩,⟨(R u101 Z2729 101),Z7351,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4004 u8 8) u72 72),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1182,Z5234,Z1182,Z1182⟩,⟨(R u108 Z2157 108),Z6803,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2979 121),Z7680,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z466,Z4588,Z466,Z466⟩,⟨(R u91 Z1390 91),Z5587,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2356,Z7089,Z2356,Z2356⟩,Z3233⟩,⟨⟨(R u70 Z705 70),(R (R Z4800 u8 8) u72 72),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u27 Z1564 27),Z6106,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,Z7237,Z2586,Z2586⟩,Z3412⟩,⟨⟨Z931,Z4908,Z931,Z931⟩,⟨Z1848,Z6552,Z1848,Z1848⟩,⟨Z2784,Z7390,Z2784,Z2784⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1222 u8 8),Z5321,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2251 108),Z6837,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3094 108),Z7718,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z510,Z4684,Z510,Z510⟩,⟨(R u91 Z1424 91),Z5736,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z7123,Z2404,Z2404⟩,Z3271⟩,⟨⟨Z761,(R (R Z4833 u8 8) u72 72),Z761,Z761⟩,⟨Z1621,Z6198,Z1621,Z1621⟩,⟨(R Z2644 u116 116),Z7263,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3471⟩,⟨⟨Z1001,Z4955,Z1001,Z1001⟩,⟨(R u101 Z1895 101),Z6686,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,Z7517,Z2824,Z2824⟩,Z3750⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4300 u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5380,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2268 108),Z6873,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3155,Z7756,Z3155,Z3155⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4737 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1504,Z5850,Z1504,Z1504⟩,⟨Z2435,Z7161,Z2435,Z2435⟩,Z3291⟩,⟨⟨(R u16 Z789 16),(R (R Z4856 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6450,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2661 52),Z7315,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3545⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5069 u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6742,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u52 Z2872 52),Z7554,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1097 21),(R Z5084 u120 120),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1999 101),Z6748,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2931 121),Z7560,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z191,Z4344,Z191,Z191⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5404 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2273 108),Z6882,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3173,Z7762,Z3173,Z3173⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1511,Z5855,Z1511,Z1511⟩,⟨(R u108 Z2462 108),Z7170,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3302⟩,⟨⟨(R u16 Z800 16),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1726,Z6458,Z1726,Z1726⟩,⟨(R u52 Z2666 52),Z7334,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1139,(R Z5187 u120 120),Z1139,Z1139⟩,⟨(R Z2138 u44 44),Z6773,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2951 57),Z7651,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4524,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1378 91),Z5462,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,Z7058,Z2329,Z2329⟩,⟨Z3204,Z7836,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4786 u8 8) u72 72),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1540,Z5990,Z1540,Z1540⟩,⟨Z2537,Z7210,Z2537,Z2537⟩,Z3352⟩,⟨⟨Z907,(R (R Z4893 u8 8) u72 72),Z907,Z907⟩,⟨Z1812,Z6524,Z1812,Z1812⟩,⟨(R Z2748 u85 85),Z7360,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1196 u85 85),(R Z5273 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2168,Z6820,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7688,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z482,(R Z4636 u120 120),Z482,Z482⟩,⟨(R u27 Z1395 27),(R Z5639 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,Z7107,Z2374,Z2374⟩,Z3259⟩,⟨⟨Z716,(R (R Z4814 u8 8) u72 72),Z716,Z716⟩,⟨(R u91 Z1585 91),Z6146,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2592,Z7246,Z2592,Z2592⟩,Z3420⟩,⟨⟨(R u27 Z941 27),Z4938,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z1857 104),Z6566,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7501,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4175 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1227 u8 8),(R Z5348 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2256 108),Z6845,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3116 57),Z7725,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4704,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z5750,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,Z7131,Z2415,Z2415⟩,Z3276⟩,⟨⟨(R Z771 u80 80),(R (R Z4840 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1641,Z6227,Z1641,Z1641⟩,⟨(R u52 Z2650 52),Z7282,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3489⟩,⟨⟨Z1026,Z5024,Z1026,Z1026⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6707,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R Z2854 u120 120),Z7525,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1104 21),Z5116,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z6754,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2935 121),Z7633,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R Z4408 u120 120),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1329,Z5410,Z1329,Z1329⟩,⟨(R u37 Z2285 37),Z7041,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3180,Z7782,Z3180,Z3180⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4752 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1521,(R Z5863 u120 120),Z1521,Z1521⟩,⟨(R u104 Z2469 104),Z7176,(R u104 Z2469 104),(R u104 Z2469 104)⟩,(R Z3314 u120 120)⟩,⟨⟨Z830,(R (R (R Z4872 u8 8) u72 72) u120 120),Z830,Z830⟩,⟨(R Z1737 u38 38),Z6476,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z7341,Z2700,Z2700⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3890,Z35,Z35⟩,⟨Z1148,(R Z5204 u120 120),Z1148,Z1148⟩,⟨(R u108 Z2145 108),Z6778,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2956 57),Z7658,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4540 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1382 91),Z5544,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,Z7065,Z2345,Z2345⟩,⟨Z3208,Z7846,Z3208,Z3208⟩⟩,⟨⟨Z681,(R (R Z4790 u8 8) u72 72),Z681,Z681⟩,⟨Z1544,Z6006,Z1544,Z1544⟩,⟨(R u52 Z2554 52),Z7227,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3359⟩,⟨⟨Z914,(R (R Z4897 u8 8) u72 72),Z914,Z914⟩,⟨Z1818,Z6529,Z1818,Z1818⟩,⟨Z2762,Z7367,Z2762,Z2762⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1200 u85 85),Z5297,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2194 u44 44),Z6827,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7695,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z496,Z4656,Z496,Z496⟩,⟨(R u27 Z1400 27),Z5661,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2380 u102 102),Z7113,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3264⟩,⟨⟨(R u16 Z725 16),(R (R Z4821 u8 8) u72 72),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1592 91),Z6162,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2600 52),Z7252,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3443⟩,⟨⟨(R u91 Z970 91),Z4946,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),Z6600,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z7507,Z2806,Z2806⟩,Z3722⟩⟩,⟨⟨⟨Z139,Z4188,Z139,Z139⟩,⟨Z1238,Z5367,Z1238,Z1238⟩,⟨(R u108 Z2260 108),Z6851,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3137 121),Z7732,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4720 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,(R Z5779 u120 120),Z1483,Z1483⟩,⟨Z2427,Z7136,Z2427,Z2427⟩,Z3280⟩,⟨⟨(R Z775 u80 80),(R (R Z4846 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1654,Z6354,Z1654,Z1654⟩,⟨(R u52 Z2654 52),Z7290,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3496⟩,⟨⟨(R Z1039 u116 116),Z5057,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1971 37),Z6731,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u52 Z2860 52),Z7530,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1113,Z5146,Z1113,Z1113⟩,⟨(R u121 Z2093 121),Z6761,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),Z7640,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z300,(R Z4456 u120 120),Z300,Z300⟩,⟨Z1350,Z5419,Z1350,Z1350⟩,⟨(R u101 Z2310 101),Z7047,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3194,Z7788,Z3194,Z3194⟩⟩,⟨⟨Z648,(R (R Z4774 u8 8) u72 72),Z648,Z648⟩,⟨Z1527,(R Z5871 u120 120),Z1527,Z1527⟩,⟨(R u108 (R u104 Z2478 104) 108),Z7182,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3319⟩,⟨⟨(R Z878 u85 85),(R (R Z4884 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1761 u102 102),Z6488,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7347,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3988 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1164 21),Z5228,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2154 108),Z6797,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2976 121),Z7676,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z459,Z4564,Z459,Z459⟩,⟨(R u91 Z1387 91),Z5570,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),Z7084,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3214⟩,⟨⟨Z690,(R (R Z4796 u8 8) u72 72),Z690,Z690⟩,⟨Z1549,Z6022,Z1549,Z1549⟩,⟨Z2574,Z7233,Z2574,Z2574⟩,Z3386⟩,⟨⟨Z924,(R (R Z4901 u8 8) u72 72),Z924,Z924⟩,⟨(R u52 Z1834 52),Z6534,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2777 u38 38),Z7386,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4108 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1210,Z5314,Z1210,Z1210⟩,⟨(R u108 Z2205 108),Z6833,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3052,Z7702,Z3052,Z3052⟩⟩,⟨⟨Z507,Z4672,Z507,Z507⟩,⟨(R u91 Z1421 91),Z5733,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z7118,Z2392,Z2392⟩,Z3268⟩,⟨⟨(R u16 Z729 16),(R (R Z4827 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1606,Z6180,Z1606,Z1606⟩,⟨Z2636,Z7259,Z2636,Z2636⟩,Z3449⟩,⟨⟨(R u91 Z980 91),Z4951,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6678,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2811,Z7512,Z2811,Z2811⟩,Z3746⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4288,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5377,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2265 108),Z6869,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3144 121),Z7739,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4733 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1500,(R Z5839 u120 120),Z1500,Z1500⟩,⟨Z2432,Z7143,Z2432,Z2432⟩,Z3284⟩,⟨⟨(R u16 Z783 16),(R (R Z4853 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1658 u80 80),Z6393,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2658 52),Z7309,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3522⟩,⟨⟨(R u21 Z1057 21),Z5062,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6737,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u52 Z2866 52),Z7537,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1135 70),(R Z5179 u120 120),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2117,Z6767,Z2117,Z2117⟩,⟨(R u121 Z2945 121),Z7646,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4500 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1356,Z5432,Z1356,Z1356⟩,⟨(R u101 Z2317 101),Z7052,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3200,Z7795,Z3200,Z3200⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4781 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1534,Z5974,Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z7204,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3327⟩,⟨⟨Z898,(R (R Z4889 u8 8) u72 72),Z898,Z898⟩,⟨Z1773,Z6492,Z1773,Z1773⟩,⟨(R u101 Z2732 101),Z7352,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4008 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,Z5247,Z1184,Z1184⟩,⟨(R u108 Z2158 108),Z6804,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2980 121),Z7681,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z469,Z4596,Z469,Z469⟩,⟨(R u91 Z1391 91),Z5596,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2358,Z7090,Z2358,Z2358⟩,Z3234⟩,⟨⟨(R u70 Z706 70),(R (R Z4801 u8 8) u72 72),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u27 Z1566 27),Z6122,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2588 u116 116),Z7238,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3413⟩,⟨⟨Z932,Z4909,Z932,Z932⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6558,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2786,Z7391,Z2786,Z2786⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1223,Z5334,Z1223,Z1223⟩,⟨(R u108 Z2252 108),Z6838,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3097 108),Z7720,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z511,Z4688,Z511,Z511⟩,⟨(R u91 Z1425 91),Z5737,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,Z7125,Z2406,Z2406⟩,Z3272⟩,⟨⟨Z764,(R (R (R Z4834 u8 8) u72 72) u120 120),Z764,Z764⟩,⟨(R u16 Z1622 16),Z6210,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2645 u116 116),Z7264,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3472⟩,⟨⟨(R u52 Z1002 52),Z4964,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1896 101),Z6688,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2827,Z7519,Z2827,Z2827⟩,Z3752⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4304,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5384,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2269 108),Z6875,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3158,Z7757,Z3158,Z3158⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4740 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1505,Z5851,Z1505,Z1505⟩,⟨Z2438,Z7162,Z2438,Z2438⟩,Z3293⟩,⟨⟨(R u16 Z790 16),(R (R Z4857 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6451,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2662 52),Z7317,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3546⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5076,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1995 101),Z6743,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2874,Z7555,Z2874,Z2874⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1099 21),Z5085,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z2000 101),Z6750,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2932 121),Z7564,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z192 u72 72),Z4348,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨(R u108 Z2274 108),Z6883,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3174,Z7766,Z3174,Z3174⟩⟩,⟨⟨Z618,(R (R Z4748 u8 8) u72 72),Z618,Z618⟩,⟨Z1513,(R Z5857 u120 120),Z1513,Z1513⟩,⟨(R u104 Z2463 104),Z7171,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3303⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z4865 u8 8) u72 72),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1733 u38 38),Z6460,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2667 52),Z7337,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1140 70),(R Z5188 u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2140 u44 44),Z6774,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2952 57),Z7654,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z406,Z4528,Z406,Z406⟩,⟨(R u91 Z1379 91),(R Z5504 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,Z7059,Z2332,Z2332⟩,⟨Z3205,Z7840,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z675 16),(R (R Z4787 u8 8) u72 72),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1541,Z5992,Z1541,Z1541⟩,⟨Z2541,Z7212,Z2541,Z2541⟩,Z3353⟩,⟨⟨Z908,(R (R (R Z4894 u8 8) u72 72) u120 120),Z908,Z908⟩,⟨Z1813,Z6525,Z1813,Z1813⟩,⟨Z2753,Z7361,Z2753,Z2753⟩,Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4040 u8 8) u72 72),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1197 u85 85),Z5292,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2170,Z6823,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7691,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z484,Z4644,Z484,Z484⟩,⟨(R u27 Z1396 27),Z5645,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2376 u102 102),Z7108,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3260⟩,⟨⟨(R u70 Z717 70),(R (R Z4815 u8 8) u72 72),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u91 Z1586 91),Z6150,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2593 u116 116),Z7247,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3432⟩,⟨⟨(R u27 Z945 27),Z4939,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1859 108),Z6568,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7502,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4176 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1228,Z5352,Z1228,Z1228⟩,⟨(R u108 Z2257 108),Z6846,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),Z7726,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4708,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R Z5770 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2416,Z7132,Z2416,Z2416⟩,Z3277⟩,⟨⟨(R Z772 u80 80),(R (R Z4843 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1647,Z6246,Z1647,Z1647⟩,⟨(R u52 Z2651 52),Z7284,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3491⟩,⟨⟨Z1036,(R Z5025 u120 120),Z1036,Z1036⟩,⟨Z1958,Z6708,Z1958,Z1958⟩,⟨(R Z2855 u120 120),Z7526,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,Z5120,Z1106,Z1106⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z6755,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2936 121),Z7634,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z4428,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨Z1330,(R Z5412 u120 120),Z1330,Z1330⟩,⟨(R u37 Z2291 37),Z7042,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3187,Z7784,Z3187,Z3187⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4754 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1524,(R Z5865 u120 120),Z1524,Z1524⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7177,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4874 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1752,Z6482,Z1752,Z1752⟩,⟨(R u37 Z2703 37),Z7342,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3891,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1151 21),Z5209,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2147 108),Z6794,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2973 121),Z7659,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4544,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1383 91),Z5567,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,Z7066,Z2348,Z2348⟩,⟨Z3209,Z7847,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4793 u8 8) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1545,Z6018,Z1545,Z1545⟩,⟨(R u52 Z2557 52),Z7228,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3382⟩,⟨⟨Z920,(R (R (R Z4898 u8 8) u72 72) u120 120),Z920,Z920⟩,⟨(R u52 Z1821 52),Z6530,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2771,Z7368,Z2771,Z2771⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,⟨Z1201,(R Z5303 u120 120),Z1201,Z1201⟩,⟨(R u108 Z2197 108),Z6828,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7696,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z497,(R Z4660 u120 120),Z497,Z497⟩,⟨(R u27 Z1401 27),(R Z5694 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),Z7115,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3265⟩,⟨⟨(R u16 Z726 16),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1596 91),Z6164,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2604 52),Z7254,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3445⟩,⟨⟨(R u91 Z971 91),Z4947,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z6654,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2807,Z7509,Z2807,Z2807⟩,Z3742⟩⟩,⟨⟨⟨Z141,Z4227,Z141,Z141⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5369 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2261 108),Z6853,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3138 121),Z7735,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4724,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1494 u85 85),Z5780,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,Z7139,Z2429,Z2429⟩,Z3281⟩,⟨⟨(R u16 Z778 16),(R (R Z4847 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1655 u80 80),Z6362,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2655 52),Z7291,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3517⟩,⟨⟨(R Z1040 u116 116),Z5059,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1972 37),Z6732,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,Z7533,Z2861,Z2861⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1132,(R Z5174 u120 120),Z1132,Z1132⟩,⟨(R u121 Z2096 121),Z6762,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),Z7641,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4464,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1351,Z5420,Z1351,Z1351⟩,⟨(R u101 Z2311 101),Z7048,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3196,Z7789,Z3196,Z3196⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4777 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1528,Z5958,Z1528,Z1528⟩,⟨(R u57 Z2493 57),Z7183,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3321⟩,⟨⟨Z883,(R (R (R Z4885 u8 8) u72 72) u120 120),Z883,Z883⟩,⟨Z1762,Z6489,Z1762,Z1762⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7348,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3992 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,Z5230,Z1180,Z1180⟩,⟨(R u108 Z2155 108),Z6800,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2977 121),Z7677,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z460,(R Z4576 u120 120),Z460,Z460⟩,⟨(R u91 Z1388 91),Z5571,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z7085,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3219⟩,⟨⟨(R u70 Z702 70),(R (R Z4797 u8 8) u72 72),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1552,Z6026,Z1552,Z1552⟩,⟨Z2584,Z7235,Z2584,Z2584⟩,Z3388⟩,⟨⟨Z927,(R (R Z4902 u8 8) u72 72),Z927,Z927⟩,⟨(R u104 Z1845 104),Z6536,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2778 u38 38),Z7387,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1214,Z5315,Z1214,Z1214⟩,⟨Z2222,Z6834,Z2222,Z2222⟩,⟨(R Z3075 u44 44),Z7703,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z508,Z4676,Z508,Z508⟩,⟨(R u91 Z1422 91),(R Z5734 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2395,Z7119,Z2395,Z2395⟩,Z3269⟩,⟨⟨(R u16 Z733 16),(R (R Z4829 u8 8) u72 72),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u16 Z1618 16),Z6186,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2641 u116 116),Z7260,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3469⟩,⟨⟨(R u91 Z982 91),Z4952,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6680,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2815,Z7513,Z2815,Z2815⟩,Z3747⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4292,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5378 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2266 108),Z6871,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3149 121),Z7740,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4735 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1501,(R Z5843 u120 120),Z1501,Z1501⟩,⟨Z2433,Z7158,Z2433,Z2433⟩,Z3288⟩,⟨⟨(R u16 Z784 16),(R (R Z4854 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6394,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2659 52),Z7310,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3524⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5063,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6738,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2868,Z7538,Z2868,Z2868⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,Z5180,Z1136,Z1136⟩,⟨Z2122,Z6768,Z2122,Z2122⟩,⟨(R u57 Z2947 57),Z7647,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4512,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1357,Z5441,Z1357,Z1357⟩,⟨(R u101 Z2320 101),Z7054,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,Z7796,Z3201,Z3201⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4782 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1535,Z5976,Z1535,Z1535⟩,⟨(R u121 Z2525 121),Z7205,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3339⟩,⟨⟨Z901,(R (R (R Z4890 u8 8) u72 72) u120 120),Z901,Z901⟩,⟨Z1787,Z6514,Z1787,Z1787⟩,⟨(R u101 Z2734 101),Z7353,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4023 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5251,Z1193,Z1193⟩,⟨(R u108 Z2159 108),Z6805,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2981 121),Z7685,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z475,(R Z4608 u120 120),Z475,Z475⟩,⟨(R u91 Z1392 91),Z5603,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2359,Z7092,Z2359,Z2359⟩,Z3245⟩,⟨⟨Z707,(R (R Z4802 u8 8) u72 72),Z707,Z707⟩,⟨(R u27 Z1571 27),Z6124,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u116 116),Z7242,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3415⟩,⟨⟨Z933,Z4910,Z933,Z933⟩,⟨(R u104 Z1851 104),Z6561,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2788,Z7395,Z2788,Z2788⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1224 u8 8),(R Z5336 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2253 108),Z6839,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3100 u116 116),Z7721,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z4692,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),(R Z5747 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2407,Z7126,Z2407,Z2407⟩,Z3273⟩,⟨⟨Z765,(R (R Z4835 u8 8) u72 72),Z765,Z765⟩,⟨(R u16 Z1625 16),Z6214,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2646,Z7278,Z2646,Z2646⟩,Z3473⟩,⟨⟨(R u52 Z1005 52),Z4972,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1898 101),Z6701,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2829,Z7520,Z2829,Z2829⟩,Z3754⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4308,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5395,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2270 108),Z6876,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3161,Z7758,Z3161,Z3161⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4742 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1506,Z5852,Z1506,Z1506⟩,⟨(R u16 Z2439 16),Z7164,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3294⟩,⟨⟨(R u16 Z796 16),(R (R Z4858 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6452,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2663 52),Z7319,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3547⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5077,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z6745,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u52 Z2877 52),Z7556,(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1100 21),Z5088,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6752,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u121 Z2933 121),Z7565,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4356 u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1324,(R Z5408 u120 120),Z1324,Z1324⟩,⟨Z2276,Z7037,Z2276,Z2276⟩,⟨Z3177,Z7767,Z3177,Z3177⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4749 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1515,(R Z5858 u120 120),Z1515,Z1515⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7172,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3306⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4866 u8 8) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1734 u38 38),Z6472,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2670 52),Z7338,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1141 70),Z5197,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2141 u44 44),Z6776,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2953 57),Z7655,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4532,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1380 91),Z5510,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2335,Z7062,Z2335,Z2335⟩,⟨Z3206,Z7841,Z3206,Z3206⟩⟩,⟨⟨Z677,(R (R Z4788 u8 8) u72 72),Z677,Z677⟩,⟨Z1542,Z5994,Z1542,Z1542⟩,⟨(R u52 Z2544 52),Z7213,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3355⟩,⟨⟨Z909,(R (R Z4895 u8 8) u72 72),Z909,Z909⟩,⟨Z1814,Z6526,Z1814,Z1814⟩,⟨Z2758,Z7364,Z2758,Z2758⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4044 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1198 u85 85),Z5293,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2188,Z6824,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7692,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z485,Z4648,Z485,Z485⟩,⟨(R u27 Z1397 27),Z5653,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2377 u102 102),Z7109,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3262⟩,⟨⟨(R Z720 u80 80),(R (R Z4819 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1590 91),Z6158,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z7248,Z2594,Z2594⟩,Z3433⟩,⟨⟨(R u91 Z964 91),Z4941,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6593,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2804 u102 102),Z7503,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4180,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,Z5357,Z1229,Z1229⟩,⟨(R u108 Z2258 108),Z6847,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3132 121),Z7730,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4712 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R Z5775 u120 120),Z1447,Z1447⟩,⟨Z2418,Z7134,Z2418,Z2418⟩,Z3278⟩,⟨⟨(R Z773 u80 80),(R (R Z4844 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1650,Z6274,Z1650,Z1650⟩,⟨(R u52 Z2652 52),Z7285,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3493⟩,⟨⟨(R Z1037 u116 116),Z5028,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1969 37),Z6710,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2856 u120 120),Z7528,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5127,Z1108,Z1108⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z6758,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2938 121),Z7637,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z4444,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨Z1331,(R Z5413 u120 120),Z1331,Z1331⟩,⟨(R u101 Z2304 101),Z7043,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,Z7785,Z3192,Z3192⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4770 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1525,(R Z5869 u120 120),Z1525,Z1525⟩,⟨(R u108 Z2473 108),Z7178,(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u65 Z859 65),(R (R Z4876 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1759 u102 102),Z6485,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u37 Z2708 37),Z7343,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3976 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1152 21),Z5211,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2148,Z6795,Z2148,Z2148⟩,⟨(R u121 Z2974 121),Z7673,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4548,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1384 91),(R Z5568 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),Z7067,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3210,Z7848,Z3210,Z3210⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z4794 u8 8) u72 72),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1546,Z6020,Z1546,Z1546⟩,⟨Z2560,Z7229,Z2560,Z2560⟩,Z3384⟩,⟨⟨Z921,(R (R (R Z4899 u8 8) u72 72) u120 120),Z921,Z921⟩,⟨Z1822,Z6531,Z1822,Z1822⟩,⟨(R Z2774 u38 38),Z7383,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4080,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1202,(R Z5309 u120 120),Z1202,Z1202⟩,⟨(R u108 Z2198 108),Z6829,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7699,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z498,Z4664,Z498,Z498⟩,⟨(R u27 Z1403 27),Z5715,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z7116,Z2382,Z2382⟩,Z3266⟩,⟨⟨(R u16 Z727 16),(R (R Z4823 u8 8) u72 72),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1597 91),Z6166,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,Z7255,Z2606,Z2606⟩,Z3446⟩,⟨⟨(R u91 Z973 91),(R Z4948 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1882 37),Z6665,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2808,Z7510,Z2808,Z2808⟩,Z3743⟩⟩,⟨⟨⟨Z161,(R Z4240 u120 120),Z161,Z161⟩,⟨(R (R Z1251 u72 72) u120 120),Z5371,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2262 108),Z6854,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3142 121),Z7736,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z565,Z4728,Z565,Z565⟩,⟨(R Z1495 u85 85),(R Z5783 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,Z7140,Z2430,Z2430⟩,Z3282⟩,⟨⟨(R u16 Z780 16),(R (R Z4850 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1656 u80 80),Z6366,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u52 Z2656 52),Z7292,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3519⟩,⟨⟨(R Z1041 u116 116),Z5060,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1973 37),Z6734,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2863,Z7534,Z2863,Z2863⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1133 70),Z5176,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u121 Z2106 121),Z6763,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),Z7642,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4468,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1354,(R Z5427 u120 120),Z1354,Z1354⟩,⟨(R u101 Z2313 101),Z7050,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3198,Z7790,Z3198,Z3198⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4778 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1530,Z5960,Z1530,Z1530⟩,⟨(R u121 Z2516 121),Z7186,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3323⟩,⟨⟨Z894,(R (R Z4886 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1763 u102 102),Z6490,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7350,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4000 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,(R Z5231 u120 120),Z1181,Z1181⟩,⟨(R u108 Z2156 108),Z6801,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2978 121),Z7679,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z462,Z4584,Z462,Z462⟩,⟨(R u91 Z1389 91),(R Z5577 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),Z7086,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3221⟩,⟨⟨Z703,(R (R Z4799 u8 8) u72 72),Z703,Z703⟩,⟨(R u27 Z1554 27),Z6102,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z7236,Z2585,Z2585⟩,Z3390⟩,⟨⟨Z930,(R (R Z4903 u8 8) u72 72),Z930,Z930⟩,⟨(R u108 Z1846 108),Z6550,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2779 u38 38),Z7389,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4120,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,Z5316,Z1216,Z1216⟩,⟨(R u108 Z2250 108),Z6836,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3090 108),Z7704,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z509,(R Z4680 u120 120),Z509,Z509⟩,⟨(R u91 Z1423 91),Z5735,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,Z7122,Z2398,Z2398⟩,Z3270⟩,⟨⟨Z739,(R (R Z4832 u8 8) u72 72),Z739,Z739⟩,⟨(R u16 Z1620 16),Z6194,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2642 u116 116),Z7262,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3470⟩,⟨⟨Z989,Z4954,Z989,Z989⟩,⟨(R u101 Z1894 101),Z6681,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2821,Z7516,Z2821,Z2821⟩,Z3749⟩⟩,⟨⟨⟨Z165,Z4296,Z165,Z165⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5379,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2267 108),Z6872,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3150 121),Z7754,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4736 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1502,(R Z5849 u120 120),Z1502,Z1502⟩,⟨Z2434,Z7160,Z2434,Z2434⟩,Z3290⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6449,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2660 52),Z7314,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3525⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5066,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6739,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u52 Z2870 52),Z7552,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1137 70),(R Z5183 u120 120),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2134,Z6769,Z2134,Z2134⟩,⟨(R u57 Z2949 57),Z7649,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4516,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨(R u101 Z2322 101),Z7056,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3202,Z7834,Z3202,Z3202⟩⟩,⟨⟨Z671,(R (R Z4784 u8 8) u72 72),Z671,Z671⟩,⟨Z1537,Z5982,Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z7206,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩,⟨⟨Z904,(R (R Z4891 u8 8) u72 72),Z904,Z904⟩,⟨Z1788,Z6516,Z1788,Z1788⟩,⟨(R u101 Z2738 101),Z7357,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4028 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,Z5261,Z1194,Z1194⟩,⟨Z2160,Z6818,Z2160,Z2160⟩,⟨(R u121 Z2982 121),Z7686,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z480,Z4616,Z480,Z480⟩,⟨(R u91 Z1393 91),Z5606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,Z7093,Z2368,Z2368⟩,Z3246⟩,⟨⟨(R u70 Z714 70),(R (R Z4804 u8 8) u72 72),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u91 Z1580 91),Z6130,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2590 u116 116),Z7243,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3417⟩,⟨⟨Z934,Z4914,Z934,Z934⟩,⟨(R u108 Z1853 108),Z6562,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2797,Z7396,Z2797,Z2797⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1225 u8 8),Z5341,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2254 108),Z6842,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3110 57),Z7722,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4696 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),(R Z5748 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2411,Z7127,Z2411,Z2411⟩,Z3274⟩,⟨⟨Z766,(R (R Z4836 u8 8) u72 72),Z766,Z766⟩,⟨(R u16 Z1626 16),Z6225,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2648 52),Z7280,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3475⟩,⟨⟨(R u52 Z1008 52),Z4989,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1899 101),Z6705,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2830,Z7521,Z2830,Z2830⟩,Z3755⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4312,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5399 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2271 108),Z6877,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3168,Z7760,Z3168,Z3168⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4744 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1507,(R Z5853 u120 120),Z1507,Z1507⟩,⟨(R u16 Z2445 16),Z7165,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3297⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4861 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6454,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2664 52),Z7332,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3550⟩,⟨⟨Z1095,Z5082,Z1095,Z1095⟩,⟨(R u101 Z1997 101),Z6746,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2929 57),Z7558,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32523 ok32523)
