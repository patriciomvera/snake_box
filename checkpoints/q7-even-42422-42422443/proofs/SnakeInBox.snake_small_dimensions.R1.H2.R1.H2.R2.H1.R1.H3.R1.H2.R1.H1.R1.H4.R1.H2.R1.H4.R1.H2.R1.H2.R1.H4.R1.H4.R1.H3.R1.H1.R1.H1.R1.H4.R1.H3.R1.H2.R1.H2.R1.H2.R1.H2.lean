import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s31709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 9371648634557661675544) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228243487) (lf 8191237149027105013768) (lf 4228243487) (lf 4228243487)) (lf 1876069)) (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766245) (lf 8486367063997741006900) (lf 11342766245) (lf 11342766245)) (node (lf 44535120437257) (lf 8117459183229922230286) (lf 44535120437257) (lf 44535120437257)) (lf 110621361574202983892762670)) (node (node (lf 10182981059645553180676) (lf 1135014319756378152) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35737416622121) (lf 98417028759584) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804051) (lf 792721503937757216) (lf 14832804051) (lf 14832804051)) (lf 17114833147)) (node (node (lf 12684894365) (lf 1135032463510175844) (lf 12684894365) (lf 12684894365)) (node (lf 8120705081) (lf 8590590003) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 8781541988576371720240) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3227913))) (node (node (node (lf 1335431) (lf 3260753) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8264852999531353325596) (lf 15235063971) (lf 15235063971)) (node (lf 35738221944865) (lf 999873892657643528) (lf 35738221944865) (lf 35738221944865)) (lf 16040911075)) (node (node (lf 94568470151300) (lf 117660831580246) (lf 94568470151300) (lf 94568470151300)) (node (lf 15772016813) (lf 1112477078017802248) (lf 15772016813) (lf 15772016813)) (node (lf 1695949) (lf 720660611364814874) (lf 1695949) (lf 1695949)) (lf 1056849)) (node (node (lf 2214797321) (lf 1116999921649516590) (lf 2214797321) (lf 2214797321)) (node (lf 797232803100295312) (lf 1112510065246175268) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430036119) (lf 999887084515360800) (lf 14430036119) (lf 14430036119)) (lf 8389369917)) (node (node (lf 52228882882575) (lf 900805697045331996) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819341499) (lf 8117206978352254140424) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701915) (lf 882808889648119868) (lf 69825498701915) (lf 69825498701915)) (lf 3162395))) (node (node (node (lf 1351813) (lf 3162463) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044227608580) (lf 9297996768450533867548) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194036617376) (lf 8117288046444081840142) (lf 869299194036617376) (lf 869299194036617376)) (lf 136354878750920)) (node (node (lf 927828394321764486) (lf 1116999920173121560) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450157) (lf 1071931485487259656) (lf 1450157) (lf 1450157)) (node (lf 6376005711) (lf 846761397710192666) (lf 6376005711) (lf 6376005711)) (lf 9224480056518695862450)) (node (node (lf 85232590831888008332066826) (lf 900827140743299136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 882808893070671932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950537) (lf 7231970443788607258660) (lf 16711950537) (lf 16711950537)) (lf 1148555360443678942)) (node (node (lf 122606218043535) (lf 810742500590780460) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860077) (lf 6936696422425988169736) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 8781541999571487998020) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 11745435815) (lf 6862999537914772619308) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 8191147080333092323342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1024107)) (node (node (lf 679955) (lf 878307491057238046) (lf 679955) (lf 679955)) (node (lf 16040468655) (lf 882790193923776538) (lf 16040468655) (lf 16040468655)) (node (lf 1513262256791076936) (lf 990876589007536154) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 991351)) (node (node (lf 33537319477275) (lf 1135017070347386952) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564851) (lf 990899682174271556) (lf 1564851) (lf 1564851)) (node (lf 6107586587) (lf 8781641061171104284708) (lf 6107586587) (lf 6107586587)) (lf 70926889590849)) (node (node (lf 10625756967207516225564) (lf 1135017066924834888) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 7231916385199915925512) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010214945) (lf 990900778263347270) (lf 70925010214945) (lf 70925010214945)) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 7084274890716363292816) (lf 7379409281792660979736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575583) (lf 8117459179931387346952) (lf 12953575583) (lf 12953575583)) (lf 15369789637)) (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 9298167925027583557696) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646791) (lf 990869989521752078) (lf 1646791) (lf 1646791)) (lf 1144045712696983758)) (node (node (lf 10268893331) (lf 878307491996762156) (lf 10268893331) (lf 10268893331)) (node (lf 3288703017) (lf 1112511164489383968) (lf 3288703017) (lf 3288703017)) (node (lf 16443482325) (lf 8781496943784004911136) (lf 16443482325) (lf 16443482325)) (lf 17114816747)) (node (node (lf 990895282853224602) (lf 1135043458626453624) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416622761) (lf 1112511168515915868) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441811996) (lf 1071953475720052784) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 8264898035527627112476) (lf 29139809902627) (lf 29139809902627)) (node (lf 70922862469153) (lf 6936669404126758780942) (lf 70922862469153) (lf 70922862469153)) (lf 15503777959)) (node (node (lf 112161730035844) (lf 126456924602470) (lf 112161730035844) (lf 112161730035844)) (node (lf 102266259734690) (lf 846775145363636232) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695939) (lf 738675006653104154) (lf 1695939) (lf 1695939)) (lf 811091)) (node (node (lf 10330428900450345598984) (lf 900827139937992756) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 434227) (lf 1112496871911751728) (lf 434227) (lf 434227)) (node (lf 14430150857) (lf 8781641058972081029152) (lf 14430150857) (lf 14430150857)) (lf 139105000128700)) (node (node (lf 88521357615247) (lf 1116978479159509020) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325083) (lf 6051225685288554807304) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701855) (lf 891816088902877244) (lf 69825498701855) (lf 69825498701855)) (lf 3293467))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 9150485866255372320796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 6493992582353198022670) (lf 1614019) (lf 1614019)) (lf 136354878521512)) (node (node (lf 9731956873) (lf 878300893853155356) (lf 9731956873) (lf 9731956873)) (node (lf 103915728511141) (lf 74775381598216) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 8191237158922709663770) (lf 7449731143) (lf 7449731143)) (lf 8389566517)) (node (node (lf 102815008792731) (lf 1026927930309902400) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571364) (lf 103362079621180) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1117015867253227720) (lf 8117450188125295378468) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104918) (lf 864786795630952494) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899919622172) (lf 8117288043145546956808) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918370892693662) (lf 1071964470836330564) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3375401))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 8412526040109193527340) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768226848834) (lf 7305757407988951777294) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1024101)) (node (node (lf 945853788618670227) (lf 1008913529518686238) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 131403519221903) (lf 1112497969947000858) (lf 131403519221903) (lf 131403519221903)) (node (lf 102157552558725185994768402) (lf 7305649331493499338784) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2040055)) (node (node (lf 51131384569883) (lf 1117009268907638868) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564823) (lf 990900781685899334) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 846773492338098224) (lf 16846135515) (lf 16846135515)) (lf 8658034785)) (node (node (lf 88521357631633) (lf 1008923973939626070) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905971885) (lf 8191147077034557440008) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212065) (lf 1071977664975962192) (lf 123710025212065) (lf 123710025212065)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 8265006124671624741008) (lf 7379508360984463310872) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325179) (lf 990866690986868744) (lf 17114325179) (lf 17114325179)) (lf 16443547813)) (node (node (lf 122891) (lf 107213659177000) (lf 122891) (lf 122891)) (node (lf 12416524453) (lf 9372081002112122585152) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 8191345238716696985614) (lf 13490495625) (lf 13490495625)) (lf 1144045712428351662)) (node (node (lf 14429642899) (lf 1026927928967725100) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 882803944261713956) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 8191237162221244547104) (lf 1761367) (lf 1761367)) (lf 16846119099)) (node (node (lf 18144022421519) (lf 774702708455473176) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 5682236760618164142088) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 990888683635441712) (lf 139103053717661) (lf 139103053717661)) (lf 3326223))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 7379472334386467536924) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 8117261024846317568014) (lf 106115691323553) (lf 106115691323553)) (lf 15504023721)) (node (node (lf 9961593105863866925062) (lf 878287699444989976) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128655344124066) (lf 1112497968739041288) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925315) (lf 7305703371390492999706) (lf 1925315) (lf 1925315)) (lf 2007219)) (node (node (lf 101715631349897) (lf 1116999922052169780) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482931) (lf 1112510066051481648) (lf 1482931) (lf 1482931)) (node (lf 16711950551) (lf 1071944680835235872) (lf 16711950551) (lf 16711950551)) (lf 2089087)) (node (node (lf 105014166282383) (lf 900806796556959774) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 7305604282303086018568) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186958) (lf 103362683600956) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3522847))) (node (node (node (lf 1543626759) (lf 3359079) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 9150611967044938924060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 738668409583337486) (lf 1613893) (lf 1613893)) (lf 876643)) (node (node (lf 97317584773263) (lf 963877533110681628) (lf 97317584773263) (lf 97317584773263)) (node (lf 1433647) (lf 1112497969141694478) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 8117459189826991996954) (lf 7449731087) (lf 7449731087)) (lf 16712114389)) (node (node (lf 120409073901723) (lf 1144021520621748288) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098981675319574692) (lf 103362683437107) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117015867253129368) (lf 891802891542118436) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8658083961)) (node (node (lf 1318945) (lf 900818891184865332) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 6493992579054663139336) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329693) (lf 999906878006476868) (lf 70925010329693) (lf 70925010329693)) (lf 3440943))) (node (node (node (lf 9740205143286557491204) (lf 3506547) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1384489) (lf 7084387488397454164012) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 846754803861651470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1639378441198141484)) (node (node (lf 5704491033) (lf 878296496611885096) (lf 5704491033) (lf 5704491033)) (node (lf 16040583343) (lf 1112510064575086618) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8781388857392947822624) (lf 14430134419) (lf 14430134419)) (lf 2039929)) (node (node (lf 6241624093) (lf 1135024766928781398) (lf 6241624093) (lf 6241624093)) (node (lf 9076653869361316282518) (lf 120958292295760) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 882802289357127728) (lf 14967070875) (lf 14967070875)) (lf 3162371)) (node (node (lf 106113677910161) (lf 1144037460319125600) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697948) (lf 7305757404690416893960) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 130850474541136) (lf 6913040483) (lf 6913040483)) (lf 3244349)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 6346391615862070296604) (lf 6644080675) (lf 6644080675)) (node (lf 1581121) (lf 8191345235418162102280) (lf 1581121) (lf 1581121)) (lf 1892455)) (node (node (lf 13758603409) (lf 105562780491840) (lf 13758603409) (lf 13758603409)) (node (lf 11879653513) (lf 693629112828510216) (lf 11879653513) (lf 11879653513)) (node (lf 745551) (lf 999877191192526862) (lf 745551) (lf 745551)) (lf 909361)) (node (node (lf 7895918115861830975622) (lf 900827139535339566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766673) (lf 98417297195044) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038163) (lf 8191246169420499304480) (lf 14967038163) (lf 14967038163)) (lf 8658067549)) (node (node (lf 17044242358287) (lf 711654512695427100) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 6936615357632695353352) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 7305793462074738245692) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3244381) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 9297933718055750565916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7121298999747529801888) (lf 6493974567954688507918) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16711983305)) (node (node (lf 96216999387271) (lf 900827138058944536) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094042157) (lf 135798813491208) (lf 4094042157) (lf 4094042157)) (node (lf 1679557) (lf 8781442897289941483546) (lf 1679557) (lf 1679557)) (lf 2056403)) (node (node (lf 828750302635278472) (lf 900827140340645946) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 96765613596720) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 8117360116132747804708) (lf 16711950549) (lf 16711950549)) (lf 140204578824415)) (node (node (lf 122606218076311) (lf 1134993977180651550) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311931) (lf 8781343808202534502408) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 1071960073998024764) (lf 140202833862871) (lf 140202833862871)) (lf 3326241))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 7379472335485979164702) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910645915652) (lf 738668412804562958) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1958123)) (node (node (lf 97317584773257) (lf 1135014318951071772) (lf 97317584773257) (lf 97317584773257)) (node (lf 11142328850567662002214) (lf 1071955127135223822) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040845519) (lf 1071941381092147226) (lf 16040845519) (lf 16040845519)) (lf 16980549813)) (node (node (lf 981886983818403986) (lf 1008916280780783688) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 891820490371940420) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 999889283538616356) (lf 6241869907) (lf 6241869907)) (lf 8658083905)) (node (node (lf 53328528793625) (lf 1135009370343440442) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 8117306057544056471560) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329633) (lf 1071965570347958342) (lf 70925010329633) (lf 70925010329633)) (lf 3391797))) (node (node (node (lf 9740205152083657170948) (lf 3408249) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 10920724715757726105608) (lf 9298059827641410191404) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1646665) (lf 8191237152325639897102) (lf 1646665) (lf 1646665)) (lf 7449927727)) (node (node (lf 10182981046451145162756) (lf 954870334661230632) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 8781505959783715618958) (lf 98416626499610) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933445) (lf 792721500716531744) (lf 5704933445) (lf 5704933445)) (lf 2056315)) (node (node (lf 121506840682651) (lf 1117015865977405536) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639449) (lf 130849266335795) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 882802292578353200) (lf 68725987057749) (lf 68725987057749)) (lf 3326211)) (node (node (lf 123705863938201) (lf 6346382606463792283672) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592315) (lf 846751505326768136) (lf 4362592315) (lf 4362592315)) (lf 15504023779) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 6346391613663047041048) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341871) (lf 8781532959386884407304) (lf 8523341871) (lf 8523341871)) (lf 6778806341)) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 8265042170506912530496) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512069) (lf 8191246159524894654478) (lf 13490512069) (lf 13490512069)) (lf 140203773485287)) (node (node (lf 2080579607) (lf 810742495423397932) (lf 2080579607) (lf 2080579607)) (node (lf 3288719401) (lf 87968916832288) (lf 3288719401) (lf 3288719401)) (node (lf 14295916741) (lf 7231970441589584003104) (lf 14295916741) (lf 14295916741)) (lf 16980599019)) (node (node (lf 14832378013) (lf 1144039662764933220) (lf 14832378013) (lf 14832378013)) (node (lf 3825541145) (lf 12013535312) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 891809491833110576) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3260681))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 9371657643955939688476) (lf 1368227) (lf 1368227)) (node (lf 70922862567473) (lf 1071931486695702536) (lf 70922862567473) (lf 70922862567473)) (lf 15504007367)) (node (node (lf 112160656195716) (lf 123154966773771) (lf 112160656195716) (lf 112160656195716)) (node (lf 12550774947) (lf 806234502379896840) (lf 12550774947) (lf 12550774947)) (node (lf 1679555) (lf 6493992588950267789338) (lf 1679555) (lf 1679555)) (lf 1056817)) (node (node (lf 3825475609) (lf 1135014320159031342) (lf 3825475609) (lf 3825475609)) (node (lf 864788446912544912) (lf 999889285216452644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976533143) (lf 1071944679627030560) (lf 122609976533143) (lf 122609976533143)) (lf 139105067049149)) (node (node (lf 86441664369572614550798358) (lf 954848892573876252) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559963) (lf 8190993954647226564616) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 891816085681651772) (lf 69825498701911) (lf 69825498701911)) (lf 3195163))) (node (node (node (lf 1613957) (lf 3211615) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 7379562406379015110684) (lf 99517413531813) (lf 99517413531813)) (node (lf 869298094524989600) (lf 8191075022739054264334) (lf 869298094524989600) (lf 869298094524989600)) (lf 136354878750888)) (node (node (lf 927837190414786694) (lf 1135014318682636312) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12684992677) (lf 1071931486091722760) (lf 12684992677) (lf 12684992677)) (node (lf 7449747535) (lf 846761400931418138) (lf 7449747535) (lf 7449747535)) (lf 2007157)) (node (node (lf 85232590957989897477251082) (lf 954870336271843392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916265447589) (lf 891816092325429308) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101141145) (lf 846766895268331556) (lf 15101141145) (lf 15101141145)) (lf 1148555360443678910)) (node (node (lf 122608365592719) (lf 864785696119324716) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977645) (lf 7231844327605877866504) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 891820486949388356) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 7084360466799689891884) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 8781442890692871716878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389484645)) (node (node (lf 1812127763) (lf 900827138461597726) (lf 1812127763) (lf 1812127763)) (node (lf 131403519221927) (lf 882803943590625306) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 8781650062872800903194) (lf 1728595) (lf 1728595)) (lf 1040503)) (node (node (lf 51129505521691) (lf 1144024269602144328) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466535) (lf 999906881429028932) (lf 1466535) (lf 1466535)) (node (lf 8255135771) (lf 990882086565675044) (lf 8255135771) (lf 8255135771)) (lf 8658067553)) (node (node (lf 10625756967207516225560) (lf 1144024266179592264) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472877) (lf 7305703361494888349704) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976450695200) (lf 8781650087062056714310) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3473719)))) (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 8264866511433774596240) (lf 6641602569237720039448) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114341567) (lf 8191246156226359771144) (lf 17114341567) (lf 17114341567)) (lf 15369789605)) (node (node (lf 7379454317793297612932) (lf 107212585435160) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 9371954901322555981888) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 999877188910710798) (lf 13490512009) (lf 13490512009)) (lf 1144045712696983726)) (node (node (lf 10671562903) (lf 900827139401121836) (lf 10671562903) (lf 10671562903)) (node (lf 4362477609) (lf 1071955128343183392) (lf 4362477609) (lf 4362477609)) (node (lf 16443416773) (lf 846764699466301472) (lf 16443416773) (lf 16443416773)) (lf 17114816731)) (node (node (lf 1302559) (lf 1144050657881211000) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 135804451029084) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 96765613834288) (lf 139103322218709) (lf 139103322218709)) (lf 3244303))) (node (node (node (lf 873787397950718084) (lf 3408215) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 9297915703657241051164) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228421268288241712) (lf 7231817309306648477710) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 131407143297191)) (node (node (lf 1171471) (lf 136352529252472) (lf 1171471) (lf 1171471)) (node (lf 128654538801314) (lf 882803942382665736) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794255) (lf 8117306067439661121562) (lf 1794255) (lf 1794255)) (lf 111830139851395718072385586)) (node (node (lf 88520954929289) (lf 954870335466537012) (lf 88520954929289) (lf 88520954929289)) (node (lf 483379) (lf 98418102501424) (lf 483379) (lf 483379)) (node (lf 16711868629) (lf 990879887542419488) (lf 16711868629) (lf 16711868629)) (lf 139104999932092)) (node (node (lf 122606352326811) (lf 1134992877669023772) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001528610971) (lf 6493947543058389352456) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364451415) (lf 990895278289190972) (lf 69825364451415) (lf 69825364451415)) (lf 3326235))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 9371846795140289593372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 6936714440123032567822) (lf 1630403) (lf 1630403)) (lf 136354744303784)) (node (node (lf 10805715087) (lf 878307490923020316) (lf 10805715087) (lf 10805715087)) (node (lf 11879686309) (lf 1112473779885522958) (lf 11879686309) (lf 11879686309)) (node (lf 5302181903) (lf 8781532969282489057306) (lf 5302181903) (lf 5302181903)) (lf 7852564565)) (node (node (lf 102814874558611) (lf 1035935129564659776) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857885867424759972) (lf 135802303152188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008923978503880856) (lf 8191237164420267802660) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8658083965)) (node (node (lf 8191210140627843104910) (lf 900815592649981998) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899516968988) (lf 8191075019440519381000) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371950412022486253726) (lf 107760730112068) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424553))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 8486313016404165951532) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 846754800640425998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 827437)) (node (node (lf 1946361875) (lf 1134993975838007326) (lf 1946361875) (lf 1946361875)) (node (lf 11745419407) (lf 98416626106394) (lf 11745419407) (lf 11745419407)) (node (lf 14430150867) (lf 738678305187987488) (lf 14430150867) (lf 14430150867)) (lf 2089207)) (node (node (lf 4093911069) (lf 1135023667417153620) (lf 4093911069) (lf 4093911069)) (node (lf 2023615) (lf 1112510067527876678) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 8781496952580097933360) (lf 14832853147) (lf 14832853147)) (lf 8658034753)) (node (node (lf 106113677910173) (lf 1144031962760986710) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971869) (lf 8781442887394336833544) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321377) (lf 120954869743696) (lf 15101321377) (lf 15101321377)) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 8265006124671490523280) (lf 9371756720948718764056) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819226783) (lf 999873890375827464) (lf 12819226783) (lf 12819226783)) (lf 15369543845)) (node (node (lf 221195) (lf 107213927612460) (lf 221195) (lf 221195)) (node (lf 11342749833) (lf 9372063005305799114848) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 8781641049076476379150) (lf 13490495625) (lf 13490495625)) (lf 9372022478413690945710)) (node (node (lf 10671546503) (lf 1116999921515298860) (lf 10671546503) (lf 10671546503)) (node (lf 97318524493969) (lf 1112496871106445348) (lf 97318524493969) (lf 97318524493969)) (node (lf 52232641470535) (lf 8781532972581023940640) (lf 52232641470535) (lf 52232641470535)) (lf 9372081034554964132026)) (node (node (lf 34636831121423) (lf 810731505474502680) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711688377) (lf 5903597689503081414664) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 8781650074967428808752) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3178773))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 7822194192156302082076) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557171377) (lf 8781343811501069385742) (lf 106115557171377) (lf 106115557171377)) (lf 16711999689)) (node (node (lf 9961593105864873598986) (lf 878300893584719896) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1417261) (lf 74772159815688) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 792718202181648410) (lf 1925339) (lf 1925339)) (lf 2056439)) (node (node (lf 10805780617) (lf 1135014320561684532) (lf 10805780617) (lf 10805780617)) (node (lf 1532083) (lf 1112511165563125808) (lf 1532083) (lf 1532083)) (node (lf 15101255833) (lf 7231916400593078714404) (lf 15101255833) (lf 15101255833)) (lf 70927023726687)) (node (node (lf 122606352326799) (lf 963857191340261406) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222026805) (lf 693629114774667272) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 8781641074365243818044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178785))) (node (node (node (lf 2617368583) (lf 3424615) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113757855876) (lf 9298275991627431346204) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 8117306060842591354894) (lf 55531042054213) (lf 55531042054213)) (lf 1007723)) (node (node (lf 10805715081) (lf 1008913529384468508) (lf 10805715081) (lf 10805715081)) (node (lf 26941189316623) (lf 98415820800014) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972615) (lf 8781541976481743814682) (lf 14966972615) (lf 14966972615)) (lf 16712114357)) (node (node (lf 837756402579759250) (lf 954873085252239432) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516119) (lf 103366106546236) (lf 516119) (lf 516119)) (node (lf 1117015867118911640) (lf 8117459195324550135844) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808609)) (node (node (lf 18144022470681) (lf 1135006071808557108) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472891) (lf 7231862342004387381256) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051105) (lf 1071964472044535876) (lf 53332690051105) (lf 53332690051105)) (lf 3522863))) (node (node (node (lf 9740205152082650513412) (lf 3539315) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786647049) (lf 9297996777246626889772) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 7305793436785970806798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999)) (node (node (lf 5704687641) (lf 878300894658461736) (lf 5704687641) (lf 5704687641)) (node (lf 16040452239) (lf 999897533902471194) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 738678308409212960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583224)) (node (node (lf 10478164998020239958042) (lf 1144031966183538774) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515577) (lf 135804450734160) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 8117450194722365145136) (lf 14698569883) (lf 14698569883)) (lf 3195139)) (node (node (lf 123705863954577) (lf 1135032460087623780) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401632412) (lf 846751502105542664) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778806307) (lf 8781650099156684619868) (lf 6778806307) (lf 6778806307)) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 10699552943005363372067) (lf 6641539521041959993372) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35738356260897) (lf 8781641045777941495816) (lf 35738356260897) (lf 35738356260897)) (lf 61029808365639)) (node (node (lf 13758734481) (lf 107215269789760) (lf 13758734481) (lf 13758734481)) (node (lf 12416524425) (lf 806229004821676040) (lf 12416524425) (lf 12416524425)) (node (lf 647179) (lf 1071934785230585870) (lf 647179) (lf 647179)) (lf 8657952849)) (node (node (lf 1253401) (lf 954870335063883822) (lf 1253401) (lf 1253401)) (node (lf 106114751733905) (lf 90167940087844) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134471) (lf 8781541979780278698016) (lf 14430134471) (lf 14430134471)) (lf 8658067517)) (node (node (lf 34636696870927) (lf 756690508969213980) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638710399003) (lf 7231763262812585050120) (lf 34638710399003) (lf 34638710399003)) (node (lf 9298154428528259072156) (lf 882808886426894396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293461))) (node (node (node (lf 1122437) (lf 3277149) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044227608610) (lf 7084360458003596869660) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194305118384) (lf 6936696425724523053070) (lf 869299194305118384) (lf 869299194305118384)) (lf 16711983273)) (node (node (lf 96217938927759) (lf 954870333587488792) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009381) (lf 990890333439754248) (lf 4094009381) (lf 4094009381)) (node (lf 1810637) (lf 792718205402873882) (lf 1810637) (lf 1810637)) (lf 2056371)) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 3825639461) (lf 98418102894640) (lf 3825639461) (lf 3825639461)) (node (lf 15101239449) (lf 8191147092427720228900) (lf 15101239449) (lf 15101239449)) (lf 140204578824383)) (node (node (lf 105014032031887) (lf 1144001176435408926) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504365) (lf 693629117995892744) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862815) (lf 891820483728162884) (lf 140202833862815) (lf 140202833862815)) (lf 3457315))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 3154436131) (lf 9297969747952281223198) (lf 3154436131) (lf 3154436131)) (node (lf 125908377247941) (lf 7231916388498450808846) (lf 125908377247941) (lf 125908377247941)) (lf 1925347)) (node (node (lf 792721505079378056) (lf 1144021518205829148) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11879702695) (lf 806234503587856410) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 84670985928730) (lf 14966972559) (lf 14966972559)) (lf 16443547861)) (node (node (lf 981886983952621714) (lf 1026930679290298440) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515687) (lf 1112497972765573188) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 1071946878650286116) (lf 8255152219) (lf 8255152219)) (lf 70927023611969)) (node (node (lf 53330676293663) (lf 1116998270368809024) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 8191093033839028895752) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313297) (lf 108860241739846) (lf 70925010313297) (lf 70925010313297)) (lf 3473717))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920724719606218145800) (lf 9372080991117006307372) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453701) (lf 8781532962685419290638) (lf 44535120453701) (lf 44535120453701)) (lf 61030076833839)) (node (node (lf 10182981059645553180690) (lf 1008913530189774888) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1450033) (lf 806234503990509600) (lf 1450033) (lf 1450033)) (node (lf 64327672045637) (lf 8117360113933724549152) (lf 64327672045637) (lf 64327672045637)) (lf 8389615675)) (node (node (lf 12684861595) (lf 1135030264486920288) (lf 12684861595) (lf 12684861595)) (node (lf 8120639541) (lf 130853897093200) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 891809488611885104) (lf 53332555767837) (lf 53332555767837)) (lf 3383707)) (node (node (lf 106113677893777) (lf 6641530511643681980440) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341807) (lf 7305793433487435923464) (lf 4228341807) (lf 4228341807)) (lf 15772459235) (lf 3375425))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 6641539518842936737816) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 882780302345797640) (lf 12953575611) (lf 12953575611)) (lf 7852564549)) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653543) (lf 9298113881832055013440) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 8781541969884674048014) (lf 13490512069) (lf 13490512069)) (lf 140203773452463)) (node (node (lf 5838675991) (lf 878300894926897196) (lf 5838675991) (lf 5838675991)) (node (lf 4362477615) (lf 135800424103968) (lf 4362477615) (lf 4362477615)) (node (lf 121510330785989) (lf 7305757417884556427296) (lf 121510330785989) (lf 121510330785989)) (lf 16980599003)) (node (node (lf 121508719763613) (lf 1117019164512288870) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120639529) (lf 8590909520) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 990888681219424304) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3195219) (lf 1335443) (lf 1335443)) (node (lf 1859747) (lf 6346436651858344083484) (lf 1859747) (lf 1859747)) (node (lf 70922862567457) (lf 6051225688587089690638) (lf 70922862567457) (lf 70922862567457)) (lf 16040911047)) (node (node (lf 112161729937540) (lf 123158389719136) (lf 112161729937540) (lf 112161729937540)) (node (lf 15772115117) (lf 1112479277041090568) (lf 15772115117) (lf 15772115117)) (node (lf 1794253) (lf 7231862351899992031258) (lf 1794253) (lf 1794253)) (lf 663601)) (node (node (lf 3825410057) (lf 878304193998700596) (lf 3825410057) (lf 3825410057)) (node (lf 864788446912512144) (lf 846775148047990832) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 9076798001593970114710) (lf 87969520812064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664395965)) (node (node (lf 86441664369572614550765582) (lf 1008892088102420508) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107355) (lf 8781289765007005958152) (lf 12685107355) (lf 12685107355)) (node (lf 53332690001951) (lf 8117459208518689669180) (lf 53332690001951) (lf 53332690001951)) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 7822284264148849655836) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 8781370833098833657870) (lf 565315) (lf 565315)) (lf 126459139653800)) (node (node (lf 927837191354318991) (lf 1144021517937393688) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1417381) (lf 1112519958971924488) (lf 1417381) (lf 1417381)) (node (lf 5436465167) (lf 7305793443383040573466) (lf 5436465167) (lf 5436465167)) (lf 8121131093)) (node (node (lf 85232590957988797898440714) (lf 963877535526600768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134702591025317) (lf 103359462211635) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950489) (lf 846766898489557028) (lf 16711950489) (lf 16711950489)) (lf 1148555360443547838)) (node (node (lf 7010483411371519295630) (lf 1026915282704957484) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 7305631303900850290696) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 990899676335702084) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 11745419427) (lf 7379508371979579588652) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 792711608333107214) (lf 1630279) (lf 1630279)) (lf 7181475885)) (node (node (lf 10403111059) (lf 954870333990141982) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155279) (lf 882790197346467866) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 999883788262293530) (lf 5839167571) (lf 5839167571)) (lf 974951)) (node (node (lf 4093878299) (lf 1008922877850550356) (lf 4093878299) (lf 4093878299)) (node (lf 1466519) (lf 108863664291910) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 1071946879858491428) (lf 14967087323) (lf 14967087323)) (lf 8658067521)) (node (node (lf 10625756967207516209176) (lf 1008922874427998292) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 792708306576998408) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450596896) (lf 1071965571556163654) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522871)))) (node (node (node (node (lf 548871) (lf 3211591) (lf 548871) (lf 548871)) (node (lf 8265006124671624773784) (lf 9297933715856727310360) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 8781541966586139164680) (lf 12819325103) (lf 12819325103)) (lf 125909316706469)) (node (node (lf 7379454317793767399558) (lf 107212853870620) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879653541) (lf 9298276011418640646208) (lf 11879653541) (lf 11879653541)) (node (lf 13490512009) (lf 1071934784022380558) (lf 13490512009) (lf 13490512009)) (lf 1076488969238724782)) (node (node (lf 10268893319) (lf 954870334929666092) (lf 10268893319) (lf 10268893319)) (node (lf 11215908654132681343016) (lf 1112519960582537248) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206597) (lf 7305793446681575456800) (lf 134705007206597) (lf 134705007206597)) (lf 17114816699)) (node (node (lf 18144022454287) (lf 1144052856904466556) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 130850474541107) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 8191345257408394657840) (lf 123709890928797) (lf 123709890928797)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 6641602571436743295004) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691421873) (lf 7305604285601620901902) (lf 106115691421873) (lf 106115691421873)) (lf 9076870067985174806694)) (node (node (lf 25840603750407) (lf 138551552508028) (lf 25840603750407) (lf 25840603750407)) (node (lf 128655344124076) (lf 1112496869227397128) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925327) (lf 8191093043734633545754) (lf 1925327) (lf 1925327)) (lf 2023669)) (node (node (lf 10805780631) (lf 1008913530995081268) (lf 10805780631) (lf 10805780631)) (node (lf 417827) (lf 135801497845808) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 8781650066171335786528) (lf 14430150809) (lf 14430150809)) (lf 1139548161054572732)) (node (node (lf 88521357582479) (lf 810734804009386014) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845856923) (lf 6936669400828223897608) (lf 16845856923) (lf 16845856923)) (node (lf 52232909938719) (lf 999902477678149692) (lf 52232909938719) (lf 52232909938719)) (lf 3440925))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 9298113862040845713436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 7231862345302922264590) (lf 1728707) (lf 1728707)) (lf 1925227)) (node (node (lf 11879456911) (lf 900827138327379996) (lf 11879456911) (lf 11879456911)) (node (lf 12685025453) (lf 1112477078420455438) (lf 12685025453) (lf 12685025453)) (node (lf 7449862223) (lf 882790197950447642) (lf 7449862223) (lf 7449862223)) (lf 16980582645)) (node (node (lf 120409073885339) (lf 1116999922857476160) (lf 120409073885339) (lf 120409073885339)) (node (lf 1098981675520925874) (lf 990895284127760444) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1117015867253227672) (lf 8781532974780047196196) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023841377)) (node (node (lf 8191210140627843072142) (lf 837768496401563700) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 8781370829800298774536) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 8781641078763290329156) (lf 1843297) (lf 1843297)) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503515783) (lf 9297969755648862617644) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 8117414147233648443406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1024045)) (node (node (lf 3557007379) (lf 1135014319085289502) (lf 3557007379) (lf 3557007379)) (node (lf 16040452263) (lf 135800021450778) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 8117306070738196004896) (lf 14698586323) (lf 14698586323)) (lf 2023655)) (node (node (lf 6241394717) (lf 1144030866671910996) (lf 6241394717) (lf 6241394717)) (node (lf 1368215) (lf 999907980940656710) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 846773495559323696) (lf 14967070931) (lf 14967070931)) (lf 70926620958785)) (node (node (lf 123705863954589) (lf 1035951069262037088) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905906333) (lf 792708309798223880) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101304993) (lf 1071978764487606352) (lf 15101304993) (lf 15101304993)) (lf 3178813)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 7822284261949826400280) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 1071931485487497224) (lf 17114325167) (lf 17114325167)) (lf 134705543946405)) (node (node (lf 10537279621) (lf 107214464483380) (lf 10537279621) (lf 10537279621)) (node (lf 101716705222793) (lf 9372081032898448162936) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646729) (lf 990869991937769486) (lf 1646729) (lf 1646729)) (lf 1056879)) (node (node (lf 14429708439) (lf 1135001672419401772) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783057) (lf 891811143516471332) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248672278) (lf 882793496485330976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2072701)) (node (node (lf 52229017165839) (lf 1008889889079164952) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416524441) (lf 6051171642093026263048) (lf 12416524441) (lf 12416524441)) (node (lf 8265136760400524181660) (lf 999895882890199088) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195157))) (node (node (node (lf 303109) (lf 3178845) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 8264916049926136627228) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557105825) (lf 693632416530776078) (lf 106115557105825) (lf 106115557105825)) (lf 16711999657)) (node (node (lf 81605370723245044522893318) (lf 878304192119652376) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538393350181) (lf 98415418146824) (lf 33538393350181) (lf 33538393350181)) (node (lf 1053962173398220994) (lf 8117360110635189665818) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2023651)) (node (node (lf 12416458905) (lf 1144021519816441908) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 1071955129416925232) (lf 1466531) (lf 1466531)) (node (lf 14430052505) (lf 7305703376888051138596) (lf 14430052505) (lf 14430052505)) (lf 69826438225983)) (node (node (lf 122608365609119) (lf 1008893187614048286) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026797) (lf 8117261021547782684680) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 990895280705208380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211553))) (node (node (node (lf 4764852231) (lf 3457383) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 6641602572536254922782) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 8191093037137563779086) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16040943843)) (node (node (lf 11879456905) (lf 1116999920441557020) (lf 11879456905) (lf 11879456905)) (node (lf 34637904994319) (lf 135799216144398) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714439) (lf 990876586591518746) (lf 16040714439) (lf 16040714439)) (lf 16980549861)) (node (node (lf 981871590655615122) (lf 963880284506996808) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 103362683920444) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 8781541981979301953572) (lf 1794139) (lf 1794139)) (lf 70927023808577)) (node (node (lf 53328528793629) (lf 864793392700719162) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665309) (lf 7305649318299359805448) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 990900775847329862) (lf 70925010329681) (lf 70925010329681)) (lf 3309873))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 9298023798844391161900) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 882783597659455502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449960495)) (node (node (lf 5704687645) (lf 878307491728326696) (lf 5704687645) (lf 5704687645)) (node (lf 131403384938639) (lf 1071955127940530202) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 7231916398394055458848) (lf 1744981) (lf 1744981)) (lf 2040053)) (node (node (lf 10805813403) (lf 1026943873429831776) (lf 10805813403) (lf 10805813403)) (node (lf 4362543157) (lf 122057803939920) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 8191237171017337569328) (lf 16846119067) (lf 16846119067)) (lf 3227907)) (node (node (lf 88521223381137) (lf 1135043455203901560) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298010295745849426076) (lf 8117414143935113560072) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7181492323) (lf 999920072146010204) (lf 7181492323) (lf 7181492323)) (lf 3309885)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 7084261378811794538524) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 990866693402886152) (lf 35738356162593) (lf 35738356162593)) (lf 13208400242012121219110)) (node (node (lf 11611119749) (lf 109964250185800) (lf 11611119749) (lf 11611119749)) (node (lf 6789194545579406164104) (lf 693629117391912968) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 6051252716781923729434) (lf 876635) (lf 876635)) (lf 8657952817)) (node (node (lf 2214797335) (lf 1008913530592428078) (lf 2214797335) (lf 2214797335)) (node (lf 7084346957107568115856) (lf 135800692539428) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967038151) (lf 891800695740088352) (lf 14967038151) (lf 14967038151)) (lf 70926889361469)) (node (node (lf 52228882915343) (lf 774704907478728732) (lf 52228882915343) (lf 52228882915343)) (node (lf 67624059232283) (lf 7305550239107557474312) (lf 67624059232283) (lf 67624059232283)) (node (lf 9298167940976408625308) (lf 8117450201319434911804) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326229))) (node (node (node (lf 11074084997) (lf 3293533) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 7379508363183486566428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194305118368) (lf 7305631307199385174030) (lf 869299194305118368) (lf 869299194305118368)) (lf 15369576617)) (node (node (lf 113810124972175) (lf 1008913529116033048) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686309) (lf 1112510063367127048) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 7231970438291049119770) (lf 1695823) (lf 1695823)) (lf 1859795)) (node (node (lf 32437673631771) (lf 1135014320964337722) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074917) (lf 96765614153776) (lf 4094074917) (lf 4094074917)) (node (lf 16711852233) (lf 8781442902787499622436) (lf 16711852233) (lf 16711852233)) (lf 140204578693311)) (node (node (lf 122606218076303) (lf 783718703803252776) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860085) (lf 6051252706886319079432) (lf 68723570860085) (lf 68723570860085)) (node (lf 122609976598687) (lf 8117459212916736180292) (lf 122609976598687) (lf 122609976598687)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 6912532515) (lf 7379562407478526738462) (lf 6912532515) (lf 6912532515)) (node (lf 7822338331541218279556) (lf 792711605111881742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056427)) (node (node (lf 1204243) (lf 774706001822973982) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 1112485875318915098) (lf 12819243183) (lf 12819243183)) (node (lf 16040714383) (lf 8191345245313766752282) (lf 16040714383) (lf 16040714383)) (lf 16443547829)) (node (node (lf 1286173) (lf 1035937878545055816) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 107764152664132) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 90168544067620) (lf 6241869851) (lf 6241869851)) (lf 8658067577)) (node (node (lf 10625612834976808796184) (lf 1135012668878323776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138589) (lf 8781388844198808289288) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555735073) (lf 8191345269503022563398) (lf 53332555735073) (lf 53332555735073)) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 8486340042399976734772) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 882783600880680974) (lf 40136939708425) (lf 40136939708425)) (lf 69826438324271)) (node (node (lf 10182981059645284696068) (lf 1026927928699289640) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 26941189365801) (lf 1112485875721568288) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820741) (lf 8191147090228696973344) (lf 6241820741) (lf 6241820741)) (lf 8523833451)) (node (node (lf 14832345243) (lf 1144037463741677664) (lf 14832345243) (lf 14832345243)) (node (lf 4362543145) (lf 130849870561360) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 8117459201921619902512) (lf 68725987057693) (lf 68725987057693)) (lf 3178761)) (node (node (lf 123705863938193) (lf 7084252369413516525592) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341791) (lf 882780299124572168) (lf 4228341791) (lf 4228341791)) (lf 15772475619) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 123708011454609) (lf 6862900447727854010392) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 891787498379329544) (lf 12953575599) (lf 12953575599)) (lf 6778560549)) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766217) (lf 9150593972437638709312) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 891790800135438350) (lf 110514274869385) (lf 110514274869385)) (lf 140203773255855)) (node (node (lf 5838725143) (lf 878304193461829676) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 1112510064977739808) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 846764696245076000) (lf 14832804037) (lf 14832804037)) (lf 16980598971)) (node (node (lf 14832607389) (lf 1135033563021803622) (lf 14832607389) (lf 14832607389)) (node (lf 12953526453) (lf 16576938064) (lf 12953526453) (lf 12953526453)) (node (lf 12839492372788973043740) (lf 999895880608383024) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3342675) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 6862945485923151052828) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 6493947546356924235790) (lf 35737953509409) (lf 35737953509409)) (lf 16040911015)) (node (node (lf 112161730035856) (lf 125357412974692) (lf 112161730035856) (lf 112161730035856)) (node (lf 15772115119) (lf 806241099449761800) (lf 15772115119) (lf 15772115119)) (node (lf 1925325) (lf 7305649328194964455450) (lf 1925325) (lf 1925325)) (lf 8657707057)) (node (node (lf 31338296188937) (lf 878307492533633076) (lf 31338296188937) (lf 31338296188937)) (node (lf 864788446778294416) (lf 882803945067020336) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101255893) (lf 8191345248612301635616) (lf 15101255893) (lf 15101255893)) (lf 139105000128732)) (node (node (lf 88521357615255) (lf 1026906486611935260) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845873339) (lf 639585922467348488) (lf 16845873339) (lf 16845873339)) (node (lf 53332689936415) (lf 8781541995173441486908) (lf 53332689936415) (lf 53332689936415)) (lf 3277083))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 9298023790048298139676) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 720654014295048206) (lf 581699) (lf 581699)) (lf 1117019166727536808)) (node (node (lf 927837191354310790) (lf 878288799225069596) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1548461) (lf 74775381041160) (lf 1548461) (lf 1548461)) (node (lf 6375989319) (lf 882790194729222170) (lf 6375989319) (lf 6375989319)) (lf 8121131061)) (node (node (lf 85232590957989897410068490) (lf 1008913531800387648) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134702859460773) (lf 103366106153020) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711753881) (lf 882795692287361060) (lf 16711753881) (lf 16711753881)) (lf 1148553160883421374)) (node (node (lf 8191075032088930599054) (lf 1135001673762045996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95507501207548606221221916) (lf 720650712538939400) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161129118) (lf 999906875724660804) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 15503515811) (lf 7896017206044386557996) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 7231970431693979353102) (lf 56630687899719) (lf 56630687899719)) (lf 8389484589)) (node (node (lf 14161240211) (lf 963877533244899358) (lf 14161240211) (lf 14161240211)) (node (lf 131404458762415) (lf 891811142845382682) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 6493992592248802672672) (lf 6107619411) (lf 6107619411)) (lf 974935)) (node (node (lf 6241361947) (lf 1026937276360065108) (lf 6241361947) (lf 6241361947)) (node (lf 1564839) (lf 135802974240838) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 7231970450385677025328) (lf 14832853203) (lf 14832853203)) (lf 70926889394241)) (node (node (lf 88521357631641) (lf 1135023663994601556) (lf 88521357631641) (lf 88521357631641)) (node (lf 103915996946589) (lf 8117360100739585015816) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101321437) (lf 999920069864292432) (lf 15101321437) (lf 15101321437)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 7084360455804573614104) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325087) (lf 891787501600555016) (lf 12819325087) (lf 12819325087)) (lf 16443547845)) (node (node (lf 7379454317793767399556) (lf 107212988088350) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 9372062987713613070400) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646789) (lf 78073916162062) (lf 1646789) (lf 1646789)) (lf 1144045712696787118)) (node (node (lf 10671546515) (lf 1008913530458210348) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 806241101328810020) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364932) (lf 882793493264105504) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846250171)) (node (node (lf 52229017165851) (lf 711652313672171544) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 130853897240686) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 8781641067768174051376) (lf 139103322218653) (lf 139103322218653)) (lf 3293455))) (node (node (node (lf 73733) (lf 3473751) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 7084324429206577840156) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421857) (lf 693632413309550606) (lf 106115691421857) (lf 106115691421857)) (lf 16711999717)) (node (node (lf 9961593097067773902854) (lf 139651064135806) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128655344107682) (lf 891811141637423112) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794243) (lf 7231916395095520575514) (lf 1794243) (lf 1794243)) (lf 2056437)) (node (node (lf 10268893321) (lf 1026927929504596020) (lf 10268893321) (lf 10268893321)) (node (lf 417811) (lf 990890336124108848) (lf 417811) (lf 417811)) (node (lf 15101255881) (lf 999887086797176864) (lf 15101255881) (lf 15101255881)) (lf 139104597278908)) (node (node (lf 122606352326807) (lf 864777999537930270) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224227824150620029082) (lf 7231817306008113594376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418591) (lf 1071960072789819452) (lf 69825364418591) (lf 69825364418591)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 9298167905236374257692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 7305649321597894688782) (lf 1859779) (lf 1859779)) (lf 909419)) (node (node (lf 88520417992841) (lf 954870333855924252) (lf 88520417992841) (lf 88520417992841)) (node (lf 12684992677) (lf 806241099852414990) (lf 12684992677) (lf 12684992677)) (node (lf 6375989263) (lf 891797393983979546) (lf 6375989263) (lf 6375989263)) (lf 16712114405)) (node (node (lf 102815008776339) (lf 1135014321366990912) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098979476296319140) (lf 1071960077420576828) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117010369560772760) (lf 882795695508586532) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023841345)) (node (node (lf 8191210140077751713934) (lf 864790094165835828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 720650715760164872) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051153) (lf 990899678751719492) (lf 53332690051153) (lf 53332690051153)) (lf 3359023))) (node (node (node (lf 9740061028098481635332) (lf 3424627) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 9371756731943835041836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 8781496933888400261134) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389435437)) (node (node (lf 3557007385) (lf 1144021518340046878) (lf 3557007385) (lf 3557007385)) (node (lf 12819226767) (lf 990890334647713818) (lf 12819226767) (lf 12819226767)) (node (lf 14295916691) (lf 8191093047033168429088) (lf 14295916691) (lf 14295916691)) (lf 2023639)) (node (node (lf 51131384602653) (lf 1008923977362178134) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023575) (lf 1071965570952183878) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 7305793455477668479024) (lf 16846151899) (lf 16846151899)) (lf 8657838145)) (node (node (lf 106113677910169) (lf 1135030261064368224) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 7231970428395444469768) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123709958095008) (lf 122054381387856) (lf 123709958095008) (lf 123709958095008)) (lf 3195197)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 8265042148516679974936) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 74775381278728) (lf 17114325151) (lf 17114325151)) (lf 1099004218327990436)) (node (node (lf 11611119761) (lf 107214867136570) (lf 11611119761) (lf 11611119761)) (node (lf 12416589993) (lf 1112467182413004808) (lf 12416589993) (lf 12416589993)) (node (lf 647235) (lf 8781650056275731136526) (lf 647235) (lf 647235)) (lf 909393)) (node (node (lf 14429642887) (lf 1135014320024813612) (lf 14429642887) (lf 14429642887)) (node (lf 106114751766697) (lf 90165322604580) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104419007622332438) (lf 891800692518862880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389615709)) (node (node (lf 52231030448159) (lf 1134990678645768216) (lf 52231030448159) (lf 52231030448159)) (node (lf 16711622825) (lf 6493893499862860808200) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344028) (lf 1071953476928258096) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3227925))) (node (node (node (lf 565253) (lf 3195229) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 9150359765465805717532) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 6051252710184853962766) (lf 106115288670369) (lf 106115288670369)) (lf 15503794345)) (node (node (lf 87420906365063) (lf 878307490654584856) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288703013) (lf 74774777298952) (lf 3288703013) (lf 3288703013)) (node (lf 14832738501) (lf 8191147086930162090010) (lf 14832738501) (lf 14832738501)) (lf 2056419)) (node (node (lf 12416393353) (lf 878307492936286266) (lf 12416393353) (lf 12416393353)) (node (lf 1466515) (lf 1112519961656279088) (lf 1466515) (lf 1466515)) (node (lf 15101239497) (lf 792723699739787300) (lf 15101239497) (lf 15101239497)) (lf 115457138711704186634747966)) (node (node (lf 87421577519247) (lf 1026907586123563038) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026781) (lf 8191047997842755108872) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658223678075989245982) (lf 999902479959965756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277089))) (node (node (node (lf 9597689991) (lf 3506535) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 7084324430306089467934) (lf 3154452519) (lf 3154452519)) (node (lf 11953940559313576148996) (lf 8781388847497343172622) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16846282987)) (node (node (lf 11879587985) (lf 1134992876326379548) (lf 11879587985) (lf 11879587985)) (node (lf 61026184060943) (lf 1112510063769780238) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 999883785980477466) (lf 13893165199) (lf 13893165199)) (lf 16980549845)) (node (node (lf 981886983952629915) (lf 1008916274136809539) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515699) (lf 135802303545404) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 990882084149657636) (lf 6376104027) (lf 6376104027)) (lf 8658083937)) (node (node (lf 35736342749209) (lf 900822189719748666) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 738665111048454152) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332689952801) (lf 999907975236288582) (lf 53332689952801) (lf 53332689952801)) (lf 3375413))) (node (node (node (lf 9740205152083657170950) (lf 3375481) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10920724719606218145828) (lf 8412616112101741101100) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489704943750) (lf 8117450176030667472910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523735143)) (node (node (lf 10182836931263069306884) (lf 900827139132686376) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 131404458745999) (lf 1112519960179884058) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820755) (lf 7305703374689027883040) (lf 6241820755) (lf 6241820755)) (lf 2039993)) (node (node (lf 103914654638235) (lf 1035951072684589152) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 135804584968272) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 8781532981377116962864) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 106113677893785) (lf 5829873772398985314328) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 8781496930589865377800) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 1071977666184069212) (lf 6913024035) (lf 6913024035)) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 7379409283991684235292) (lf 1351843) (lf 1351843)) (node (lf 35738222010401) (lf 8781650052977196253192) (lf 35738222010401) (lf 35738222010401)) (lf 13208400242012120989734)) (node (node (lf 13758734493) (lf 116561319952468) (lf 13758734493) (lf 13758734493)) (node (lf 12550791341) (lf 1112473779482869768) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519692063621130) (lf 720660608143589402) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 7449747505)) (node (node (lf 1677910025) (lf 1026927929101942830) (lf 1677910025) (lf 1677910025)) (node (lf 864788446912544936) (lf 990890335318802468) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967038103) (lf 990879885126402080) (lf 14967038103) (lf 14967038103)) (lf 8389566557)) (node (node (lf 52231030431771) (lf 783712106733486108) (lf 52231030431771) (lf 52231030431771)) (node (lf 11585104751533025091634) (lf 639585919246123016) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1826911) (lf 8781532987974186729532) (lf 1826911) (lf 1826911)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3342685) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 9297969746852769595420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305052832) (lf 720654011073822734) (lf 869299194305052832) (lf 869299194305052832)) (lf 16711753897)) (node (node (lf 783713206245908614) (lf 1026927927625547800) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685025453) (lf 1112511162878771208) (lf 12685025453) (lf 12685025453)) (node (lf 5436465223) (lf 7305757414586021543962) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 85231410240267290920763402) (lf 1144021520219095098) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7852171301) (lf 135801498239024) (lf 7852171301) (lf 7852171301)) (node (lf 16711852185) (lf 792723702961012772) (lf 16711852185) (lf 16711852185)) (lf 140203773386943)) (node (node (lf 122608365592731) (lf 864783497096069160) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064438813) (lf 6493974564656153624584) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579551) (lf 8191246189211708604484) (lf 140202699579551) (lf 140202699579551)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 6912598055) (lf 9298113863140357341214) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 8117360104038119899150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 876645)) (node (node (lf 221203) (lf 878300893987373086) (lf 221203) (lf 221203)) (node (lf 11879702671) (lf 846775146571595802) (lf 11879702671) (lf 11879702671)) (node (lf 1071978770998018190) (lf 8781641055673546145818) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16443416757)) (node (node (lf 2214830107) (lf 1117002671837872200) (lf 2214830107) (lf 2214830107)) (node (lf 2023609) (lf 135802840023108) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 8191345250811324891172) (lf 6376087579) (lf 6376087579)) (lf 70926889590881)) (node (node (lf 10625756950164884652056) (lf 1008916277358231624) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 738665114269679624) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313249) (lf 8781641079862801956934) (lf 70925010313249) (lf 70925010313249)) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 7822284277342989189172) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 891790796914212878) (lf 44535120453641) (lf 44535120453641)) (lf 69826438291503)) (node (node (lf 10182981059645553131524) (lf 1116999921246863400) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 35737416622125) (lf 87966299349024) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433477) (lf 8781442900588476366880) (lf 7852433477) (lf 7852433477)) (lf 8523833403)) (node (node (lf 121508719730843) (lf 1117018065000661092) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362543129) (lf 135805658841168) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 8191246178216592326704) (lf 68725718556701) (lf 68725718556701)) (lf 3211529)) (node (node (lf 123708011454621) (lf 7379400274593406222360) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341883) (lf 8117450172732132589576) (lf 8523341883) (lf 8523341883)) (lf 8634112179769926238370) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p31709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ec2828f469ef31a8c6f84f778d4634927bac6cd0e513dce35186a51bb53a0622484b7092600fc7404f7188521c644ee4f6f8892011422f4f6d9b3a1c646d04f6b824201c26ffc3331bfd3da64a389510ea6253224bc0370932125c27e858708aa219e41d886710093d9e38587449ecb0bbc1b84f6188123d840e643af8666103c1d74f479e8e16627b1c5df0b093ba619983ae89373ba424d4f6186ba10e27afc7b703b91e863d080f910fe1e4a7aec65d0d813d6e1628e3c9eb30b147abc21f055d214e43d88529eab19641564f53841e082c1c8843a9ea313ac3604f4f885236c27a6c5df1b613d2e1798c6a90db1c646d847ed90da1aaa24dc49b09321fb2761cec3148d3d26010824c9e8f025c53a4f2185e619647904f45884634923f6c3c9028638243f64ee987323cfa727c595096a1b5c32b87288a0b12ec26484bf097a1c5438d85990b262e1c6f88b8302ba05f427a850519b6372c06f8e4f1dd2305a7a1c3af1e7d3d0679b86c09e7f0bcc7714e4f806e125c090847d1c9d1e56433878280f31dfc03bc8810f29000603c800100ed3cf608d82109e770da421c45058892164c28685051e511e5e43a87969e731e8443f87fe905b21ec4164f37889e196c25a4f358cba196c3604f3383ba3cc63d0887f0f653cbe02b80c901853cb61798ee49d2315947484f2b80ae00ec06480888f731fe43dc4f29896a3c9e32b86550d813c9602380709e4710840f04f21856200840634f1f87320ac278ec449007e124422f4f1b80420ac278cc1ab1d893c5e06f80f69e2b159473785c69e270e641574f118ae2055a787c22505613c3639f85c69e17231c0f888ca9dd701047754f09889e1b02783c6591e053c162b28ed89e070b147284f01843e0aa277fc21f04913bde0ba8ef701451fbe44087ee9dfb0e4421c4efb8ba2161277cc38f08753bde25281549deb00640ac4ef389660ac2778c0411daf087c76b4eef8ae2056a3f9c8670fe53a1624d84991d093bb628385949dd70b1405447b790ce1eda774c05701923a72773c881106d3b9632c868e9dc71964158802909693b860658edf85e6031276ec0cb1d82005c0604edb9c6e161276cc65909693b5e16282489dab0bcc32c8e509da717a425d81830aca171c2ca85990e723b4636b87289d9f015c06480c09d9b05bc2c24ec9889212e40218ec89d97041c4144ec98c26117a763c65905613b162b881549d8729d404b89dc9d8312ec0658ebf8306028a75ec6ef0dd6172a75dc4a509423ae637786eb0b813ade25382eb04460aaa75ac1c3082a031a759c4a30942122c7214eb18c4a1a32757c2e90185116e24786f70aa6116c3204ead874a055a3d3c8670f4d3aae1618ea9843e0932753c86310793a962518ea3866e0cd40154ea18c4a12142394e9f85e6031a74ec2f301851f5642287d49d37208c41f8e9989c212642c14e97835a06c41b84df984b237e2431c84510c5172625c80a888c3011423045c58b9212ac2e24e95895a12cc2e147dd8dd610443ee47458dd61d121ebc3d70e0e1ca2749c33107160d323c3c78710fe1df2748c5e90b31206640c849e9d1f200440e4e8d881610ea3c0c8750f012176440885c9d17157c0ce81409d130da42204e8783fe10fa742c0df02813a0e3c4880191022002740c50708b939fe3728df89cfb0da409c4e7b8266021a73cc51d0b8539de28086c08fb31b841bd87d890ef105434648298dc21b1470286f310ee20a270cc3551c321f2273ac6d9069d38fe0d183551c7e1eba739c6eb0e021d02738c33107be0e1c36c834c90ef221443b47cd90d61f321a8c33106a139be380872890fb1f34435887c9cdb0cc41c3834c90f30e1437083290d8e08c43ecc6f306821f6443c41cb882e07120e3c1c706d2072a735c8810f6939a620584408f3f21ec3cf4e67905e215643588548fb3220c3ec47dd8e1a1d123bdc77b0fba0d523e5c87b0f95399635d83709cc71b741a74e618dd610543a287470d760b8c1b84e5f892a04cc0454e5d88f62aba72dc2490c2d396619986eb0e1a1b021a5c33106950d3e198834e9caf1c646b946fb8df60e7e195839e9cab1254044485190a222143e44e538e021d0a728c21f0555393e22a8e4d81f2392e402879990ce1e62397c56b02a90d2619883488e571cbc357872a8ff71b5c396444386aa38643fd443f88860d6421f4e498306391e02180a29c8b102c3a24e438a3a11c2720c85f100721d44014dfd808637f271fc87b0fc111ce22584729c7b010c25c80a49c770b2c0524e018182030c0448087022a104c1ca8e009c730b843464e3790ce20ea71ac4450c0e115a719c4450c0e00e422b44ed89da1b02718c039088a115c11f8e2f900e1f1642287c49c5b13f42c34e2b8ada1b02714c2d70161389e2b884b49c4b00e4139847d009e01ca058c0910161388e010801b1c430a640444e1f8722110270ec5150d5620ac441886c901721fc4054e1b8f7e22043bf4e19910a1f7270bc029004218942394e158242077a709c0550161384614980889c1f105c3808e029c1b21fc3c34e0b82560dc2704c87f0f41381e3d188810f111f0643a87c0909721344254e0589ca1452701c6eb0b761d12700c6ed04c60dc26ffc4110e1a0eba6fec4b908bd1a16375868504d618b26fdc67904be0b62142c297050a0dc26fcc5f10c39) (ReplayFast.packedGroup 6 0x31ac7698dad030612ec7f680d71ad23f4c7f78d9b00663fe450c8cc10e5e15ac7fb4a19806601240ce8a19015e1e243d187bf0282003c1628d430c0e09cc11e4ff9806612ec2aa855f19821cbc7fbc019004e02a432c82c5096a350c26a86071b4611f47128ff59f6e115a7f7c18310ea3b4c6d68feb18d63e2c5f980491fde3fd47d5cfab19813fd60ce80af1fe71e243d18ff181be05027f7c1830aaa3ea27f6c1830976028c00c872f198206744cc4feb89ba3b72769c4d91da53fa625080a29fcf181c7f2c2c51a853f8e23e84549fc304cc0464fdb80823f6a7efc8350b053f7606b8fd49fb70b1405048658f3a21927ecc2c101413f5e3038d429c8f12e47234fd5858238f27e9c2b3056e02a40208d429fa3012471445ff899a13446d681b318d5088611085fe9f9f155c40c4fcd9b623f2e38c85868fd71fac4444fc9893a1612289c01b055513de30686150d8113a627e845881c313dc28980e109d13cf620c8f3d00dd3f1e007823c9f8b173443685849f7f38242ae8fbf02813f0e3dd88869f831ccc6d84fbf80221f7a7d0c55d1e83037c0a24f2d89260232790c03d0516021278ac4311f413b5676a8d689e1b13547584eb3809202ba750c2e90189188626a84708bff182c31085fe9d17034417484dd0189390e39b8da29c0b12b4155462789ae018c063426f8c4e09ba700c4d909a636bc6d18df985ae384a442c19d1082220e00480ae91031894239487f85060a541b8487b89ae018c06048759b5e1a546d848719c1a111c02a8e130ee202bc16882d7042a062c4388dae90e71374790487189b2211476385c70e1a3ba2437c4bd01a2031406082e900c636bc2648da290d70ccc7a0484d89b23c523ecc0571c011b1e36387d8908b1364786484181263a2a418c6e51bf11cde2698e428c3f1b9430f461d8dca187222ac44508a91166222845888af111422b45158dce1452379c6e71c091b8637086f28a2f1b9c28b46e38dc61cda0a3c093028d04fe049813e828b024c0a241438126050a234c44708d111b6223846c8283024c0a040b3812202ca1a0c329068102d604880b4815f0244057446b888e11aa413c4dd1e59204e02e8eb28ffb135475047eb8ffa1faa3e9c7fd0fa51ec63fe87b08ff321ec40947bb90f61eea3bcc7f90ef11fde3fc87f68f8f1fe43e347ab8ff21eaa3cec7f90f391e463fc87909023220440847e191021f823b9c8810ee51efe44087be904b2134418421b90d6086a3f6c8830fd91f9e44187e68f9f22143e747f5908a1fd23bac8750ee9203e43a880e8fbf21fc3ef477190fe1dc240bc87f10811aae43986aa902b21c4355481390de1aaa274c82709d1204641284e8893f205c24f47e3902a127a3f0c813093d1f7e408849e86ab1f8c1aa47bb8fc20d523bbc7df06a9086e3dd821a802b1ddc00a47738ee600523bcc77900291dd63ba80148ee31dc400a4e13899602447094fbd807e117a729c6eb1ca5118622484609c8b1bac7224477889611da237c44b08dd1d0637587408e931bac3a447438dd61d0a279c44d09e51176224845c8e8f1bac3a340e9866e03a21a6c331069918b6376862c88eb112c23a4471889611c22ffc44f0bfd118e224846288bf112422f4e1789aa385a292c6ef0a491436224850c85eb137417a4dfd889237f27ddc4f50b290a8e01282a302b13ee615e8e509f6f20043bf4fb5857a09327d9c2490dba39b27d8c44508ae3ebe3008fad851a09327d5c56b1f51143602284b70a1a18542314fa98bda3bb22b4c4d50969159e2b485669ddb12dc7764fa789a639e27d2c4a109561652434c84510d13e8e304860f0d813abe26e8eae9f2b035c25d8f949f4310dc7c94f9f81b2023e24a808e9f3b1c1c1574f9b81221dfc3c48071015e046c0c5820a9f2701647c94f9988620b9c1924f9781ae12ec0c18f958582029a7c5c0d31f153e4e02d83709f23035c75fc4bb1d7d269e30389a69f1f12545f94e49896e035c7244f8d8e2a15542c9485190a209da7c5c4bb03063e2601d80a28f0b1fe43c24f87896e39227c2c1790e5d023e0998299011b023400b808e9f071c0c36a87289eef196417082aa9ee71c842c2449b89361a9476ac6a31b613a7e18581e48937126c3528f73098e1a8c6f7425385220dc2125c2530036092a39cc72f003e3a7a17ac06105ea030a2b3c5670d8114162b5817d0e5e055c00c801f01520a7c063449b897a126c0d98f73097e1ce406284c905e63de224dcf73097e3ddc0b58f730e72141425f84c91ef23ddc21082fb087e126c39589dc89373ddc21084bd0aca3b7c0c581bd0976126a282cf730e72141425e84bf09923cb47bc4505897e1c8476a856509923de47bb84bd1dbe16ec2824f81892a021a753cea70ce13dfe42283990fea0f227bec29b06e13dee01a833d01fd1f961aa87fd0fc91ce606587389e1f28e40fd8a748e731ce417d8f73097e3ddc21082b91daa1c840b7843f0e5629d404b8a469dab1a8c6f547a391021e8a735c2c51da9196e32d8f0e90770dc403082eb018d20de73588368f2b1e5441d4f478c9619242fc862c8e73032c17d843f1ee612fc7bb85e7097e13247bc82b9084212ec2b284bd1e8e1c5439c818b037a126c0b08f438d46336a24dc2b90d4612f424d8cda8e7312ec2b28f0d0b8e3c5439c86b10dae16540be8f429e8f)) (q (ReplayFast.packedGroup 6 0x4e070866718d606cc6d681a91982157c04980cb031605740c181eb1f9a36ac3d590051982024c3d387a90f8a112425c8e3d05660b041628d691a8600d4770849f00260c2c44c4ee18c9a193c6d784dd05e612d40618f1b03431c441d740138026111c0d0823c8ccf03840c58ee11fee034c5f98eb30f1220047e98d9b0066199c6a1860709d1199e070818b1fee034c5f98eb30f1202447708f3d1fa6366c22287e10c9e36bc32681e9168e2d2c02082c51dd6087c7ac8e510946103c16882ed0cce40361b89003821e044c0154fd381c2062c7fb80d317e6035c6b48eb30f161e043c48ee70f7e01240f48ee11e7a024425c80431dd63f4c6a18273006201cc037847908be117430084f5048208f400987e101de386a7fbc0e11dc2062c8018e471b363fdc5f9803b01420acc1628d430072181c2748807201a1f14005804700aa08f46d18271091a0222806c0e103161ffc803ce0d015d3fde7238d9b200e0acc16082c51ad2350c75982730c0e3fdc27150079c8e366c0198049014e0284253801b00820aac6a182d10c0e02d474184e8a00703847708f3d0122062c0ae81e71f9a1eac80190059b36111419d8818a0071e9c3c6818b00863acc5f99003008e015404384871b45400e0c58fed8f4e1e3405741a18342368a7e6c15d02ea3fc46604f3d8aba155c66081ab1b593b86070818b1b563e2c25d818317e601247708d9b00663bac6a186071f9a035c0578d690f121e2c7e982731e793f3625d8eeb1a8600cc02480a705660b046b48273015e1e243c58f3d8f7e20043c0824108b203cc0374f1f8f1202ba770cf8b17e601240c184bb01c2062c72480431ad202bc3c587811dd6350c018827300e611e4283845c81c321d407089a78cca3b52333c037009202c43c4880109d218043038d4305220932271c99d058a350c27189a68ccb035c160881100360282331c2c11da90cee27e80370f4a3824401883509d2198c2c3417389fa00dc33386650b0e219c27440e190ea05cc070833b094e057404f817519823b54758c03701be15741708fb9055a350c1cc8607028a286679c84e88d7b007c04344e388a215dc27e89a30db6143c35e8616867721d419d80e102e6138c5f9803b01a6028c052815d02ea0b1401b84fd1982350c2ae860709d2201471b8fcc89c7024443a865901c211140b980330092138c00d801d008240146a184fd0c0e116440387ff100a20243e287df1c6e1e144088d6904e601bc70d82b71fd920461608f768f5b1f7434946ab8c4a11ba271c4e30146035c6b48eeb1a8603843038049006621d432c817309d21ffc4048e0d0f0a02c471282d11e79138e02480e10066024443a8659088a05cc0ae8175198215747e282b3012e0b041628d691a86181c13984e91e3e20241688a18867f1ffc2ae87de81c321d4070833b98d6137477040e19b36010c25c88750f5a057472380a901ae034c1598d6917e6012432c8eeb1a8600c413980e10026111c6d184d5034208f43de8e0d01620b4475841a18c0212146fe40e182ba391c06b80d3097205cc02180a905663bac43a84490cb240140b38cc11c4e36b46b48bf31a8609cc018865900920244803877f0efa1e143df87e11c1a194432980b1015e0b4416a82d30342038400780ed047103863df80310cb22d1c5a28b491696400c10a82b1075a123c22f845d0c0213d436d824106760cfc3f286ab09c6204407086c10a22368c2fc84d508dd401e6b48bf31a8609cc018804901222d1c5a5806f00e603bc07584792006117c22e8503042a180436d82410f7a383405882d105620eb480347ad9b361eb4723900b81ae3b52804c45f08ba140c36d90078c121b02713c4d91c4d40162aa8557096a13646d6500380621dc43be87bd00e608f423c860108bd400616880b09fff13d47fec49108b93fee01a824101fe180427a84629ff3124c0434f8780ba00aa3d6c7ad1da92376074802a8f5b1eb45f980d31fa91eb60ba8cc101be05cc2ae8875009200bc7ee8d690f5a025c7c386591f8a111c46e8da3033a13546d68625090a3fae28e846e9f8b037c2ae80911f560b4405887890f461dcc7d082151e253eae15582ad042a0e643ba87a502893e1e15b8d43043e196415582af05a20e640588e0702891eb67ee8d69009205cc0ba8cc10aba024402184b910ea38f41598659058a350c1398f1f05a21eb42238f3d9e1a368a78fc02f009202c43c4878f0f163b9c3ea87811f8a3cf418647ad805e037c2ae8a19107e206478f87a30f5a1dca78fc77f00e611e422e84f51c3719842c34a1981be1eac3bc87ad9f42085478f417390ea07445a28b491b563e2c25d818317e63b4c6d68feb18d6012450c8f8701ae35a47e98fab1b3600cc7758d430c0e09cc7fb80b1015e1004169819d034205cc3d687bb024a0cec0378e1b04813fde01987890f7e20041208fef81ea11627d5cdab1f162fcc43a8feb18d601247698dad03063fbc057819d1f553fbe0c184bb008602a47c380d71ad23f4c50c8f8b17e621d47f58c6b00923f943c587810f121efc018827300de01cc23c845f0c023fb607782409f0f28647c58bf310ea3fac63580491da636b40c184bb1f0e029c0518d9b0566006401680410e5e350c6608607033a0b046b48273015e1e243c587bf0f020904077806e94333e2c5f988751fd6) (ReplayFast.packedGroup 6 0x110c02b80c90146062424880891442137476781b703763df2510c043097242646d749ed93be27a423389ec90eb136c0de8ece888721d425c80430bf6110c243845d1bfa1b6c02e8c6b211636ac22480131a0e2d1c5a584d508e211cc27585f91e4e1b0439b8527096a36b42ba81950ba606240e38a2090eb17ec2218c6b211636ac6d784b90086121c02e8fff0892004c68387371b5a155c26880910c9e42ac705800d2165110e8458dab0bf6124425c804308ba37f436d80131a0e31ac6d18055099642946608fff08922d1c5a5850308863c9c85b44438972010c6d7908f215d10ae221842a8bf721d42fd806309ae004c6838bf3211636ac02184b908922d1c5a590691bfa1174238847309ea1b6c27585f90d821cdc6d690b120da3302834c48310e917ee635908b1b562fcc43a84830026341c090804920d636b48348cc10ae237f425c804308ba134c22484b50bf6134c25c8449096a2d1c5a590ad8cba3b72834c0131a0e00bc02184b901be15740c6909f028211e43d2845d0f2e41a2835c1950ba6415243acbf3008612e46d18875215a123c6fe845d09ea004c6838121005e422c6d584b9168e2d2c85c8daf217a42fc6d68e0b009e20e441f87810f7201bc8358ea1217635a285fc4491c4e195c32a8edca17b013c0098d07024200bc8458cc10312037c72380f9019a1e646b4878300de42ee13986131a8542e602184b921331a6484c8d689d43033475050ad90ea2fcc6d1804f211636ac25c84490026341c63584cb214a330424790ad20db197483650b79c4e42d68558dac90eb368c5f9908b1b56010c25c887509b636b424790991ad212e4021845d09ea004c683804f024200bc7648d4304e601bc3bf8ee71c1542ce71b849ea163155c090802f01be063c3d0889890eb2fcc6d1804f211636ac02184b90026341c635848f08ba13d48558dad09b221d2857c6991ad142b625c8043168e2d2c80450ab9c164124854c791107d429e1d682aca14b037c82e50a38cba12d2850c2c101b54136024904ca13f00bc0248f6b0efe1df43d18e0d2099427615281569f07112425a850708c63e0c2cd509b831a3aca84cc0cd2119425e283848308b9425602184b921270b040545091808612e4847c0d5211b0b040524f1f8126111c02a818d0ee63c7a845c0430972141c844c48f08b9421e06f80131a0e1dfc3be87a31c1a419c8268dad09b631aa842c5e70b25420e6d78f051b59420608d808a9efb0a1c7be507f826e04bc1b8507d892a015c0438089026e04bc1438f6506e206ec05f4fdf8aba419c2e98e091fbd41ee4409012a0f313343ef50778f3a20fa83ac453129141ce2f38594a0e30e6409f4f6585d63d92837c4f51c17174c705506d8aea12d2835c0131a0e062c0de81df0ba636b2834c0131a0e13d4090904a8faf1f5c1a04197824203dc000837706821f5c3ed877b0f9a065c13b841d03b9419e0c790658abe0502831c4cd0026341c0c7855f1f8216da830c55d031a050482fcf3103bd41762ae818d1fda050282dcf271c4d41661d483ad0e85415e0c580aea0ab4124829c1df20a31edc3c64375824607741ba80f6a09f019c1b85049899e4122826c18d1d0a02ba825c0df01f141260ca80aea08f14642794fb5843e3ed2822c04900e1410e32c8e26a0830aac1578261081a0be281fc5d10b0140f6155801b015140ee3128644a0730bbc05f50378c5211d281ac4d509a636bc6d682d7206140ce16d82aaa063133c0ce80b2a05f101c21d4e9d89ba3a72816c6dd06a140ae23682d10c321a32814c2f30561409e3008456a04b15d41d68158a0471e1c037501b899e406a810c0250499407e1c6834ca03b15cc36041ad81a23a2c17482f5036206b474b8285086e0c9280dc19d015d220626a8880a03313f407c486f807e21ba80bc87f0109405636f834ca027403c6d7501187064012807c69d1b61402e208870d0e91401642a83549fef030402f83709fdf13447e84fd3888a013c23e8779101211527e6cfb708a93d2e26d85c69e7b157c40c87ab02813c6e1c4834c9dbb140c28586c09c17155c2c141318262382a758c46b08aa202c3ff4e4f8a42046250cc40d1dd1269e27e84548bff11e47f540e1856e03846a14013a016004a070c6591eb2394425a82f10ade3ba2009c013097a03842ff47c794322262331c04105960282070c01309a236bc4d38013097a03842ffcc6b0cc617fc0d98daf1b5a0bcc26380c300c6368a331c7c70025038600984d11b5e05d4660815d01c236ac3318d9b1daa19641608eb08cc7198c71e486f890e017404347c790de21ec333c49b1ad107ce39589c681c3004c25e84bb030603842ff8daf0cce07cc0658c6b0996133c6d18dad089615947278e908ccf004c07085ff1b5e060c25d84bd0146006c00e8659096a15ac2b281a11b5a0ac42678f4a81c3004c25e8edd18d613442678daf1da636b2009c0e10cce31ac0d480cb002619343278daf09ba0bcc0618021056237fc41340138f8e36ac3338c6b0196004c7238d9b088a03840d98dad035233042af809303163b8624f87a71133037c0b381408f8f199c63580cb0026391c6cd844501c206cc6d681a91982157c049818b1f1612ec7608bf3014e00b400e80410566350c06f860705823b846b4849f10321f8c13987a70f8e200c1208fef0281))) (q (q (ReplayFast.packedGroup 6 0x3b3c064805700761c3c0858f808e1f3b3c79784130192015c01d8b47169612547be80888b63032402b803b1f010a9e66081b71b36004c6838b4516920a9a2a4c55d0f8e198c7eb435380764232153c18d0996015406f80371e3e02bc3c4878b0f4620044078f4d027e0504236846b0ac2158c2fb845509fe1fb43fc882b0fd214541a9839e832f0a9c2d88197003a005c00c8dab097615240098d0717e604840db8d9b168e2d2c23c847d1b461cdc26b88811b5a11cc2388daf0c46146c74f8cc102fa15ac3978159096a3f940dd870f0a661d245008db09d3f16c40cb8017036e366c5f9847d1b4611e42a484d708e214444408daf003a1cdc6d680131a0e3d343d1884320c50a9e2d88197003a005c00c8dab0976152474f8da309ae3a84660817d0ad6056425a82a70cb2030c79fcdaf019a42ba750c5491d3e368c26b85b1032e01046a180170026341c5f981211d4236b47a687a50f023cfc0004ea19d3e368c2d88197002e1ce274fc5b1032e00646d584bb0026341c5f98121036e366c01b804f1ed61dfc3c188010f6e3a7c660817d0ad61cbc0c581df0b9a419a74fc77f0f462fcc02785b1032e00746d584bb0026341c8438f4d1b5a159476c8e9e8b6306dc6cd84fd0a92004c6838bf30242149c6d1844b09ae018c750847908e2144439b88811b5a36bc2ab85d31c16133441a88171f8216c2750c4fd006e269c333c80510121e643c285fb9f7603e2293c037009e11f42fd41978a92199c03184d7089636ac25d80131a0e2fcc0908b471696065c660817d0ad602a425a909d037a36b4750847908e611c4311851b110236bc7f285270a66166c6d88e7314031ccc5004fe58b32165436b87030d813f4624488809f7700240384ea18a9236ac25d8197198205f405186670ad602a426b844b096a03346b480131a0e2fcc0908fbb00023a8406e82a502b13eee05180cd1ad202a41398fe49d4312ec0db8d9b006e1dfc3c180770f6e03e47e88fba832f1524333806309ae36ac0098d0701be3a848418dad1e9a1e9470487810f2e1ecc0cb84791101420e22584bb0aca12d4836c5650a3a179c23b86830b813a8606f85490cce018c26b80131a0e36bc7508dad1e9a1e9470487a30f021e5c3d98843032e11e4238851120c5065e0db8d9b006e004c6838bf3024203e427f85490cce018c26b8b45169201c4000804b009a065c79fc2731ad20b7c06680c29d4315243338e8580c61ce622584890e6d199e6d18dab0a9241b46d684db1d3e199c0be81bd0e71199e6d1906d1b5a15942a484db0026341c0db8d9b17e611f402780371ed61df4405877f0f4612ec66085e71e7e3a140c58ea10ccd3cfe26d846b0a2217046ff8f3ea0db004c68381b71b362fcc23e804f006e3dac3c187b70efe20043d184bb0a9204847a68cc102fa15ac05180cd1ad23f44833c5951fff13d422a4fd18026341c2e68f4f03c93d3606f90669d3f2fcc02781b71b3611f40098d07006e3dac3be880b1b5e132423585110efe01dc6d5854909b6159474f8cc102fa06f40ab85cb08231c3420887429d3f36ac2b2854909b612ec0098d0717e604840db8d9b006e037c07c84f50bce164c2e185c11c87070c72945ff909620522a4c0131a0e2fcc09081b71b3631ac02485490032005c00e85ff1b5641ac71a8dad08f211f472145ff98d612ec2ff84bd09a2133c84145ff98d617fc6d184bb0092004c6838121036e366c01b8b4716963a7c660817d0ad61cbc0ac818b081e3acc3c5878d0f021edc03881df08f2173439b85950b32073428085090e0e1484360862308e93a7e0098d0701be063484f8eb308f21e243d18737108236b22ffc0490026341c0db8d9b006e132c23e909f1ed633043be817d1c1a1cbc0c58eb28a932fcc63580490026341c09081b71b3600dc7ff8da30896152425084bb1b5613f48358e351b5a11e42ff86250e6e14746d7801f004213448528cc120d21e243c5807710021e0408084e900de0ce4300860704e241b22a4cfff1b462fcc63580490026341c09081b71b3615246d5906b1b5a134c71a85ff0c4a3ffc6d1844b0026341c5f98c6b009204842a48dab20d636b40db8d9b1c6a11e439b8021003e147426985ff09fa00dc6d784d1214a33042b88f4d1d3e036c7e890690f121e2c03b88010f020404274806f067209c411a906d849e350a834c5711b5e1344759818b20b3056c82c85ca9fa3012409080370c0218c427487ff100a38343db80b11d660794168818b08320c7c04b81549e9b004c7a68d069d3f36bc26881b71b36004c6838049024200dc8468d691fa21e2c3c687810f6e3a7c0374e35809200dc2fdcf6b1f6e269a2a4cfff1b462fcc6358e350bf636bc26a86250bfe36b42678549144233022fdce351ffe368c5f98c6b002613442a485fb198115260db8d9b08f201240098d070122048401b844501be063475987890f161e3403b87a30ee61e043db80f901ee210410a806f03be13d419c8dad04e208a42e684d30bfe14746a185490c5e093a71acbf318d601240098d07036e366c01b909f1ed633043bf817d1002028c05480db059638d46a14fff97e631ac02480131a0e06dc6cd803708fa427c7b58cc10efe20044d38dab097628824d3c037134d288600985fb82fa110e05190a1015106de0098b47169612e4021908b0bf6) (ReplayFast.packedGroup 6 0xd2a070c0e1032e2d2c5a3805700760a9c23c80c90112021c0978f7d03861fe483e8cc083873b3c2098f2e836f136c0e18ece81c30a9c23c81b71b36004c6838c6b01c2128425d8dab09fa0b4c6d684cf032a382c2e98557215620d40238055102e368c16ac5b30a2211c2169c19705a6330416a80e1097636ac0db8d9b05fe0acc04f809b09c50bfe0db8d9b054e038425d8dab09fa31ac23c8197007600dc17f878900ee2004274860110e10bfe2658055094e129401d8b47169602bc709818b05a20ab415583a9004a00840aa80990112021c0978f7c85a731ac2a48d6901c212ec6d582d30aba368c26582fe8a9306dc6cd80e1097636ac27e84a718d602441538197006e11140098d0701aa15242db8dad099e382c2ab883510721f7c401864f09d236bc30382e11f72350a2dbc0d5094a11e401d8b4716960a64044808d003e04dc7c981bf02aa056c04f840d080a0c722a4cdab006e004c6838cc1031206342a442ff832e004c68380df031a05043d3878d015e015416aca4b1b45038663582a708f2065c0db8d9b0026341c0708da300ba0bfc6b482d51b5a133c0ca85b71b5613f470585d30aae20d47068817016616cc16b85110c4236ba2dbc2ff1ad20b4c660819700ba0a9c23c803b036e366c01b817d0ad602a44408daf05ae02cc3c4878d10021edc2db8fe708b116de27a885b0b290dd626a8f2885ab03846d18a4b032d0b4e0098d07032e017404882a708f206dc6cd8037088a2d145a480df031a292c6d684cf1e9a157c3d28e090f4e1e8c24f87970f661e344218375206a40c4824847105ae0b4c16a80510a221f942d985b71112176437e86e290270b5c05940e198d606dc6cd80131a0e015407088131b5613f485a81b71b36065c01b8a1f1ad22134435878900ee20042748fe70c0206dc6cd84fd054e11e40cb803b006e21c67eb82930496093419c802121020402435c571099601540588353015e0b446d7818b0cb2389c013802902aa025c155484d836e366c0cb8a1f1ad213f401d8037014a21343c488011fce13a2426c571099601545a38b4b1c0202c41a982d11b5e0b1479b8ee30cb2350c1d68e270c0e113444f88a70db61b02409c0e118d6132c02a8091032e00ec0098d07168e2d2c0be856b014602a406a8d69109a36b40ca90490f121e343db885b0b2a166427a85010a12204c06e815902aa1c1c20781cd0d82044c22782a30055216e0098e9f1a0d21360cb803b02fa028c06a8d690ad602445a585e71f7616542cc85010a1221343c4881301ba0564383886b09b2404a426c5e7015e0d4c0c5884d1b5d204e0cb803b036e366c01b844500ee20043b980ff08b2085440940e198d6132c02a80131a0e330406f885b1b5a038482e8daa90b7004c683818d099601547f68f4c81c3330406f81b71b3631ac2658091032e00ec01b80131a0e15942f382ff1ad221c478f87930ffe085407080ff08b2204e19c822f0c02350c149824e81c3004c6838c6b1982063406f8055099602440db8d9b054e15942f382ff1ad202bc3c487a3027e0e640a0849d006e21c442d8f1f032e00ec27a84531f76164c38a8813012e29648078daf0ce20adc0708d4309623d6252cc399042a12b41574813814a0acc33842ff943e065a153c19700762d1c1538da310260bfc0648a0189161f6626b805d08e61f642384813832e0a9c6d181b71b36004c68384bb1b561c3c4098dac85ff31ac1538da3032e06dc6cd80131a0e0bfc5008dab0e1e36b4525c05d0896122c39b4a1f8076423a500c2a71b46112c0cb803b0026341c0be856b014603546b48a011b5a133c0ca8a1f01660b5c6d784d51db1287e0cb803b014603546b481b71b3600dc0098ea11a0d28060cb803b02fa028c06a8d69015215ac1538da3089606dc6cd8037140212d47dd84550ffe383432c8daf09a20b5c059818b21390d4e2688e2885ff31ac0cb82a71b46017422580131a0e33040c6848b0e6e36b40e38f4d143e1e9c3c689b101aa025c8188d6914b20bfc21f8a5c854f065c01d81b71b36004c68382a706a631ac06488751b5a1c3c6d5886d897605f4051470f89fa269c4338e0a86a706dc6cd8055099621b40cb835301aa35a42658055054e06dc6cd80131a0e3b545258dab09fa269c85587ff100a36b4706880b1c6e15c43874a4b832e0d4c06a8d6900aa0a9c0db8d9b006e004c683817d0ad6292c6d6819520923a863c4878d10021edc22a84f51d41292e52582a70ad605f402a8353032e03546b48ed5099606dc6cd80371f021cbc0c580af0f1220047e0c4551f7713d48394f818ad605f45a38b4b004e039c25a86550bce3f92525c2a70ad605f40cb835301aa35a40db8d9b006e36bc16b8e130f12200422a84f50b36165424a85e71b6239cc6d6873314953b560db8d9b006e004c68384ab140236b40ca90490f121e3440087b7134e11546d584f502fa3a862ca8e9f8b9a3d3c0f04a01895600dc70087891002269c22a8dab09ea05f48394353899601540db8d9b06a621b625084a5097636ac27e89a70ffe2014706880b1c6e1c3e235851120ae1c3a415c7190bbe1622387c0131a0e382c6d685c30b9a21b42c44353832e0d4c76a42a799820a9c635870f0ff3024c0db8d9b088a004c68384bd09b613746d68daf1e9a157c3d3864f093d1c3e0cb82a718d6)) (q (ReplayFast.packedGroup 6 0x1c253fc04d0ef52916146824a90fb09dc370c87d0dc128c610f8250942b290c8768a30941f291450780f101de29fa507ca0f13f915a6225856893f70cf44fd4a0f941e03d450a46ab89aa1aaa879c391087943c618982a8a1df12042704e7d872239f421e50ed863210fa875c18d027d43a62659062948b27f451d80f31489439e26284e0a1cb067475950e3858a0292870c4bb0306029a86fc58b0dae1c9a86ec4bb030e02a286dc6a50d4235b2539c4f7008a118a538c33d161d29865308a7514da0ecc5394a6194c229c41de8a6294c30ee41e28a60a1b300cc7fa90d68fa71f4c42c4109821a042401550d7890200cc03850d5858e004a869c4c50161434617682f106e122167048e0d099e2212867c7a710414336088802aa1971b7c1a750c98826103c76350c78a12159a862c055099602d2861cdc7033a31d2860c03708a942fe25984ab217b1bb43758688a177012403950b989661294054801b055d42de0328472a16b3a0c7095031a06242c67038840a15f006400b8118a14b193c26187dea147062c2e150a180c61cda84fc8830281427602e8133213300ec0698086a12b3f9423d908f903a20044d347cf8aae13043f042d985b21f3c3e4459d80aa11b22cbc597094a1672843c15f213d420e25382b08227044c0858086a103021c044826120fd41ee71b8588a0e71ccc2da5069830e0b3405350678032028a831c05508d541362b881ab0b853f5e0988fd6a06b3e8407f83bd0b0d40a639085869133157444c50178b06401c44c501390ce161a807c7f7107d401e3d5883e9fd337fc7634fe788aa219c2c14fe588f62d1a7ebc0d9202d3f0625384a5074a056401282ae9f77013c2354fad8242057c06f80f90f263834704904c854b005c00f856b02fa12d40ac82a501513e3e01d8fe91e5d3e0e1d281589f0313747974f4f8e023d2e2dc8e4484cb00ac751826506e104a608181d902511c16381870509690bde20186e283630bdc0d880c49e7f123402e88809e7b11ec2704f298976060c2ca4f1f8cb23ee277dc7010e4d3b8e0ff83dd08793b5603184d701853b3e0a483ae9d431c043a24e9f8aae3bea3a4c091033a157c3a480ae9c77035c0534e298aca136425a4e27808a087c3098fac9c4b0b2c0544d6982ea35a2429c0411c7520b6429882d0c3a1aa428a4e01895a3a542e084170e850b4e027855705a51f6e3e687da9b5f03440d98210942715945094dad8ad616526d5c02f1ed52d165a284e09b4715ac0ac4d9b826a04b41b84d698356082a6a1d0070ef9341e37486429983136c0d980c098d7401c40d4bf38f22208a5a5c0df1e3d2d260c680ae968f17742704b458f0a208a52ec80f103d284e26d85c290d715743f040e181be3cf205ec1b31e95004e0098d0701c2284c05e8bf3007603840ae80a301aa35a4435805d20f602f47c74a59899e0654059437588960dd24c9c571039921ae6d18a5d18d602f45f9803b01c205740098d0702be05b44358cc11b561e243c684bb0ad620043db80a301aa35a452c8d43168a366c27d84f51f7603c42ca8dad0b9a06544c94b45817a2fcc07080131a0e05b47408daa94bb02f45f9803b01c205740098d070192284c051486b817a2fcc070815d0076004c683816d1b5612ec05180d51ad2057c6608055209221ac6d64a5981c205740098d0714263baa510c0d50cc502f607080131a0e02f4509c4bb14b103b63c4880108a902f607680bd09ae112c07080131a0e05b46d5815f1982284c2b584b501c2057400c8159054a196479f80a6942702f422580131a0e03840af8cc102da36ac2b580ed09ae12d40ae80a3019a35a432c9012817b03840ae8a130082350c05e8d9b1b46297405382c1144129760768a130082350c6d180bd1b360334510c5f11ad1284e05e8d9b1b4603b4070815d014603346b48a5d0be2350a4c9cf4f03c51d263c88818888700cc265847d1d663a0c22b40ed98d601240098d07012202f46cd8033088a01ac070815d02be05b40908cc11b5615ac5108da308962d1440084430032005c00d80410e5e05646a1840f168e11e439b88811b5a0734824835d021604543c5834908e21e04256806f04e635a4812874901da0b04155899314160c5450940ed845203b43b94a138462283c50987591b612d1e0098d0701c2057c660816d1b5615ac0908049017a366c019815d00e21df470690491f8236b2221c0e102ba004c2214b45889615ac02480131a0e02f46cd80330efe1e24038904908f236b42f387370a3a134c2e0801f20d211bc34184b4944303840098d0702da36ac0af8cc1024231ac02480bd1b3600cc035815d099611f4038877d1c1a3acc0c5872f0032288252ec0e102ba3baa0cbc6dd032d02f6009806b01c205747238a5d017a036a1ebc659205102f602180e102ba172472380131a0e057c0b68cc11b56141c2b5859b08c63e0c36a80bd07ae055a52ec0e102ba425252cc16d1b55222600580728be311f401985f090e31214764485b8e0e3ba2426ce2f0479188606686208ff309c41904621858218820e0c1c10181188616f80a50186129c01082aa8be338943038ff48b6f15bc85145498ade12d227dc0390c0e1162271c055099602ba17fc52108e10b4e2ad8559006611f42358071020a115422b846b08da13ec2f88e1c854f12540464197848e) (ReplayFast.packedGroup 6 0x36a2745c0130a26436a70dc15509560302003c0071c3646346da4e1b9dda368427e80071a16386c63880cb1d323bb46d08013090200cc885880910061e1440f8e8b1e1236dc0d98cc11e4a082a745c0131dda368488587ff1c12001c6858e1b18e211140ba8cc30126157444c90a5031636e474586a51ad9386e7768da1002612040038d0b088a0244262917902ba060c0ba8db5198615744d384fd0ffe20143ef8e371c353a667768da10026001c68585cd22f205740c18db509fa3a627cdc0491f3521263dd88490bc53c2626085cf09c13c1628e84890d5539e60318fd09c8713048bb4d45809241222fec6d3203d08be2268f08800f001c6d840958f6e3852003ceed1b4212048c38db50976001c2e685d71b6e159404a8cc302fa165427a910b10121e146d58049009e31c46d484db037a39e204ac1211dda368401980df02be025427a8e4d221502567768da10902461c6da84bb000e175c6db908718e2057c06f8093024215942e68033088a16542fe8dab0efa1e0c86c87710efe1e6472180f7012a08bc05280411a89390e7768da1090200cc2228077100203dc22b8773045e46422fec047009e390c6d440079dda368478290ef103a200488584f5103e1e043d191871b6a12ec2408033024236ac87b8047000e013c6388da909ae390c6db85fd0ad6330c7a6c15f1e9917f62258eed1b4213d425d844516ae2d4c25a864d0fc2157c661817d0b361654381848908e211cc28d85330bfa1b044ff86d9142303d45084e438896135c2b285e70a3a12d474a85c10b2641b47214f05a30e36d425d84bd098212fc2618db71b523c146dc51879dda42b46d0517b819a3aba74cc481221620144018e37103e3a62856c5dd090200cc27e812102da3a6e74d87850f3a17ea776c04300263bb423c847f1b5236b46da90ad1a1604840b686971b721ff488b86ab008e31c428e906b1b6d42b6009918701ae436a776d18b19863bb4685817522f53bb68c9918b1986461c00990ad1ada03346388049232e1df43c08e0d103e41242708b471b6e17348c48db50ae23bb28cbd187215a35b4066913118e146562478ec8a327004c26284c1097e31c46db91811b5146461628d44a31f0484825c15f20954636685818322f5462e8c3801321b6035c0668d0b210e31c28c4c17d02ea36d42ee8d0aa30f38f400982c121b545368a68e12a30b18843be51838d2e36e28c0c063220142b63528db09e6f112425a8f3721591fe616887f89c73196471c517f888e155c26387de9f5315ac0bc8fa8a2fb013c6d542d5899e0b5284bc03f090e11726d6c4b7212d0256300815d012a05f4661809301be1dc407b8215067208bc1288d44834312ec6d6415182a20682426c84d08ad45ee68591798026436c34b86651b7145de2eb84e0a0f311f483145078086141c87e45b3832a133c2e985570b6541562628b469fdb133c05747eb9fda226237fc55720f11b8e0ca90548d2307bc87943ff87fe1bfc1cf87eb0dc51a2e34884ad0d153dce2e790a5106a3dca8bac51f0b8545ce3a387dd08160fca78fc2e11e3d45c62d290fea2df1b7c749516d84be19e473f516b822a073a8b4c06d04f5459e12b8276a2cb31c40ce8db6a2c7458c0a0405180a2014c3dd4621899618828b1c499015d458636f8e6ca2bf200c3f1515d914a00aa746c3931d19456e0d481751dee028c00f84a1018144b604481131ef916ce89685b2a2b30e541b8515787c210fa7c0c2f31f010d0e01e8343051e09228aac03b01a6446a8a9c2c721b945460c391449f0705f40544ead8ad63e0a53fc7250d81040e2b5817f1d59038e07181030281012e0258a7ea29f018c0154f2582363c928a6c2d11e0d1eb63d68ec6a1cb133c8724f0588963c128a5c2c7014d45160209144a2930b1c05451478f121e8c44c5145859e02a28a1c3991e014506027913f88fe36aa70ac16d1c293e3606f80770f461fbc07c8145079213d47c6513d87160d22349c6590d253fae2698feaa277147487c50598a3a15c400f90589fc303647f0513980ba022289bc3a9055144d625382ae933b0b044ce4f6b80923acc3c38f6aa26712c401545138582144a850c44b2141350e0288191015d01c66a18070a26301246d54f49802e3d22897c03d1f6944b64238791015d01d603a807901ed44ae154802502b144a608d85cd0421449e19e89d2a24b207c3c08daa828715740c68142a247060416680a0a24312ec0be8f88834f03940d38154a23f0e241a4511d858e446e0c080a0a2330b0c728511780c6220210ec27f043a092288ac28b01b20c9a889c601049544461f1872aa213064c759502b874a0ab2702c4cb2211188602a8e0d101640ac0584513819a0b7c28980a5002e006c70280c28a270b7c25084a70a261882887c55d02c605027fec03b09723ff2886c16f0ba63dce2ab8f72a21700cc2408454a103015c06481c39e5e070c84042d58aae205c70685d32092065402382d4a213202c706805520c602bc28890a2a20f087c1d282aea20b013c236510388aa219c2c051018896120c39b4f6f890a3dba87fc1070de5432686481cca06f019c81b504f80ca413a87ec4b908b943ee20b815a9b5b05f46d6407d80fa0e5409c4a31858a28c287cc56509a6170277cc31b1df1118e0218462a1ef01242628b45968a01c287ac04f08fa)))) (q (q (q (ReplayFast.packedGroup 6 0x15c064803b1e56070c0438271050e0a4c14d84bd094212b426d84dd014a0acc0648057025e41fc83e8445236608f467c8d871b12469c659423d847a08547b282b1081e02fa11ec60700721a6411e8d231bda33648ce87bca367356c6ac8ca9234e33aa8c8c22304dd3b3e10f919094271a646ec45199ef2120423d8cb1235902ee2b284bb0bce136c020821f058a36a477580a50176284c2e391750a3237fc0748f5909620aa405c802a81770b1410f80bb1e060aa432e8ecea363179c25d8565030e1652129c28104a546be16282911e914636072815a996332c426d918c996311ec2408f79196246b63528be2a35712ec8d4c17d0ad6166a658cf7908f2070c26e84bd08f6111483e86a51b0233dc6bf8cb1234f193c7e0507d8076032483e5191874a0b0c1544f79a3223de246ec041043e23728d2c7a31e99468e0908f4d02be037c3d051a189fa160a7bcc479222e3de48cfcd890d2a362a85cc8630ce13de623c91170d323de27e0c0930abe20643d58f4c9deb0b1c1d2817b1f8242e477a80a8a33b38247a6519b82da13f470551998ad6055a852c0932149464623c9117090246448cbc6a523271a5c5f5414f80c6112c1628041043e053c0158f650522093430886c101d219748c9414f80c6112c1628041043e053c0155193858a010410f8f5905220eb412686110d81464626b918d88f2070a0a7c6270552103c0a781c88387015c064803b03851c960b785d3221a20dc7914567a18e16543928566a18f16648638596a317177c8c4c42503c1461e6f38d1f1e9a33528c1c2e5018a10241915021803240828bcc331066a09420e0c05f038145de6ab870f1ab145ce37686ef00c611da8b2c55d0aae2eda8b0c9a71e7222628adc435000d0a5e21b8297064d454625f84c11815448e5e691138d362f3a883c4c3097e346a87ec5cf0bb634ba86cc6ed08ed433e6388e42a1972ecc7a68c12a14b157c3ef508f84e20002842c33920f304846d5800901ed41b62ae855719ad41a619b833302b1418e2eb85e11be9418636e8e92a03b15d480e4a19855e2864155505d89b606cc0625047803a00a41244ff78dba0d2a74bce971fed40ae377811506e1341e3768d06a02f444c22b4e8f88ae3a3c784484d807221323a4c4cf0e912d2e2658b4aa013123c8044fd380663f4a7f2c16320b91f1e01b87c69fbf058c8304fbf81263efa7dece7322e50a9625d82a49f5b12fc7f24fa1890243627c7c1631fbd0cee24e833a82e712740b949e3805e278a776c4cb20f1050e0b181429dc700bc7d64eb5870e3b8a10dc32d043513a601b84e88d8f0ca4363469188121a4210ec03d04393a66065915a9d17035c891459d8996167273dc2c3220d389e0648f8e9c4312ec8344db9857a389a0d8c4dd036136de2b690469b6b059c7d04db189b63ad26d4c4bb22a136861ee91609adb010c87e44638972118a685c38b2195088632a822099871dc43be807298e33a3c22b4bf9880e0be25c6c29301192de617083228e6f112c39b4b5785c240aa43bc8770d112d565bc86a1171900563cc801496a713f427d4b518972214a2e4c0430b91278e197832913bf048407b48618fea1fcc41e88610b0e127433849d789723c724e5c04f21ad26c68478b4692af12fc23f91048fb31594842470f82da1c3a38bc2bf07420b74154461b87420ab205ac2d101690ffe316864485af41fc045411380ae033c73d408f807e124c7104007811e001c24a8bf8811f36c43ec87170c36330c0038bf900762d5c5a9811318e2023c0c5818d22ca342c2f5813304220234043838f1e2a3e4c6b68407081610144e589e313ae0b5c1ff41138fb21c5c30d8cc3000e2fe401d8b5716a6015c04381331a16420426d8db71c86433c7a6408f800e2fe401d87d90e2e26c4089861b015613144ef8da900aa255c0578d6d0f16203c23686190d2e36e404781c7038a0b9c39f868a93bf017452580870266071a4abc2fb21b51f660038bf901aa1c7e86d80128e2f186c661800717f200ec009871701aa034c0648d6d1a1631c40c6871f1b4243f428384f51b6a058c2ae85dd202d1c7e0038bf908f636a402e888120d91c5e009861b1986001c5fc803b16a61c5c685871f1b4211ec6d4805d14961f6444080891b6e31c46dc82991ada057c06f82d720611c7e28381891c8d1c5e009800717f2023c86d461b8026186c6d4869713bd186e30d8e991dda05d46858e8b18e2004c0be8db502ba001c5fc803b16ae2d4c02a847b1b42112425c90fd0a16140c27a90ab1b6e416c8c1461b9d323bb40ba8d0b1d1631c40099189098a05f46da815d000e2fe401d8b5716a62d445aa8b4712ae207440d8db71dce2004706880b134e350c6d08449097243f47de84f50db616242c1871f0e2e156452585031b52416c2ce90631b72186c70e4e999dda05d46858e8b18e2004c262817d1b6a001c5fc8479168e207440089a71d3141b634f8db8a03f134c25a4eed9dda004a792c47b1c65277e4ef8db89ddb001c5fc8a8321b53a662488da0950700ec16080d50141277e0038f3f17f1255e68585dd032a3a642bb859f0bde155c2628091000e2fe45a88b5513be13844ab80d5103a206c3e78d6d087e383440b8a83015e02cc2da841d084e0b5c37e8051110e0bda74cc4c5000e2fe423c84e11036383405780550916) (ReplayFast.packedGroup 6 0x161c2c4849d0ab6156435186710bca181430185fe81c7269c4028e370f321ffc70484fd02ce037c2ae91611b6a03e42c1858701c60ff438c81a50bca1ec442740bb8fe246e405d8c9e8fe300cc57d8ceb1c66181c15b8273100e1f14120833d0cb20bcc81e80128b63199c66a452982d603e224dc16103b90e8e2d8845683ab272c40a84db0fe20e8c65481bd0ae204843338d570bce05f40d085c30a5214b45048a1703aa27fa235c33914610e8e4e587f11a6a0e8c40487850cce21321d1cd351d0a00cc22b86010746004c210849b0cce136c66a8dd5024205ac0de8571009e36ac3be878310161edc23581e50a2217342e143a38cce0104167917916e633540de83a28fe3272c40a87f1104a199c6ab482593961fc441244c98c9e13243ef48259ad620944048785109b36ac0278e851ba920966b580df02be048402080930066111422b86011d0a37540278dab0efe01dc3b980f7042a0ce416282508fe302ec3f84815806638cc30382b704e62024426878511111fc609087f110121e146d58001009e09cc7428d508fe3057c09085e70976167c0198e3308aa115c58b8b1b09ea13fc27c86031d0a46c424d87f10026013c15c84211b561dfc3be87831f1a202c3db839d08d6077440a882521fd02ee09d80ba8ccf00cc09089a709fa05b43334d6b934e392c7f84d35a37202ea4e5d1c317c9053e26b814e8fe71fcc1e54831836e08f435288311396130c2608d93097e35fa4e5c6a5106234d44e58d6b1d4a20744008e331a7b1a5c69e49cb9ad6464c34b8d3d1c6620243c281211b56272c02387391b0134d635288311ad61a944188d3523263a946be8697215a363a752ce430d2e364a6bec6a51062464c019881d103e01dc400878108ae18047974d359a6a35ac8c98d7d168e39e634b8d8e9afb207c3c08e851af935fe7428d809a6b34d46b5c69719fd34d68c98da90bce1a5c7528d6a90631a9475490811cf220c2428c803103e43ba418cd7f106233f47358ce71c66200c40f90ef0baa3402418cd7f0ce639ac41890ef1c8617846ca4831903a20047198d35006620744008457103e1e0440d880b009e44144e58073024f20c412c812710a1420675486a51cd63c1484086a11a0142063508d3f1b0641f6303804f02423e826bed0ad0242272c6be4ea98d4a3aa283dc9a709fa05b483d88049d531a845f64ea582d6048475484f51d49053e244847108e6148428d8623029d146630085189e5f12ec1628121000209c402080a9049605748424ea98066199c8854ea5834202ea713c12120f2000419c8271049d1a4e2e78bca8b631804175451984e20bae02082c51d51070e3268f02836f06dc0e185191659070e0db86a503821a5c59b41c189ba1bac37682f30d2506de11e84450382070c67c80c91f0236243278ea51a6e38cc3ff88051c6e06dc6c384cd214a32cc89091c11b0906de01d8b2b00ae136c0db8f2f05d6472416b41c3838208f47c08ea50b6212540e14c9d9dea33622d8cafb0076032425084db014a0b1c2d8801295f71a6469145b18d32356c6f685b11c6644843ff919d19b116c66ad8de91bda38cc433910c838700ec02b845103861ac435f8ea3236a2c620e0c23d1402420401d805708a207042d88137025e3a947c09107193a125457d8f64993b00ec0648057088a389c79780bf02ba128425484ad0316029475182b3092a41f4795912d04e2103c1588215239e33bc6788c9d0c9e038604980e0a39f181c4264ea58b62473c02b80c9007604dc09782ef1d493dce2ab8f72838300ec02b845109b616c40e0849503862bee35886bf1d4646d457d41c1826e136c79780c9038206dc01d80571d49473e79784ad1e053a961758371058a3a9281cc0e5005506ee0dd9038a393032426d81b703823df2840c03b0192015c24a8f2b010e0a4c09786a523923df484081b709ba41f434b8d931a7a32e48e6ce3323973ce47a651c988a21ac435f8ea3161e46d630b860712b535fe25f84c11afd3a9675280a4a35b1e5c07b428f892a070a13fc28f04fe0dc28b9c8250de50b5e24a82d69563063c5584a0180ae112c064803b1d462802658c02504912ac60b08f22847b08f4658917315622ae423e8b669563120423d8ab0a2e7135c8b94cb1847a1ba435a86ad0dda11e42288f2b0526185c32045198d323e045bf423d88f232c411e851916562ad423e8b65222e1a645bd5019a37a11f45094ff182c600cc09080df203108f6658803b00ae08f45958ea309521a6479782f316f53de60af8ff09963120423d8cb11ef246b28cbc55d23693de6658848108f2445c8cb4cb1996211e4240847b1ef21a945534f798d7e1ac422880571ef2032401d8f2b1d460a4c58a86172367181c4534f7980ae112c01d8ea28a333de428c823d2365471e3348586a38b079441b85888fe300cc2f384bb0aca04848e28ccf02be037c05d8d5109f60adc27a91b10b26004c38a8421067a0f2c07b87970fe147162f381a1237213d427d8d50a37b1a6460a43a38ae205ec1678f1102aa0e8c0728253204140f625d8187058e40f28d9d1b3237a11f48e1c6a3182d470688691bf9dea004a8dec6a31bb546ee00780fea37312ec8dbc17d1dd546d60b18582816f007c25d817d0e5e02dc05151b397ca11f46bd51a782160394397429b89763e0a11ec51908f2)) (q (ReplayFast.packedGroup 6 0x213e3508bde81770cf405d484d857a0aba418c4892075209e3008fb48faf382444c47c7a09e1cda3d8d01d02b5123624691388f5b13543128e388cb7142473b46058e323d8a2ffc4fd1835169e158865b1eb9156e24a80e282f305e48cc452189fa155c814425d84ba086a0f1c5d90852078a26bc6991be1133628f90ae897b1b5430b43af8cba0aaa177c38706e106c64008e3282e71a5c6cb40e3807a3842025c6f70aa100b63d68173233e05cc02581450f5a20c40b9804b01c611e43eb80cb0f5a00b40d8804105de40620d8c4790fae00b48de847d019606c450982ef90f6062c34c8d5b1bd2181c150c55d0f8d06c6065911d028a087c16280a51d6e128425184a71ca23d6450c82ef06661acc35c8e9706ba23740318a12805b11e43eb80cb1d82438425d85ed030600b400e804105660b1c009901909ae21ec76a818b054212d42aa85a70d32356a0d4c0410c0905ce02580cb0ab6038c025847901960bd40d884dd028a114476081c105e63a7488e80c520ba3b54010805f1d8e0ccc1d783711b361ae435786f70a4a143c2a741458f623a62071c7ad0096032c0a280e302e6005c3d880c119661374418417381c6012c3d68e99196606a441840e38096032c0a2887b0f5a074422280ab02e6005c016803b0082330405f80c1097a13742668521109a038c8b087a9134e16943ff880b214a46f43278fbb1bb1148606585ed0306082c34c8135025a2dec5bf8f6482e7024c02580cb028a21ec3d68ec1035205cc426855d0a42447400981690e421a646ad8e33100a38dc7164521888a34dc6c48d7b1c6613243ff4173835204ec049804b01961eb40e880ab0c0a004c413855d02d21c8410f82c5014a17fc253803701c645843d48521055e28642d4817320161c1c53d48279d8221320d4c04b0196051426e8ede828b012c3d681a9028a209c65948318d323362413c1a91e85148622289a702e2125c8af4145831645840a28041005a012c0d9818b01961eb429084cd104e17b441844cd888a1332418d0e10566060c34c8ded1ab6157c41845b18ffe3ffa290c0170b62012a0a2c04b03161eb4760814522c22132266cd871a6e36242668520909b3614413c6991bd1051602587ad104e0bcc76081b31bce032c26e80c300423b042af80df1cd644747638d5700260e6471981651e720512418d0d50b4f037c0b2833d0282169c3d2811b2359209e0c59160904b39ec1d281770966055a3fbc6f70c911fc63c1900711311f5e01d81128f5b1eb402545218126157c32785208f5b1a943d686970d42365a3d4c7a9134d1ec600b8019019606a40ba8e1a8f5b032c2ad80cb1d3216c401082f3223a3fa441347a9900a38dc3c1c55d09fa059c2c14605859e446a2ffc0cb014a128488e8e99036617ac6608021014a129425385c7055e1c3450c45e58dde1bac2e245b181963a722d3c16501be082c109818b083205043d487a50fea1e5c1e580ff0e2a13d42cb455b802e3a722acc0cb05e64172294cf7d02620232290d15f1c65109e7938876883b19643d6423d8dba0d320dbc6e90aa1012e11e81b71062272c0258cf9083a34dc7198607100e20144318e37084e361429082bb02de1c84338849d0b0a177c6c54521802635ac77a8cb2884f34dc71988050f32181c2138d87239a32cc77a80130a0b0aec0198121067a05ac2ad8e30884f12ec26d8427196606f428244279a6e38cc40287990066109c28cc16102420cf478b44279c6620143cc8013006604840af80df01f213d48d8441d809633e44e585191b0e10743878d84883b361c6d480130976010467c80330a4232cc2b5886d02fa02a4090816b0566109c2ca84f508aa107440480090f0a36aa213c01319f2109c2ac45219b52004c0b0804100663d343d287810f2e200c22b8601043e389a28cc04b19f2272c69a86671b09126e20c83c888d7146422b4427884a362a20ec4551c9614a20eac457034b3904338404b9396012c0d28e6b15f5053e0c7849a81770f2c3fb88088097272c05d88150066012c0098421029e3564090917702d60754654817d083a1dfc3c188010f6e11540f284f50b9a068220ec1211b56011c0278d5109ae12242388a4313fe14841c88138829f004c210841d0bca053c3bf87831dce1edc886812102d607942ec8dea829f17943878dab16e62dc4023804f029e375220ec01300661074235877f0efa1e0c3d1880110161edc22a84f5084204840b58f4d03ca07742e685a70b4a06847dd8ccf00c6109a235c013083a01040098421057200cc090816b1b560754023804f084e05f44368559034213d422a8e4b0bf5109e667844b09ae122423885210a36237220ec041084200cc090816b083a1dfc3c1807710021edc22a845703ca13d430085cd0342335c06f846b01ed10765ba8b771b56011c027814f1bad012e40a83b10b622c5c58d8d5900963bd4654404b824200cc8d18f4d02be13fc3d281d50f021e5c213841d1b5641e402587d68b6336a42ff8ef50b6117fe6d485e50bfe46943bf45ff9b521794167870f027600cc8c3812102be1e940008797100609c484290168bcb199c6f3455b801e03da2acc43f142a150c4fe41d5831e3ccc7a641a5902a33aa05dc1d513962c0c57f859f006602ac05d8d1f134e13f4403880510c638dc0718c9f1dea004c15c872102e2) (ReplayFast.packedGroup 6 0x19e45208abb1c1a131419a83331536012405882d103120b341544a4193262bbc54d8a41215a2b8a520caef0d761ac419983311c8e172416683190e5a2b7c390816f148228fc1d98a46957719e44c7877d0f261ecc40d883516822aec4c986a115f12aee0ae8af315de2aec0bd8049169a36ac090802f08f212045b08d6d1d9213d458f8af5867a0402579c15d098a177482a847916862a6c34b90ef08fe2bd45718ae71e0a35b48378af29687415423c85dd02ba0ccc19b817b168635b427a85830b1215540ad818b03be1c840908aa8968717745a18b631c2a2aaa5a1c5dd215a13f480b8aa89683206c3ff8679131e1aec35880d500763e1c5a7899302ba05ec396909116d2177441a87b3098a0cc45a18b631682077c390901701e6274a5a1c5dd212a13f480b8b4296d30cd41988b6916c200dc23d84571c66180414c824f163d3b5601a90ae969f00ec7c380d515de2b9c7d68ae3133338f472382cd031119e64c7836106ca466425d81c50cf21df44cc8a1f153526668cc8049024236ac86b84790a0e2b8a33cd199098a38344058999032a2bcc2b28a051536012405885e71f4e2b9c23f89571c0a19e426c8af4940b12ec50f499989c63acc5738a1b1535263e4c7836106ca04ec0e2818d098a02440af80df133217742ae8fe5221e00343d38e09093e20d45024999831a13144cc8e0d2136138c55d8b69143700ec7c3499982be063409d877d0ffe286c55d80d500763e1c4cc8b6903120b3471e908516c23c9458f4a1b809204848438ee321ae11e427a8d6d16c1281e77384c5012217740b1855d0fc22816330858493ef13140c68eb30f123b9c02480910bba058c2ae8fe50b0a004433087e0931f0d841b2813b038a12ec834818d13ee214c50f835706ca0cc409c898f02422aa455182c1143527de0af818d06ae0cd41b2833301aa04e44fb82cb008243c476a49f781aa0ccc19889f7012e2d3c50d8aa30242281c50183bb14092d3e19a88110d2e2d3a50dc33d057629524fbc331143627dc0908aa9067a2a8a834c33506660cc47108187059a0fbc18a82a89d0b0cd41998e8493270d841b28333066e054c4c9906896c70ccc19b818b031a06545718eef16c52c2e585919e94d31afc3588331044e0cf415d86070c2e29a2585c33510221a5c58551c38e42449a8e0c2d11d8d4216145908493c31c844f04e5d890239728dec48f1ad9152e2f7854aa36b144c8cf51ad80863a8a7c3c335066e112c7c3519982fa4662892c4bf08fe013c8928b46a34b12940ad519f8d422cea8cec0df1fc946662b59068a3270d6c1b3843ca02f05bc80b47a18f4222628c3c6dd0d8145e66f785d31bd545de34d8c0ea2e71a6c6e1417f857e05fa073c51b01cd07761d981dca2e30a3476a5139859a38f289bc48f09e713d46b640e781ce13ca6dbc0e71b6d44be027847b103a206c40f880110161e0422b895700e6180430c82710c8528c634b8a309087063c7a6855f108544b634d8c04802b005487f4991938244f44c846058aba058c302512b870a09da894c171202f1c842c445059c6620143cc86070a0905fe2b5817f202d3f0e36c8350883f107c7e14113807e1244089511b889200fc75148478f56211a883c905046a244287fc03502d60cf407b50e18d2e1a546e550af867a08fa72ac2991ca9421601e8ed490871e8c42185b4a10344f40464a7f801e08fa391c72314fd2c5e37486ed0d5a1ad458b50638bba418a83cc5df1bcd3ece15f82aa9ccb1acc7324fa5895612847d28ed10b312856145803d043e3ecc291424b8f320a2c7a4824b1e420ce450a44f38a0213ca144d061049109f6144827d06e141ce16e913691070634441910ea0bb269c4028e370f3213f48b080df0f06062c89480f89e7b12fc79e503b81ce056280ec26504d20dc280ccc1b0d36307280bc3a522553e767ce8a189fff1c7474f4fe99e122e8a7c6c4b30b35130e2618c969efb15144ff4f658e3a1622797d0bd1e5d3d8e0c6910e9ebb173427047f9809242ec26287f901613d0e268855f033a41ca79cc19509c53cce2ce90e909c6384c12f8e7f1cce45c2797c37105c60c9478bc40b0d1d3ab63508d6485c70b8c756442d885a3e4a772c6ed0dd2192276fccf319d53b561988335049106f626d81bd01813b063508eb78d2e34c2756c2e706e13aa617083209d4b05fc7564e999c2619e42ce4e97850a0c82177c33105dd3a161708ec69cef3acc0ec90e68c4f0b8477242df85be189a720c69719e133ce3508cf29c631c6c21283ca9c5b1a846234e27821604e26d7cdaf1bb611f460b4daf88f6120460742e586660cd415840d196ca11f455a406181a2417417285eb03661794660806109b636ba43ec38510f936be6cd8e97086e36ba0eac60703a9386e06882df20b9364e0d58fa687e70fcc73a83ee906318947e884d50d5620c4324851b0c221bdc7938d929c230b8415f831e9b2721dc8274d7f8f5a35f63508c0e9a6b1eb45ce4c59900a1e640804bdf8d2e2c6e3508c22962f185c3234afb8042006c0434a4380ba11d2518c6951ab9148e145912e867f0cfc4d34477a09e148c23b4a178bb61ea250ac11b020101c6024807094271bac3454a098d2e1a8464d484f909e2f5a4fec6a1000d272e6cd85510dee413a46ecc5111131a8462c487b8b9a439a431d17310ad))) (q (q (ReplayFast.packedGroup 6 0x90e6c585fb1b221af45ac8c65098a00ec25d8f8302fa15ac68090e7103a206c41188011c1a1ee486084f50342166c2f38d952346065402380550166360c168848b0486046c29981df08e205ac256903d000d090e04582430e1e03c4508470f93fe03cc51e42438712090c73a46bd8bf63e2c6c845fb9b1617ec6ca87e70d7a00ec27e803710a234040b6919b0e1e20d441c847b1c121e5c6c18f4d00ba3cfc65d8d971dea001c43a80e3010e34fc08d8af490eb38342608557019246b463248518bf636542e786bd0fce214423d909d1b05214635e85fb1b2a155c27e803723c23f9a35ec5fb1b2a13f45f68d8b0982173c428910a8bf7362c2fd8481239a2fb22fdcd690b9a1af42fd8bec8d7b21d435e80d3026605740b3820b035632ea6b4c9a71006207c4028e3710ea1e0c65d814521ce319243acd011ad247644d38805100638dc40f8d8b20aa1774632878310ea32ea6b4cd0117da42b46c546bd9ad2362c8e680d3007617ac09986bd23be32ec0d58ef69ad3034c23c85eb026635a28f0c0d3007605740b880a1058e001a3f3c7e70aae11e427e80371fce173c6c545fb8bf61f9e0b3817119763bd400345fb8b3e1f9c8568d01134e20243c288050f3213f42fd811b0bd635a68ef8d691975477e4d388051c6e1e643ff8e0909fa00dc2ae80df22c23d042c380ff03160ef41058181000d1f9e8568d01134e20243c288051c6e1e643ff8e091c1a13f401b8b3d1672032c63290bb0092411426290d3015e047c1c1840104ae1ddc3dd87e70f5e068c2ae816701be3d042c380ff077a0ff28e6c47b239947760168c64a3b711ec6c18f3f02e547665258d8308f6362a8ebc4a50a914756012815aa3a7365c34b8d8aa3a3023404491cf80b641fa2a4c4490a924022781c4a71e0547365258d82a02315d42b98fa29eb700b47ad8d788df711fc0278031168a01cc808861c87fb0ff437d4a43875a169a437c4ab095a1c4a243c05d090e00fc43780890a5a18c452151a39c862fcc8244cc3888e013c23f8cc2a32312e40648f88a0bf063c82f518585da464287ec02f23452abe2ee90fc854b008c15245e98bd24612426c0d3155d0fbe0c083ee81cf15cc07345f7843e213212ec5f704b902de00b80b696af19645ab4b01813a2c027e2c1671f893eae0498faa80eb00bc03a45fb805e17ea8e4c70909693dae0ca8f6aa36b012482487891dce466a8d9c0df02ce40c28d6c195229e19d40594095812a1e328a3d0e5033a451a2fcc4a50ade11742fc845ea33f14cc2e551858aca3ca28b8ce0d10163cca635c4c5009231ac877514f899e024470687df001a412282fcf4d0bae057c090905e8993111c264514b81a604cc5c6c495171944be2498ec891072074441881aa23700c413980729c7f10041c18257023e38fa887c1831dd543c6066802ca15f1774017812116894256138880107453c0e32b90089d5f0b447814e979d5e017c17491831d2d27f64fe8012818b13740624b45897e11fc5a2446b88d642ea842c68910ee3d9a837c47d23090b4e22382d30c9e2062834c429000d3c3644086251e1a019418987f705c541763068edc82a3140c22e40c59d3a19641798021004612d406281511d8d407e10f8f9c902713444094f5f9ebe1e327e6c47d02423f348224b57857e2d5a7fcc03f1ff13fb638c8721000d3f2601b905c8d7b006435e4f5785863d5a7c3c9c70cd227127c2c3d1055d3bce00c801f01113bbe32787489c4b008400d8088952b1dac54a4a8d8ea21d643a58a8c971f104c17c4a958eca2a525b6c311071e40ba1f9c359085e10341f94b6982da41aa5b1c19d1132381c2714b61858e17225acc0c9224114860b885208bf317e476e4b4f8ae2112c80f48838f46383444141bd80ae06f20eec187229503de0ee80f6969b11e42834a9383563e12545c18d09c52a1e7e4867084f3034c723410d86821f6c13c410b821604345438759152504363ab876f151d042e3b587690ea22a2a060c10b021a03025a1c449096e38a25a0c0c308260302278c0d71c410446278811101d12c560208e24961705f47ca4af9858238ea4dfc0491fd926f64df830513792bce04e8b5c95cf102c202871295c71a8434b8e85171d2b6e3d181408b5b12242d64ad9966a1a6c59d45ad8c4a19222d5c5ab0b5a26ea19bc335066e112c8a74abb8a2600b21f7c33306620b341f74aaf897205d47c4415386660cdc0a94aab891e117a1f7c43507dd0b9617c82e482a705dc0a943d7866a0ccc1eb4aa9806644ba4d8c5dd006e26c427e84991fcd2a8e25f909495370b144ea4a69814a129c7ac499382f6264a4eac36306c20cd419982a9055e196417c49cf939e27541de89dc813b1a9404e46bf81b63d6a04ed19f236a2c2c04e86be948311248d6498f859601048b846bf8d2e3a1456c467985a20aa204ec6bf0d62263c33c8abb013a035401d8f8714d22904023805522363a8c58a861723662d62520c03b1f0e38342628333066e02bc824818b14822b9c7778b6c9483131470680af031629a45208b4f103a200456d8f2521222b8a534c2cb21092906199833702b6129450f409d931e19e45208abb098a0cd419b8a9b02f62bcc023805500922abc554844b0056010c020809d155629a45514af39c1a0cd41998337015e02c40c582d115bf3bcc0ad4a9b931e) (ReplayFast.packedGroup 6 0xe2c1358321133f080403f81389337057418c866322791b861c5849502711b164cd89a3133e26a41c2c25722560e1436286e093c3129c7c64247a27a3a4c36982470716080418c8a150271091e146864b0c92091c1358320939727c44f485af1369269615e8f0093431c6c7b649958dd6102c177426b880e1bb413582ee914707dc09c487f80520ac22bfc87f2279096e0b782bb0e42096a2bec57f0afa279243fc40510fe43ca2bcc57b134a15e44d1457b9356279c2bd89ee910f221c6bb86971ae1221e35286991b91220e1c2882890ff07dc1008fda89e711e427948759c0a1df242ec1331e59160609982a68917155c2e784fd134e1ffc402917f1c6e19842c0405d826601742459098812b06542e980951a8921460b690aa90931c6474f46fd8a3a1cdc37e8fa680a3131422288430e660142409c18b137d1bf60da86fc8fd701242d947e7812238343ef80af0aaa428a388c4cf1ed51c3e00d88108dfb40dc4e5404b9b36012a37dc4c5031a3f940578011140e1e2235ec03b0192029217ac1951025030626e805705ea021c0448b410182456233ec4c50ffe200c706880b103e138c87485a509c119ee1708f548c430b1453445fb867a00d42b0ca7f01fd133627b8a730d821b7c128429582ce3f220e5c5e70aca147439b8fa721f201940e5428382663f8414a8283099a06d40d7902b036e21fa266cfe1026603642f282111e2a10c404384cd10fd09062c783e50e5508ee018806e800b0904002823a85ab1c4450c425d9dce2174543425b9c660754402849d1db5075601c81d484871abc35b8616839316ec0e4417388ce303209fc36706b20a72076c4c511064152075c4e317e63cf2031c063027e03b46bc8f8b04f221346c8815d030232ec003855d04b635b427a902901da35e412d8d6d09ea018c09f884d1976037c13c8181000e057425c803f01a6029441c8797058a3dec69f406380c6364412d82d480c7096c5f6802f027e03b46bc8b3d1672362c12180630ac2360c223847f009e05cc6ca85570b9e35b40a284f518ca024487b90e7024a047c40e881b103e3b9c3f08e0d10161e042c180b1137e255c85d80eb080219ec12b85f50ee20d5437d825c82e7362c031825b01da35e42248b3b167e12e46b6850b0a06416c0b945f98bd615c46c945619b16096c03180ed1af235b46fe850b0a0612e459d8b3f20220dd40b94243897e13142608d8318ca42846ca406380c636546c580ed1af22cec59f86970be6365a031ccbb1b16018c6328b630ac2360a031cd8b048632ec0b3825b17da018c6c1847f027e032c4d042439976362c1218d830ac23194031c0631fa205ca2b0c25b17da012426287eb027e03b46bc8b3b167e062c0ce8d950bd61cdc7d38feb002e17e2121ccbb1b16096c5f6813f08fe090c6328b631b2a17ac2b0813f0302001c2bb872b13c1158665d8bed1b1631945b18d95097e013c23f844701be059c2ae825b005e04fc0768d79012e07a46b6818109ea001c2b0851121d2203477380770f4640d22b0ccbb17da00bc74a8fc4848704fc0658d8b17da11fc12d813f01da35e46b681811eb6142c0038d3f06a20cf44e8413f81da35e48458d010ac22fb4090802f23a6362c09f80ed1af2391c0ae8b3b167e36442ee82431ada17cc27a85ef1d36265423f852d0d56360a2b0d1d31b1604fc0768d791c8e05746808b3b167e124c79f8d6d1b0613d42b08e811b2217cc6ca85ef1c16228c41a917f1c123d3465d86611dea1cac4f745f38086158e78184b909b215222b0c5dd1d023642284cfc701f104fe8e9825b027e364416ac0ed0a0e35e212dc0ed091e35e209fcd8b1a0203b46bc813f048612445f642438bba03b46bc802f0242120c6c18179809e2d1209fcd8b1a0217740b6813f01da35e40648bed005e04846b684f51d3611fc88b8d82827f362c68080ed1af2112459d8b3f18ca036c26284b91d023ff42488d9109ea140c285816d23a604fc6c180552156365482d919d197504fe52584d51b2a382c16a883481ef12cc31040ed9b1603b45f6802d18ca17ec6c8848101ee32ec09f90c109ea06842e685ed0bce31ac68081951b2904fe2fd8d9101ee32ec0be856b01da2fb40168c650092120426284bb0ffe20244018e0d0f0a207c0578dab21ae439c0c58d01023617340bc820d1e52166438383d30a121ca207bc0ed17da00b463280490902131404885fb006e111459e8b3901be421c09f910b01ee1ffc401811f024a38343b8881f21ca02bc86990e70336096c424413f81da2fb4240802d18ca421c68080df098a17ec6c8803709ea17a46ca819d21ca01c43c480f10f46210207bc48121823edc86b40eda3ba17ec6c886bd01da061c00382431976037c680815f1b1600dc2228b3d167206340288d95239a292c6c18b4b15161e243c5878d00ee1e8c400880f0f6e050409f90c108ae43a42b1856101ee13fc2f981051c3903b61218cbb0bf6364435e84bb1a02362c01b8445167a2ce47c480c918ca01446ca8565239a179c52585951b0613d40768a8a80a3063426280df02be175c7a688851f82210c81887a70f661bf4201867d0f1a077c17b90490246014444342439b16476c6c585fb1b221af45ac8c6502fa15ac25d8d01006e090c2e685d70b2a365427a8a4b08aa360c3ff8e051c1a202c26c8e991b2d)) (q (ReplayFast.packedGroup 6 0x524207885a9b070e3c18b843a9af307dc77e4d69871e0c5c21c42fd85fa459a69fc5650b31342e10390ec9a0322c44648ce181e6233a66ac0f501e222ca65dc0ef11a932860128ec6993f080470f4c6b870e0f6c21d4c658bbe3d9262cd18505ad30e61bc9004836f1bbc0db4bed85c23eca5d9cbb30d422eea2b3cbed19a9140686385670a021c8a5f9c6ef0dda11ba5f6c6a119c12e263528cb48dfb17b42b286fc96b31a5c6654b4586ba0d640e64b41872a0e5c2a84a29858a087c51482ea967f3e140544b3d880a101c7634b3b880e0ac259cc6a518712cd61ea82ae965f1d744a64b2b8aae1c6481f4b279c5e0012503c2730062281a592c0df0aba13f44d387ff100a38243cc8e3720692c3e25f847f168d2bd60bd82cd0b911c163828ed095c7095c181912a8cff097c33f8e7e95bf10240e6430184ae0c0413b41cb83961ce426982a48ff320243c287ff1c1a1fe2144c491050717ac141426b851609ac712828901192b6e06a8ad985322b3e1608ea881ef13643ff80f714a10ea61d482dd15bd2a9e1f0843c952342c487244618c26123c2304a87814a0a4c06d4a7f84a20a4480a4a71a1ca06742af8ff294d32b6c3c44a61875a3d62529c0df0ee5294623d87ff1006381440f85cd1e79089615582ad044a0e9c76e4a378cba0e9c7ab4a2b8db20d32514cf1b04a1289e01680da944b37f482e8d6c943700cc7fa90ba8c57019c3158472942341bc85d4a07809242ec3c38352933303544cc49ff9c4a0234300824902360ce429a49f189ba3a5a4f5cc9f0d42328202fc0c300be0c848c1827c93d310141e9843c93cf104c80649e18da60e341a74117822e433242dc3d910b51fce0668852891b0a6424647c38fe61f0a294c01902a904c6098805b00b214a2098c08701120a1c098499f88fa44124c9c0df1fbd206632784d1103118861eb8ae317061a547428b7a866f188419b43ef8e66210a19bc513066e290425c836306ca287c034433780860cd4199833114360cdc1f782c11faa0aa455a8ad316020c541898ed71632264c4ec8aea93271aec3588333066246644c9872d133e004a4ecd08709e63b8a1f7c6bb0d620cc406b83ef1c92263c3968b710026470c58c47fd802e3f42310cfdd01390f5e19983d7161e2cac04e87fd159e00b45938045019618823fec0ab07ae2a6c58743d787ae0b1c59287fd044e1aec3588331165602747c580d3165e1cb4538872113a51ff6113836306ae0cd41998aa7053a2cac4ec89e1164e00b42408e33159e1ffc02487fc93c329041b1833506ca0ccc76382f300d2121431286ab1ada14ac32449d995b22caa4e5ca8d152a2a424cfc2bb14c10f5e595869707ae2cd24cdc6a100c5265606b8e3c87af0f5c4ea48cd8302391a3fece0d2382434a2dfc9d307662762275c5bf082e04543a286b90a4908163fe8017090a1aac253865708ba117c2758fa280fb01247d0407b871601f4102807a8b2f129c32e900880fb04cc03e457d99fa15f467d40839c96116203ec59700f7020c1ee83db00fa01ea2cbc38b0106165c03d46e1889a112425185990a1d165e1e683db0b2d191e389822e80f70e2c731807a8b2f0fec780457b8892185a1fdc407062a11021cfc3fb073d14d601b84e909fa31620f7c70b1c5501ee04183dd07b607bc685807b00f9091e706879280fb0104050407b83de342c041838b040201f409c807b1d5507be04181ef07b60f741e680a1048e029a1e0c03b014107be1c58201027201ec03e808303de1b4c755834e83df080403e81ef0c9502fe2048407017d09ae14580e2848f006c89a4205840204e20f7c1ef092a020c21a875e83df0e2c4cf85350a86081404183dd07be0f0413589950dc207bc21785c5048e2e24177426b87160d9c220838b01060f741ed82050a8614d413583df07820d9c0f781a9014e0d3c25084a50d5e170c3a282470af509ae135808307be08141ee838b0b2e01ac09c45978b2e150c016849517ce036c1e045978a86123c5f08d7300fe0f02135c543040a020c1ee83df0402018c1e086a11b09081604183db0b2e08142a18545079a0f7c1ee853b13c223344cd826b0c8d266e1c58299133509ae13582ac9337266c22049a3807643724cdc407055923362cb82050ebd165e04183dd07be165c68583dd07be0f344668599094e3d5a466c4b31ead228e0ce87f081c73d24071475f871604e22bcd19f0bdd0f061e085788d8b081422046c3919a00aa05fc057017d19be0098bef08fe36622bfc025056115f62e985cf19f115ee3528de68107020c21f857f040244f4291c0410c410f060ae857d0af509a60b8801284ab128425285c6848f272c12389bb0b4626ca123c5a50b5227aa11ec40704d20bba0abc2db044644cc1584083810608f412382fb0afe45bc1c58331227a0d3473882270d5a1b0c36986dd02ae150c09c84310402366c13e82550d8a0f045298a370cde29421e0c87d144e28ac5128a2907821d7c003415787160d3436e85232279020e041824703ee0624451913d097601fc4294083848e15fc0ab807f01063a4c36e913d0596214c34890212349055e2bf838b1146266c252815703de04e2451c38b1145266e58a913c8d8b089c17d830f0d8908f64d1838b047a266a4d4c4a3095e16524d1c28d2279266e123899b0a8e190a4cdc99b048e) (q (ReplayFast.packedGroup 6 0x2bcc39185fd01e623222c8c007095e128c2cc88d90b361d8429c88d48233244c08c826f83fe128c00e8207014504661378119000e11246808b3e84df244c5f681fb03ee2cec0038d990e561644738826f125a164e45e80f312c909be3b488aa8233001c2248b3f12262cec74682fb0c42365c1c9840b09462fb40fd81f703d6001c2578449023214ac2c989a11159046637584af0052008c25480270b8604647308371050a09ba5f6cb3b000e12c425784a3089212a45f6872b0b2a1b5c39487011cae2cfc34783150d421a8c6b84e5797da2cec3958913003a3afa680cb3b095237841c9862708752fb6251801d0146244c0038d9907262cec25884490952035c746902f0d1e2cfa59dc913000e12bc251843516760f6c1f083e3101e08041038d990b321b846808bed19aa25aa5f6c4490d46395a370c4af0da21b8259dcf231227244c00384b1089200a459f8de116760e4c73f4b3b800e112459f84b1122600a45f6800708922cfc6f084a909622cec4898029003a008c013872b1eca0c64187868f1d42179c455876922b939fe5f6843c9677001c59d89131cfe3d926f0c4b10952101e2038f1696772cec489800708920e4c59f8f5b1bc13d9600384491bc22cfa7adc4b109522a9c1878f169bc3244c6e4c0291eed33d618c8f2c967f1a8434a8dc89677244c48ec4a3003a028c18c80a89227001c2578449004e10fc4899157079e0f8c0ac891d08820e4c6f086a319ea057c657491d896200a459d4913887e007401484b109462cfa487c9170eba244a47dc90f11f6247449682fd12f53c8e251801d1e453d562dd87dc9e5b0fec1554f29879a0aba791c0a903f6029278dc6d70a1d3c5650380069e233b4431c88b71db6022c0368bfa9dfb04f465e4ef7a20e08c4119892e9db7253c0038a070c5e1d8c4a58ed7928e119c29889449da3250431c8a06965f2cbc4b04ec79d8e26343ad897a9d8f1d9c3a7897c9cbf00740118e5e9d6f1dbc47d4d678ed62352681ceb71ace10a46814eb78846109467a43d388760f4c757c3e3055d23fe47f89009d3712c4014902f0876101415848ff8eba23fa74bc6eb0e0208ba744c54701093a1631d8248924324843ae89229cff0c6433b4de5895e128c29f85450b252b9e25884af07262b9c21e4d999b3225e43ae897a9bc323643ae88d49b331d8c3b489889acb25643b18960993724b43ad8934970b2e143ac876b131531f63ac876513192e164a8875112992cbe03688c2940f225c597894e912f1dac3b28988904f1dac4bc467791561d744564341871e0d02169ce0d10163a62131c2630c59030e4548677115d001e16980c31a4a2e144138063112e025c1638007087e108450348978896030c6ed8897170a43c4647805509960b4c69284a3003a02a463e90dd02f637ac8ce8cda98fb209c03180c305a63494003843f08420ae448448278186225c5c290f1191e112c6ed84b10052007406a8c171b5e00cc16082ab05a20c4c7098789100238cc22b88271ab92e16251801d014a0b04251801d0146029406182d31a4a018c8ab889b08424352587c3d9055d284607a8942920b41d44a14897818611246e540c38d4a018c251844908962844061889710a62c5406a89051b86301463e847f161e05f48438ccc961f301423f8c7d1b9e2c3c40f87812261241635280630946225c58a815d10a6035416580c31422112c6d78b85136224125c2c6a500c6128c44b885301aa0b2c58a80c3142200a400e844b02fa2e146438ba7009e04847d78fa0970b112c6d78029003a2e146078bbb151600dc3c488011f612e16014801d1f5e048403e4905889636bc2578029003a12a46f08c95183a015401991a31bea0a3452890270499225e3528063089200a444b88111d09225e22586a500c6225c06a8daf120a030c2588029055620441688b850d2e38cc6f290b519352e1634b8d64920b1a9416080628777241448483bb124d24161da83b312092e061dd83bd122d225e3528e7e8187128c00e80230952033406180a510a60c3c14f82cd1136225c00383b9076622b47e1889494230b4c35280630052204475b4a0782d6232a407c4a3003a02941f080a28f1700748a442d38896366474b8e8900c61e2c16980cb0d4a323a3c5c0d31b5d0b4e1698e891d350b4e1698e8900c63a5c6cc84b10952112c6ed8df101a6305c019878b1aba09cc508478b9d2e36640698c170066112c6ed84b1101e11ae3c4878b10021e04235480f9d5e384a169c0911d12018c74b84a3089613447638a071fde1e243c5879110021e04407869f170a376c5c08d5d05a6443c6f54ec79d12018c6cc869f01a6305a11cc00f047122fe07988be9d371a940314e979d12018c22486a51b953a2606b8d989d0b1a5c6e94d999b3239fe03184a3003a42326ccc1d10946112400e802308961a946e58ebf014637ac6cc818119b6001c5928daf1ceb04cc24a9098964b059401b8b249cc70d747444e4ba3aa0aba717c1ab1e21131e2638055032a02bc8288f22843b0d6c1a6821c9c4b155c2e891029c3f404c274457f8afe056270ec4850d5536660ba8d249b2f1c047ba4d9588320c2c4de4d93859e17221a1c21f05860d0a396c7070e5936461ac835b06ae0d7c1ae8fd68fb7016481c4341880e0c4422042fd8d9208c41a087db05f9362e1ee8e6c881f) (ReplayFast.packedGroup 6 0x46400389810ec215044b084530a7225aa11ac9631306114c4b64233882e380a0c2c45312e903d649680f512c903be66a892b01de22ea08cc0070232061411983f10f160d3c1c0874d0a7208d23a6c007069e1d340c2878b0e9e24cc45a80ef118522d6119800707e20d3c08c854507011d360c282330f16046449380ef01ea22dc29f894287033b1c4a8894f0e9a251a1a7c3f10232001c1a7838b07010f9e49380ef116d0e2e35d8908869f0e2c11986e9089e112422688b507ce22d41c5858b04661514366878b030a057408c8007095e128c224801d004e1ca438381590146283c1a78d03019a179c0e348b58bda0e2a1c0c38b0f1608cc0c2815d095e128c2ca892d0a7e03bc45e434f82ba009c25781550892283c1a78381124a03bc45a47238e4617f2413c74b129d0fc63c583f08b371d8c4a343f1823223444138927129e08cc0c2815d000e113c224844d0b3626841f88e590da22842468c233000e22fe36687671d2d209e0038765030a1e2c11988270a7e24cc44bc0f512d5209e46388268b3712bc25185990a72166a413c1850f16230c07789328ec31d943b0478b846606143b6c15d094627848a285fc8b1b16347b442338232001c1198a06876f12bc01381591eaa0552119c119000e08cc1db83310db23a5c5c2427784ee1caa1f4c20311350ede0c28119089211341db892707d203d478d894287d3001c08c81850ece0fa44a88753128e162c50847678d4618821f4c7010dd608bc36b8a10876f1dac003438b8e5606140ae84a30f150e061db8efc869f237c07a88e4846b25b407a89348467061408c8007129a1d9c11a858b12d208cc0038185023225343b3858b12d20d3c07888c0869f1b640ae84a307163a4c8a2834e84ef12c40148380846b11242268f1b0e560614258802904ee1c1c11a838187d20aba13bc969030a1c9c36c8232846b25a4119c0f51261061608c8007070208cc13b8185140e163c11a87678ede25e211ac0070ed609da0c2c18504ee08cc1c08007046a163c6cb86bb8ede1d644be4235846a09dc1c080070ece17f40c2c277000e0e040c282350d761d9e3aa876511a11d56014801d1d0a094235dc381046a12c444b4235846a278411a827704660e0400387550d76163c36c8e6f0b191d56258802916691aee6808006846b04640038235140e08d413b82330702001c2c786698ede209a2c6c58d12fa1d544bc458d8eda1d6c4c542358b1a08d40c28d97070208cc2c78277000e12c422484a91d6e18d43448b3e830b1ba41198381089e1124226818507cf2bcc39142358b1a1b341c082330b1e0f9c3008277000e112411a86bb16221ca41f68ef6846b1b34374844f08921134391822f1b2e1c1c64d82351a820ecc49d875b127d1636334893304ee08cc1c087670b1a25ac6f28b3a8ecf001c3b0c76f12f519a6463827687cf09dc11983810232001c1f38a0712262604497876712ea16342a288bf12cd0f9e22784490b1e0f9c25e89750eda25fa1f3c9130ede25d213bc119000e113c224827707ce185c48986d5140d0f9e08c894904660e0408c80070cd212c42278029089a163c4a387570ed225444a686cd1b2e39643b04277870200a400e827707ce2c3c1f583ed04a10f9e1f38b0f823209dc4a486698cd2253a1f3c23307020464003858f128e1d5c3b489511b2e253213bc23307020464003827707ce163c36a8729128e1c04484c75712a10f9e08c800708920074011844b140e18ec6f28f1111e909de1c0827707da0b2408c80070892112c3518ed11db635ba13bc381023212c413b83e7112f0f547ab43e7800e00a400e82490c76281a13bc4b107b23d5a119c38104ee12c408c8233112e253a119c449000e395c6708b0f134204646b389131292242447a823504660f9a484c6350c7e252c4a087631dad0f9e48483e7124d395e00387150232281c0038b0f0892268438a8119096200a43b189470a62251472b8b3587ce2cd272bc119000e00a400e8e571da2250431f824e9caf00a400e8edb08ce093c31a894a84ef231c13b4d67800e1c54680c119140d338638c8d48961f112422587191b79231e3b2800684ef12c413b8381112f1cac1f68029161d09de13b8897000d09de1c088c711a209da489c44f0892244a468c8d1126628dc4bd853912d62fb62a28b3b81e6230a51bc76f000d23461f385fc84ef231c48b88d104ee0c1e335898084ef089c48b8007089e113431d862f0d9e24044c38c7d06fa0c1c12c86e51cb21dbc13b893d12f61f2419583f90a8a14c43bd88c3020a25c2468c44f08922344489c6cf0c2d234646389810cd6245a463c381096200a439586cd0e4e1c1c3b0c3ed055d164622784490c2e18ec82343818232001c4658591070223543b087670eb6236446d86cd1df51d863b088c9070223542fe86e906621b4c1178a3713c11d86469838111aa1644224844d0ec222c446388d90d9a143c67048c786720e0446a85910232232c003844f0892113438a874f1342236c1f88e590da233823b0c3810a8a23521c0c5910232232c00383810ec21db43aa88d911a6236c77d8e0f0dae1b6446388cf119203cc45889130bde167c2dc8ecb11a1244e46982031119164608c88cb000e359c08c88cb000e16443b788d28b23046446585910dd2113c224844d0b16151446788b10bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0407989630eb22504103839307f627a415840f391721b3474b833101e624a21bbc6f10c9601b400380f50ed61d444b0894112c61b54103840b1d2e0d5c31082fb0881074e4b4895f08a625fa036c00706ee01b40e9889b112a1dac45585390a8a0f4c44f41d383a60cc436c8e97000e01b444d8759115d19de19886d90d8119b61e1890686ef0ddc003440f881e0aba334c669128e1da44a6437786ee22921c5c38b0d76251a1bbc06d0ede226a036c80f03a601b444f86d706ee00740148023004e19b42c5915d0cee0d6474d4677901e074c036889f0dae0ddc003843b06ae0e4c74b88ab0ea622ba336c449089a143a1afc35f06d610e2322c7570ea225e21bbc3770c8a001c3ab88a486ef0bec31081d306ee1b5c74b88ae8c8b01b444f81d30c6f1124226859b8b163c6a1bbc06d113d0c4636b8e9682e711f460940c38ea21da44be406d8622074c2278029003a11340118027000e01b43758701081605cc8ae80c30ed21b0436688aa82e7074c0368e0f111e3d3c450810708163a842cf87010dd60c44227844d01861b0436688831155030e0e983570c420bec184843b07c6224a036c119000e0c4413884f5096212a422588af062e22943a888ab0a8a166c2a0853111160ddc44e88a100da18bc34488a9018605ca1e9c0f311150c5e3ab8006862313d40e9889106220fe4457800702321d44455863f0c760dda188c89109ea3784188838f03a612c401483d2862312c425483110d1a18c431b83168c6711f43194639805a318a319c47b17c918ae227844d0662461a30fc02d110d098e227844b04c509861308b8e8b4b181c6b8427b84f603d44a7432b81ea0cac4c643078cda0c1a2cdc01d00463a2404445938b4a25ca2c8c4b31c010f6e1b283da871717341c545478d9e164229fc03321e90c061be83008a330e4436241ef8dd607ba28bc7591529077625d81dc89cb184c7b74477872639a2217c4d50c550fe62058e5281eb1c5407a4015806a00521f4cee510610f6e1ae8476877b3b947a3437382da26c21a7c02f13bd0bf615e8a1484df00c428c423182de462a0e9c8ad01eb001c3ae80f4835f074c09e89ea81eb001c0d780f512420bf40d788ab01ea09bc086c4b100520e0a07ac1af04de03d418a88aa81eb06bc00380f5023204340358a270ced04360d7826f000e0cac1a7840b01ea11041c389310d92112c2278685130a0e3c47f8259072223041b9843f0762043411883bc85fb06bc137800706560d3c20580f508820e1c498839111820e3c47f8373087e0ec417e83bd921e455c65d438386320aaa1a7c75d13150c5e1bb8118835f06bc29c826f07261ba407a832b02320c5c573843d06c2102c11786cf0a8208d218bc1af0a820c5a11bcef711fa23cc11b88f0862f06bc29c826f06560c5c1a7896d126a151407988c4862f0ec40d7853904de0e4c07a8119081639a41c1891d101e025c75a83fb0eaa244c1de83db08a6242c48c88f7062e24a21edc91f11fa244418b892e877b23e448d890d062e24aa1c1c539023218ec18d8377914e2274229889e835f09bc1c980f50656001c014801d0046009c3c58e6906ee0c6c0d7437784de0ef4368853f06ee03d41c9800706561e2c205843d0762113c22583db07061b8455385910c8a1a143b188bd06f223ea1edc44d089e1b4472c84b100520f6c15743bd800e0ddc6b280f504de0e4c195878b1cd2102c21e83bd12260b243aa86cf1b1624721dec119000e1d8c0c2c18512c90dde2a3826f072614f407a800706561e2c205843d005200741bb838307b618fc31c824d13c10e0e3b1892c86ef001c3b18592862f0ddc17e430f833a27aa137cf1504f604640038763128e14e429885450a82250c4a288b71282114c2728105129218ec3178edb11ea252c28b838304b220bc42a87cd0c3e1a748b440f584f6001c07a859b04f603d43a780f504f61d2c29c83e91196250c07888b681eb09bc07a415782ae22cc46480f11255055e07788cf01e622c207ac74b065603d41b0840b080a0fe4217893f0da624d41de89fc81eb055c3a58393087612c4014830f055e0f4425880291e52001c3a586e101e90c3e0ab874b072610ec1f08c6b0dc2001c07ac76301ea234a0d7c76322b9055e18b800706561e2c218874b072600740118027061e1d0c3a381af02ae39920d7c4af095206bc8ba430f89623724187887f062f001c195878b086a1d2c08c84af0052007401184a9004e112c6ff87dd08222a4c0d58e391eee055418c831703ee02143bd86331ac91e2e3b1897c8ef71c6c009871908f61d862408c088e9f07f444d474b8e961d74003474d8e9a07fc103888c8e9b00a400e8023004e234c0fd915c8e9709ec4a6874b079b3664003432b800e0cac1e6474b840e22aa323c0f111b1105e46c896b01e2230a1fcc4b1095e0dac202864687e3081c22043cd8ea21d2c4c4432b8e62001c19583cd0a720fc41a783f917da24ca1a7c331069d0fe63a5800687e31d2c4b543cd8e961d5c4bd438192b214e44a9434f8dd212c425786d3045e1c4c1e685fc865709ec413800684f7001c13d873118f90c2e4b58453130109ee0038419140e231c4c68007089e11341a7863b0d9e18bc4808e59130e1d841be830b04b224f437285310a8a0cac1fc8971118604143bd87c904f61504597434f918e) (ReplayFast.packedGroup 6 0x1c04121802300da031c03f8081019e0f8c1f686690116437c07740cf8e0201b4258844f0052112c394872b0dae1b543218685012e0ac44d483b71bfd031e160870100da289c04b80c703e20fe4722911107c63b4a063c02300da289c00386eb0e02090c334808b0a6e080c077408b91aa1dac465402383a6030c011808b0a8a112c07981850186031c03682071b5e08dc29c876d01dd022e061844b01e6008c0c28daf018e01b4045817307161aec10081f104c614ac73880ef00da3c2c3a685a911b5022e03684af0952171c0f8838a8047031c061801d004607d4045863b019e001c061806d0a72081c11a40cf8186007401181f5011612c425486350d1201b406380d9019e1b3437480d1045e1c1c014844d050e001c1c58bf90b4d07d609980c681a3031c06180f300da112c31080d1019e04cc17d836306c212c400e80230952022c31a868905c9074e0c280c3027a1b3406386e901e601b422587011d2e090c1b0862101a23a8417d80cf0266397c2f5863513aa074c1f18e8c83a7001c225820d09d6074c4b789770d4a119c5b241d38ede0f9c4654185818604f436680c701e601b400e8023089607ec0fa81fd000e061431d808b0716034474b4185818e01b40fe81e903f604f400380c30d9a03cc25784a907163a5c1b08ea10b8614ac0c2413d84f612bc063806d03f6128c10385990402030c224844d01ea04f4369850f01ea105a09ec8d9018624cc3708896818f030c09e80f5018e0cac13d827708160e4c48b843d07ba151c18340c7827a030c03684b100520c2c06383931e59031e0e98007018e0c4406140c7827a030c0638d97062d031e1f580c6862f001c1c5858f0e550c2e00380c300da0fb4876872b1b2e163c1c54185830a1dbc482427780da0cac13d831908ed05ce0b9847b0902302a0b9c1731bad074e00380c3117e09ea09ec0070ece030c0e986cd027a3a5c13b830b018f244c2a382c9018d0c2e00380c306160c461c5853904690c2e251801d07c602a213bc0c303a61b3474b813d00da12c422784a9089609dc1c9843f07f60c6c876843d0d1e151c1b383fe84ef074c06186cd1d2e001c09e8276846b03cc4828759046909de1c585450a7203bc11bc8cb0eb2236a0e9c13d018603cc036844f089a03d4195827b08160e4c23b843d0632151c1fa830b0da2396209ec0c300da12c4014838d027a0cac13d8cf508ed04f606183310dd2113c22687230dd20cc4227844d0da61b043838276821b0eb40c440c7805a01b425180db228a0b3c14981d2818704f4086806d089e112401184a9000e0cac36a8b850186081c11b831b06820e3c1f88409018e036c1498616846f043409e8007018601b45c28207065612c4254844b046e10fc18a868f23260ef211bc6d5089e1124014801d07c60f7c72d41d387d6411a09ec10d03a604f411b41d3821a01b425884a90622081c32581d306821a3a188c10d0613001c061c6450186262a11bc58d000d04f609e8637046d098e131897d0b2623ba131c26311d2168c47342638b5216bc4b74237821a0caa0e9c64b04c6190209ec1d3021a0ca411a410d8612043409e864b00da09ec11b840b06360fc2068ce5d01a10c2609e83cc846f09ec1c7864a827b112422682370b36001c09e810d0ed6074a11bc13d0832054e3348006827b1bac3808243021a03cc0a9813d125e114c4958637046e001a121c44f089a19da11bc7691259054e08681d302a60c4209ec701021a03cc09e8311120a102c0038769030a3d2c03682070672153c879851907620f8c18d82370d8d04f61bd862105f61ac41b08357066612c40148007027a3abc21d413d86c21c04224844d0cd21d1470785b90b3e23844a281071052250c2c5850e821b04f408681538ece001a09ec153079a04f413d42338d0a0aaa0e4c313055504f6036840b040e03d44c4837b039224f411990ed1df2245c5c0813c846703d4036820708160ce41d881af04863914119830911d9090e2248243208e0a44146844086130dec227859f0b7225c408386c71052089c4b586db0af5072607a844f089a1c3472c87dd1eaa3d2c36d859f11da25c4765896a835f03d4036820708160c648ab83cf193e398c46c83b7127a230c0d781c911d9054e07a8152832f0d6c1c483bc82a724cc13d86eb0c561c3449e86dd1312113c225838702a60ec41a58197044e091448b89010c920efc184868511b2248c6d0838512d5054e1c3840b0dd618ac386893d0df21b744c4806d089e112c00381531b321a14103892108820c6c2bd8901073e089c3f487cb15c5054e1c3806d000e366410384410636192209ec8791201043636a8e9681e704344a080f3146e2562086c0f312b201b4014801d0046009c1e98105062e102c003810d06660d5c3108939088210ec35381f103f6054c57588e3027a1b0a18bc96301e60c5c4ac4105820a01b21bbc3150705043674b80070d9a1da44af4105862a043403640f381e6257c082896306531d44003410586ee03cc4af806d000e1dac4a0831b040e0e3c73440f38b9a04144b180f5070225842a280f2820b0ddc31a895d0dca0e5c03680f512c2151445c80070c7614c43ac895b12aa2504082831b040e0d047388441123224a41fb825f0cfe0ca461c437786ee0f4e07a896086ef0ddc4af85cd00da12c40148545000e)) (q (ReplayFast.packedGroup 6 0x724172c007004e12ec08682011f12057489089eb00760294172831700aa19641628e2905d21a941848ce685d3344406f8233a162406a100c1fb0621009e08680271faa0802103c23313a1080610086a519ed080608680271c7a0b1c08680271c8e057471e82b309720c6c174803b013a0b9416282010d4a2bf438f8ce70e42124c78e82071ada1804307825d09ea1e242c490090a06384c41e8189075a0b443e285a70657085476a4027804e04341748ad9045d0ca63959126846b37fc31341af9e3e33b2013c10d05d208bc18d81f5004e06ba040c1bf0751009e01d832906560b341e080a502f61284252823513d611ec0408697004e29444d3432b865608d2196ce230112023483991ce86570b0450f832b1c820bf614582fd064d0cae25284a108f63c9434b867d14a234b2194c6971a510c6e0fa8e2c862f07d459c42e9821a07d40fd8bc505d23f54188c6a5177d0ba65c98bc922262f345e1847b062d043608684bb03f608bc06a8bc5088e07d45c9805505d20c445e180430582424c78f82e10cb20a6c0ae8bbd168627ac01a8bcb01be157c7d542e9845e03540fd9122821b07ec11780d5178a111c0fa8b9300aa13145e4810d059a3bd44f59113179a3c7c32c82e91779043611780d503f62f1455081f51726027418c8bc30972010c34b8bcd058219ec086909286331a5c5e6831186223c7c5de431188f63c941838310862f269c23d80f7062319f45e5430b8c020a4c175430988f63c94183867d19f90c1e23d80f71e490ba601a8fc485ab20f441c87c50f2e17ea040c19d010108de16a82ae83eb144c17282e9097207d411b8e3c83eb07ec17282e90192001c55084b909ba02740fa42e985ca3e040fd802d17850b9634b86a519fd09ee41c8797000508de16380c48467142c1a841fb845e3b0411b81fb046609ec143c2cd0e1e437213dc031009e111c160881105c219ec10a801b053627ac6ff80930d1618644ab8a53101908de1178ec1046600c40fd823704f60a1c1668af50b9227ac04988110cf608541e88e1104e2037c66142b1a0120e9c33d428784f6010c25c86730062013c23f8447050e02444fe82bb058219ec84982b10e420b94183881b02ae0ba2183c09d1e122c2424790090e0e29e2174c81b0482202c372895685cb001c0c290431bfd0ac604e8b07021b0434804428784f6010c25c8031009e11fc6208c3b0e420aec143881d103e1fbc3c0807305820b8433d909304e20e640ae849b063d0a1e566809d1e1217cc621427b9c5a09ec23f8f2501ee19f43508d2e84f71a8468a42778dda284a136d17b002e137406689f1014a129c85e4267859a4372131c6191c7109160b28a708487310c2ea8c4684830244018804f097e11fc223881d1036207c706880b0f02384c27189571f7601cc12f8401020e09d43dd87e50f5e216430e85f50fc21f3c2ae81a2846f144c11741f1813a07c211ac6971a25017e16582e9019a137402f42338d2e08bc6798f1f0d4234c2117c6a5133508363098a28840f2bf404e85f30af9080e73586be84031a9467d41fda2c227aa0fdc6a11a3907c600380431e0612e417484dd03e107d6179865903e312d40e9c4b900864024385868e839333dc34f8d1a827b154c09e8550835f1a5c68d418589b2189a0abc32d065e1dc20a9c57506e904f636d8f5082330b1c71e410581962332080c2ad01f70eb480440f5857603ce19e91bb1da903be0168c6081b318cc6bd848117c5000e080800301f503461c482451fed033e003826704da00aa063c007082a4072061c0071ece47243a2408b85761c7a00ecef513d5001e08c801d000e09ea040c5cf01d501fe25f8f3d14ba11b2036c4bf15521382014c0550b65009e6f68df3192e34b40768ce2800f03d4003801d004e262429e801d0279009e3788081000e14e429b80c2800f00740368027081600a4082808b040e01fc1f8843f000e03d448b8387071e23fc1d8898910f224ca045c029010300741e64029804e007403684b100520ddc07a896b081601b423b8c9f03f6191c461407f835e10fa013c01d0655008e1ae8f3a803b009c03f801d0716001a00ec01d07ca01b40fd8105087d0076251801d01520b1c395807f135201fc01380230a7a0c2203fc07f004639c401380070a822e1203fc023004e01b425784a900fe07f42c7852f012e17bc2e584b10052103a03fc0230a8614dc0ab40278946007403f8081004e090405440278102383c03f86eb0e02090c013808b076203643958dff0b1e1cba045c07f0946007405480c70102383c257802707b2056c04540c7800e1a84009408b8102001c01185cd00fe1bac380824308f2128c00e80a90b1e1cac77d84950dea033c36a8a450d42022c303897f0ed62522040c0d1003a01fc3758701048600a401180c70c7a09440368081094603bc016871f01b604fc05481751e46216c06c40ef80da12c401481c881b30eec49b866d1249034601180c70c7e01b4040807f019e0c6c0a940cf80da128c00e802d01b6060405440c780fe1c0400e80d1018e1b3486e8726818f01fc37587010486411c06384b1089e00a422580ce81a301fc37587010486411c06384b1089e00a42258d97019f08cc32140c7889e112425e408b9aae1ea4654407f8e02008c03f86cd1b2e1c9c1f6853d0a8226a203fc0070dd6) (ReplayFast.packedGroup 6 0x32dc1f28697197107ce0bc84b903e61a9450f8ef513fa0b6c69d83191a7907ce4cc86a51945021e03f80f301ea07cc25c80270bba124c78e80870c020e3c6b684f50972177450f8ef50e3e022c0b782d5202d0e3e2498d6d09ea12e478e860f0c12177404e86a51332309c34b919718c620d47048f4d072e31820f9c4b9004e177404386a5143e312203fc02701e603d41c786a507ce01fc1f58ef507da0aec39081f313350fb638f829901aa2b3c34b8d9e87d7009c1c780550df60fac65741f381aa07ca1f5c02700aa1bec06a8299159e2d621f3caa31a660a6406a8acf077f1a5c6a6438f8d4a0efc1c740eb81aa03aa0f9c2c103e50efe1df83e7077e316c06a82990d2e2b3c63d43e78192144c02b86971d3a35da1dfc607077d0e3e5518c4d0a2634ca1c2cef518cd08b60b68e0a82f3177407684f3151642a48cb40eb859a05ec1e0407f80aa177423d83bf00723eb4075807f2346207440d81911002383440584551c2643a4431916c810f124c6b684b91e3a00ec06480571e56021c318838e81e703d401380f302f1064e352819281e702741c284b909263c746b686010c12183c27a83e7143e1a94598822d1cf20f946c68f390f1201dc3d187bf1e9a00d465a8ef501e61c7a116c2b30116172477a815d196a2a2c01a8b4b01be1e24116807701fd0e5e32c84d906120e5a1c5cb3107150f9e35290911a710f9626c831b061213b21c2c6a5070a1a5c0c98d7315b637320c9c69700aa12fc23d8f2523461ffc706880b09c6384c6a1859d21d2064c12f8dfb105a1f421f1c5790b8d0e1669c80d505320b0475482d38d2e35820f8c035056a03ca0bcc0f5013a05e425c8493143e1a940f88c5e8563003c76a41f18a262cc434b80c11b1d05e60bc8c770a26074e3528d7282f32aec1c240f5804e0b4c0bc80f503a60994158869701560e0c02a8027013a27f4352816f03e212e418c8043091e35b427a90ab157e04045f441f1808612e456281f117d50f763908043097235b422f84f50c023a9c80b438395ea05ec06d8e468563015437d82b106fb1a5c5dc4225808612e424790091ada197411242b1808612e402a86fb05621a945d5818921250ac654f8043097202ac04e82c71c7a0ac406d42db9e7242a488642658d4230120f8c2c11faa123c80481f11ada15d426f8f3683e315c424790090cba0eb415682af05b60b74189802500420ef40ad86f703720992080c65905820b8408041d380aa42ba0e0c37d1c320c0207ac02702f20b4c89283830d2e010c25c80270bba12fc04e81f10d4a070440e8b4708f235b422f84f50c020f740e98a97172e17cc5d1855702da00d42c1883d106a20e43e28e090f2e3d345c88af501ea2e620e0c4b9013a3b9c3d183dd03822e5c160867b073236d45c88ef506322e648868ba28383196425c84dd03810f7e3908ecc87bb2fac179c5131749074e25c809d09ba19640e0c2f30382074a1ecc6e50dce11a20e9c1d3063507c65ca8aa517ba1a940f88bd087070e0c5cd43d59dea2fba1c1c6a50a262f820bcc2d3004e02740bc8383045e0f5455e8bff0972010c34b8c1b091e17cc6b6845f183213d43008f39006a1e2403b87a30f7e3d345da8af517ea0aec079c16b01e50f5602a809d08fe468c13a86a10d2e439c2e68df71b9e37d42f983d189b242fc75c427588fe01548d18031012212fc223881b103e383440581570f02384c6a1910912ae3eec85d86e504be09d43f288591066145435484e7099218721c1c055013a2f646a48b2108fe468c6af86970be635820bcc2d3004e0e0c1e881790a262e820bcc09d0062144c56b8c77024205e434b85d7192617cc64843d1804e02741e883d38d4a2f9a1e8c47f22821e0440f86a50d2e390c5988d8f1ae60e2e2f98d8c8707314c289838285a7009c55182d2824f11ec027803302f2255c039812708ad0b4e01382d308f60e2c02a91a307a20f4c79e86070d2e3c941ea8c1b01ee30621eac44303b201f21e8c6a11ac50e2e28983858d423252169caa308f60b4c1c183cf00aa468c1c286a51b190e1618383ce87070e2c69c42d3870611ec1e7805507a63cf41c2917d07a21dfc3be81d91002383440582d31f423ccc88543d3903a200479243d18c0e110a1e7c02d079b1a9462f43bf88f63eb401c8c70877744b460143b785a61df21d4c16f18c90e9e2109068873f41ac855851109ea046c2a5439789b242f471582e8872704840bc438f8a7614b44f6438d856a0cf438e83ca87171a9c6b140c180760324060438982de058c5d64387812621aa1c2cc1b0d3e2f9a1c1cd610d3e34e21c0c4d906110dee78f8c4486ef05944f543678d4234aa1a5c6a1179d0d0626c831a800f001c3ed4331800e1c12197c00720050cb600389e6822f001c08b4109800e042218dc0071db10c660039042862f001c7514311800e38a2132c00704c90c2600385b685d3001c25a402b800e00aa172d0a921890a9e5578d2a84030a6415341fba23e42020fac2cd07820a2c29183d51de1072614c832c821b08544084027821a07247ea8027039212ec0fa81fb0402287c5e242018976287c5c983191785072601381c91d0208020e4c007021a009c25d81f5040200ec8908f89014a27ac0c382e51a1a30f468281c90cb20b147148ce91a32071c303833d033a26dc81689ac8393))) (q (q (ReplayFast.packedGroup 6 0x3c240c08dff030a33220d6c22f00be06b411cc0d710a6129c0d482cb043e2864357828d1de20a5c1a641ad9f3e059c06f855d088e06b4027802f0582144c0d1828f088e157406f81670346035c11c8e8b0302006c71d84a71f560abc16883991c26381c6da42398d2e367c6a6820d85761c8419e820793823f0c4e341ad82ce037c2ae82fb0c42111c5e98aad006a1a5c60181ad173601540ffc2c103470b8432c8faa833f1774013411f806a05c415a833d04720ad419e8ffa80e7123c6b6850b07620cf41a88073147a025c15d8a64820b06045b040f786a2142c36e846280e7123c1038d6c80c312e406581050189017e23280b700c201cc11780f70d2e035c42984a70942263c3508c951bee42f402f40f780e608bc06b8853094a1284331898f0596018434b80f71e3e337a07bc15d01be08cc350828d052e0c841938df5171637dc17181ff03d645d2039c06100e62bbc6558af10d4a1a5c7928cb519be06b4618867d060e3372039c06103461a5c07b82fb0c42035c106811f0d4201ca08fcc531ac22c840d64073809e12fc01b80df0126074422386071e4a1ffc40488031c12202c3c2881f1e7a17347d08fbb12ae01cc0ab87710236049408f86e704b2086430e885710b2212c3f285e3033e41940ae816522b6084a106c0d7041a144c14c8acf1925083655e8c1b035a2e820d1c69700c203dc01b80df05f61a846b180550126111c79287ff1c1a202c3b884e31c26167410c821703360daa07bc697079e1a9469c820d1b1d01860e884bf088e269c3ff88031c1a202c40f86a10d2e1a947848621067e03dc030810789c6384c2ce90e90802097c08381a3105a1eba07bc02d184e32e407b8cb6867f13f4049855d067e059c330865f1c3d0dae6fd87d30c39018661a806119c908ce02a823286bb2c948ad829485ab05d478c42658d4e2e9a106cf25060e19f46c640e9808236a4036850d041901b66d48041097612fc13282cb051a1fcc14d806d043e3ed477886110c1641842fe834d06ba0d6c1ac80690c5a00ac08880e90d7213bc77489a505a2384c3248e0d08f2206c7ae854c80db12ec3f9806d051f1a5c63d406d89761fcc0ea804105960a6c1468da9097e111c10f8fb51de2184483085fd069a0d741ad80690056044407486b909de2864326854d0b9a179c79e806d1746206c8528b9084eb180419c8a4484cb010425d861f01b6438a0eac47b08fe2e6a05bc079016e3c7c117412789720c62060c49523a102de03c80b7004e465434b826500aa075437d82751546332c0608d770596035409340c185f6030213ac055154642bc60141d584ca1a5c02a8dcd08f6468c6f983a718360a4c01b86a51b1e0b2c06a88530942129452884570c020752132c1f30d2e2a8c63d41f38d2e324a0eacf490ab5049e07582fc81e700cc86740b780f202dc25c85130c3d03be3508df6816f46543f980b7110d03063528d76816f00b48788852813b0dbc1b581c51d7901fe25b812680f301fc079802701de027405b83eb211601e406081d50d4a1a8403180eb1809075602a847f23461a846e840c1813a009c07780b707d601e42b5817d211612ec060822f04ca03d606a8f88818312fc23f827509c227f42e69131024205ac19e85950efe13d416a4079a116009c03c8287018207541cb8c0080f312ec07a807903e63ce43c486a10f463d3466641f3943e300203cc05508fe468c03c40f581ea075679c87890d4a1e8c7a68cae81eb1a946ba40c18d4a07ca05bc0ef21161a846a7409d804e027407781d507d6422c05b908b097603042898a1f17350306352908b01ea2ca40608c5a816f1a9401883f1051e09b405b82cd07250a3e1478c78816f02dc8bd43f1851e35d21c9c03100f20a3e2eb839280f3013c66489fd227e01e413741f3995e417c6ba41d581de02748458c4d162613740ea8d4b0bae0a3c5e9802f0725075626e81938976049e2b2831a81df03bc0c9847b01de01548d1867309760fac1d38bdb0d4a287c69d40ef88f6027409380390c0e1a9479290cf1006207c79e85cd03aa03bc83e8a050a262e8a0eac4bb0aca0c4426c8eb90c9a195432b865b23621f644fe871505760752093c47b0ce60fac1fb85d71c86207440d881f0f462004405878107f60bec09383ff0076144c06a81f310da0fc21ffcb9522f63d3405b8ba887f700b41fcc6a518910fde55d8c5487e3315461285d71c86208c3dc82c122a631245588c4a87db05ac26340c1892a03021f5c4bb07cf1964188439f8566437404540f380fe0e7c34b80f287cb0aec19e816b145903ce35080f2873f01fc013839f0d2e064c75643a7806e015423d8dab02421dfc3be8fa121ee20048b890c0873f1a5c25d839f0d4a18e483e8a1f15762e921cfcabb18ad0e5e16389a2871f097c3798e670c390cae1d38063084a1c7a16ac077000507ce25d803b0d7a0a6c62a8f4d184905e605f8d6881eb422c5f040f3a116374a014c39f0051021e2718e1303160b44650815a80ff009c07a80f300fe021c0f984b90bba00ec04e84931e3a35b4300860f09ea05e43528a1f1dea022c38f86970e4205bc16d901704ba20f43c487c51c260b44195831916660b52195cef50e3e35b425c8b3705ab4024281832b148505e62498d6d09ea12e478e860f0c1205e402a809d13321a9456e816d2156) (ReplayFast.packedGroup 6 0x44bc255850d09cb08b427f805509f23492116cc3f18a208b441e883510721f1470487971e9a07c4272450d9f0237c2280c2b30572268c00944ff8936065427c87250012004c7c78ef5199d13e6855815d02de43542e444e580263bd4617402982da00a2116c22d187d12ae8458dea890f122431285ad0c8209c430084bc885f12e40698486840b140c27284850c4a135470e842f17e614ac2d6829d06ae0dd410284aa85630ac487f44f380c61a946f744879e3a121c84b44ef81fe41dc2c3446189ea1182276c791095d139e268909a89c3058c8d090771fe1103e2078d5a89bf06546a2905107a912c60b08a1c804b1ec401284b0874f401c6da40398eee00e419e80df074e03fa266c177207511be28d846e898f155c1fd4303937a365418144ab89564212036c56f00d903ce24080f283a70c640e941cb8912072a258c6b9096112fe0328e4e83eb03540fa44bd8902286a1edc4d307b512de02284cc80a3175c02844b589123c32135c4890df900f601e826a839742840e544b18d66290a1f4c48907d112be0488818865f3774668888519010c0e18189c8839f0cbc0e744a99baa1d846de44a38fba1034345449b804e345a23bc1330aa111b608b8524854f0a9c236847720f23482245c48b0eca1dac4fa448b93b61d744ee447f89aa10bc5f982fe854f0a9c8bc8d2488ef17642e88d1e88db178455785d51a4d0bfe82782ff06e10f1600c8cb087731bbc86c41eb939e16fc1dc83c5139907a60f481eb064d11a654689cb0a2e1d7454742a7a0c60a9a231c049099e42ec3c380b088bf417c6624453a0be30b2227c16d07f5113627a84831ad9112e0b883fa889338f42e4817501b5110e2ee869288833c146a9443b9fa2019421d443d82e23ffa21dd04f050a1bdc2d644178f6a1ecc3d18e0d213d103e19e816b147510062ee83ff831a1fc21fdc4e910ce46821fcc4fd1c3d08d611a867a87ef0b9c2188322871b05c4211871d1d3e403c1c643f1982205b45e343ed82d60f562ec918887a71bd42a743cf872610fc52b83cd812e26ba1dfc5d907d90dde0b58376861f065418743af836a21121d3c4f909fe1fb21d0c4290bbe078208fc0770f7e047a1c9c01306563d1467c434d8f12138a067c0cf0c59065e1a685fd032d0e2e736911486871964149803d06863d5c88c83a11f260bb416b43858a224132061c87701861a221b5c51318ad0cfe2898c92866329a427143298a26314a014c05503a2167c01442398d423392077c69701dd07be3508c1c826b1a8464c412d826a04b441d40879c1a01e62ba808680e7170c2a886f503dd01b6252856d1f463c7202fc46500e612ec117805f00f201044298f9101aa3c7c036407988ca01e411c42f989760b4e387909280f301cc232818300f108e603c822f1f2a01ca02fc22f00e6010c11c82cb05362d3402f423980e608bc2328e4900f1082e10f82c500760a4c1268ef10c220d3410e835905f20ebc7748f00816f035c0ba866280e708bc0398465016e075606b866302ea08e2083c0d510a501ce08381d500e611ec23280b708fe2ffc06985810076373c6a4911d1b3a447c4d0832883ab119405b8fdd08ca02dc082846500e611e405b81071bfa075413c815d109a044c10582d3067a436a169c0d31c7a0acc42686011cea16040238271000a1ef434b86a51c1a363c3108cb518be406c1c5420b99562c7c5908c531a72037c34c82331ac217cc6af41d580e6041c23f83d2820f119403980b7045e3f7406b847b08fe111c0838e8b059a060400d803b014e129c1058baf012615742898665055e0754601839910321eac6da420b88fe11ec745803b07620f52083cf9f020d081e1608990820f035c23d847f08ca2f4c337833d05761c84160820680e701cc083805f08ca02dc0a2817504161a5c3328c928417041c02f8465016e05141e6807385a608bc039810700be119405b81751506035c02f8175028a0cc4792880910061a843c2881f1e7a3c242e6820b023614fc5d3420b841606ac64c433180be051406b8175070a0aec0b8899c85a7041c02f8465016e0514444428f82ea035c7234073820e119405b805f028a05d472380d707f2017c0ba8e4701ae3bd438f817100e5041e2328107016d097e77a89fc820f017c12f828f03a204ec1698107066208ba12fc22f051e017c0ba80d71c8e074409d825f0662041e34b81068663017c0ba80d71c8e0c1e34b82b58d42374a12fc091077e1a5c12f428f80be05d4332822e820f3c943ff867d020d097e4d3848b020e1ffa043c3ad010d09661d68e2e820f383440581068483007c73a40e98d4230d202fc24103a21a9402f84bb08ca01e4350806310a6035478f80e88483017c25d8465004e060c57c822e846f195432d420d8caa14020c2c183097617a426c83311d21017e23280b700be3f740c28b89030a017c06f84b9020a0834352871f1a72059410f82c51c7a032c62f82331b1a074c73c420d820a089c38f816500e5074e26c831b0cb208da02fc465016e061402f81d301ae08e410681810cca1a5c6e6420d9a920b046ce833d0576270434b911f159e37320e9c05f03a6061623280b7030a3f7411741ad8a262e620c2c465016e08bc02f80d7035a0b0411c8ca5030a2ebc8aa820d197906162898c2b05822b8457281d10d2e332c12086650cf6)) (q (ReplayFast.packedGroup 6 0x320c56885f284bb1884112c4d5008612143128bf308763c0c43b41018c4204044f5805f008612e42bb825d19a62ba417082c1212608940c4425da32a04842ee8043097209740248b690f5a2bdc67182a58b2e134c2a4425d862e0ad2080caf5008612e43108101004e0704390817105b213140248871029a2c346788597090a402415d82c1169e37f41d68d2d0c020ab42e7825d05490b660a68c44838334240a6c2c10cb219ec169814d0ad1040601786210bba05b489281210382097c3908101009243dc23c8d6d09ea405c8e2827b106a20e420d833d1c1a1e04869806f04ae0b641804101808612e46428ad102010706090816d0bba00bc25c887106061c8418b84c5009243dc5b484791ada13d480b91c504f620d441c883f08360f0c19e8e0d0f021e5c3dc83dd1a86434c037864d04ae2d3c59181c0862f0c5c19e844d04f705b413d9016862f1eb462b430395ea27f217bc57109a62fcc79b42b580862b2c6198c29059a3c0c25a8e3c853b3c1414e42a58f124002116c28d1de10796269822c83830124017812113c601bc0e081e48543155c8a7429d89aa0a742448bf2853f1eb4013429d8c4a13547e8843b003e0b9c25188770d1612cc87d429189aa3f44244801717e602a405084a7096909e659f8dd2848305d4332422da0b21ce2114c69700be08a43d682b484531a846e141d9851a0fa20bcc0df006e15740b183fb09d20a840ec8e4c817f015c0bc80bf0109086651780991385085e39081338c0e13ec0918807093a42e2091d01309f5034e2608122815b037c04980ff028208a4056877880db017c6de401380da004c0698f8b119a1cac13c842f092221746fe863b02663a1c2454133892237f4069885d0c7604cc0db8551042e11a42758210842f09e40fb80d31c7a23347fe849110ba142c2818afb16da360c1b084050b4d004e00986a100d9004e01d80d3223a085c8a58013011634da009c0131f1636140698d712296160469b82710b4a0cf459384e8842f1a8c03641dd808e0d4a036c06d00c504a62ae80df113236d42c380f901fe0ff41bc87e90f3e04a2036c6a500c6044c5c38b8303ba12e434c8df109b201b418d41dd81a600ec88e8dcb1f1637ac0098fed02e2077466d855d07f2181c8a58d5c83bb05d40d582411d8904fe223822c82471314261411d98ba067465940fd9e623852059c4cf0ba6155c88680b3106a193c8a740b3832a155c886816f106a20fc7068817229e1ee48248d43016616d432981e100a60bdc201841e801f003c07e41138052018a061c4811f3500a635281130052372a053c30f015d00a6352802d191e030c016811d144e00a42798d25182e35143c487a31e9a336c8dc84bb10da05f400c80a71b461cbc5a2812306da0a740ee8f610521048e0e68adf027e0a7a08ec0c3005a00a42798d25191e065408e85011b52004c21f83932372048a08ec4f3005a00a40618c8f1a4a06546ae82b70076454c009843f07260474091c1c719b60f3c258411d807613cc6478d25032a00a42b5817d0536004c21f839302d6287434c82a48073037c0af8607067a3b5487f83c7042e0864091811d073a0e6c01c42a5968a004c7b0834908420a8c207800721910a7e209830285230a7c18140c389e600b46478291005212ec0c18eeb0976305c02484451aba205423c8daf0d3237c4440862509aa0a9466d87490c9a030a034c36506c601a418b42919f1600a6352802884773dfc43940298226372c6f5802d191e0fc411d84f30aae00b40148c1708c62a6c6f8848907d20a440f5446d8a42219c4d343f1847613cc2ab8029182e118c6f88daf1e0e0b441f84463888a13b47f743f1809200cc26780b108c642543c4423b805208ec00983f1058e1a642448df10cb2189426a8e170d121f7415743f19aba305c2f88dda847713cc2ab87211aba181c0984029822600a46e5413182e20fe2014c131005107ae78382f108fd04c679f84d6805337ac0148dda81a3129c820402989e600b40688c8f092a00a469240d181a604cc5c6813301a613cc2ab802d088a00ec5c18b87191e357411686071be244740098fed0e5627cc24a858102622bec31880d1167a128c0f5422d89da37e2089c6a502250816034802a83f70cf46ab40bf817e35e20f6c1950e49044e08981ed090a35b46fe860f0972081426b41eda32a07b20f8c16b13f507b62798113211607b46f586991be201842478dfd0c1235b434c8df12116010c25c8b83170e376c6478edd1e062d8c66d810502ea40441d6857f0e560ba4343871283db123c6b684f51bfa180484581ed03e20adc6ae41f1891e35b427a908b1bfa180434c84b9008637ac0f88609045a13740fd8b19163a33ac76e8f0321fa0ba42ba8ca8845b123c6b684f5211637f430084e51bd507ee13984f51a4a00c40b681211c1620f441c87c50f2e14220f8cdd91ab6348c027827302da04847058795047507b65eb8bc718220fc4705883d106a20e43e28e090f2e432c0f891be822713cc0898f3f085e28042498d6d09ea37f4300912f211637ac11686991a46065442887250012004c7c78c9c822713cc255811304f20604009912f0926034c0fd8f8b109a35b46fe803f1cea160428180210c7611b423b81ed1bd635746478cdb0e561c8419e819d14b512ae2798699092635b427a8dfd0c02) (q (ReplayFast.packedGroup 6 0xb04078844322ca2f7c17086590cf60e646ff829f1a6a043c5d68a9d153202cc5db410f82863824347883509aa16143908bf0809b03c4026844322ca043c39085851c6e20848738fe8821f2f045d680ed035901365e48bb51832013440d8e4281e700044cd8bdf0582136411a40f181e22fd45e48161176903c60b483891781030e0618f971335030e06189fc81df1eac25740c39336000407d80c301de05d40788665203103c60a28175016e199407885cf0aae03cc5ee8607089503ce2ab8721088a05c427e8f73024602445ca40f18d2e307a077c0ef18322ed42af84c1088a144c1608ba1033a00dc0b280df01c2193c60d81a30f5a015460440ef8e42035c222851302e203c423d80ef17222edc5d880911ee61eb45dc40ef8d2e03ba078c17101ae1a5c078846d176d03c639080ee8187266c06b80c302ea06ac76280191fb1030e00080fb133607bc061847b0e42035c0b8869701de2ee43d68bb081df13f4160855d0246161c41a8e091b6a0e6433d852317b9030e3508b25177501f65d28885183d013660c8885174100064cd8513058203ec03e80c301e203bc00081210082120410f804d01e6390c300881f049a1e04847404d9e3e1a5c64b400181de048402f80330902043c0798e4320be207440f88010f0211546d5800109ea1b2c026814d1dea181c612414d8c0e27f46128c4f10fa05ac0be81a109123df4524410f8976120462a85050d2e27f464b818705a503be16080ef021e1a5c1bd410f81de120461b8e331006207c62184c1048643ba078c0c300fa03ec07882c1009212048d1810f00820a6c8438238821f012424091a300660484898908721ee1dfc2e6880108aa13d40d08317195903c616080fb00fa030c25d862101de009c0788041162a0a6c0ae89eb01be2a4434b81af1a5903c607d807d0186043c07784810d2e099c00c8ea501e1043e07d807d018603bc01384bb09021a5c078856b02fa0a6c0a681c1003233c415d833d02aa181c2448b4514ca3fdc53b40f1806611144f580df021e1df43ff904508aa38cc0788362821f01240488e0d0ee20d2410a88111a5903be25d81831c75030e061807d1f2e159425d869700be03bc18d81cb190903be26c84d31909030e07d807d0d2e159425d834100be3e5c25d84810396009c18b90871aaa043c669407d8a26030c03e80ef01f63c7c0ec805f006612043d68c83189e181c74741d98902076402f848104823c146438a171859030e07d807d01de030c24081d98f5a09aa061c0fb01ae00cc2408277018506be31284d50912121c5f9846f0dea109c21d40c381ae017c240824105ee1eb465387a90bb60d7203ec0ef01f601f402f87ad190101f602f84810c42012403e81af00be030c18b81d881873c14013407d8c420c0c06b8033090201f40618277859606a43fc84570c020a5c5228a2b0cd63e1a061c05f070101f626280d70092017c24086071c6612f403e87ff1006030c138811b1c1a207c0ae81751f323acc86990e7065e062c16885cd042209dc21b904f1fa10c0e02f82f703b33c7c22041af86ce0c0c0d791a303b237721b3c31706cd0e063d68d52862f131424086071c6601f43ff88031c1a207c73b40c3898a00cc24088031002207c43d80c281df282407d80ef062e0e021cdc4d30a3a1f9a1c0c39b073a1a5c2408381051a00cc24083a2873b1a5c240837319e10e6e34b84811c660e0640186a1103e4154698431781ae00cc24082c10ff2269a17bc0d70066120417b8e32860733b48d18d5e85ef0b043fc426b86e6009a112c26b039503ee07d899a821f05f458a40fb81f6043c112805f17f5089608780fb0f5a0eea087c0fb062e1884112810e8283037c0ce8141108e3d0a087c0fb17bd0406006901a81f7040408782f701f60c0c036437989760c441c085e70caa196c0d0430389761964169831102fa060c013805f08be36fa07dc0fb06063924013805f0086144c160865905362d0c2298c8281f71884845805f16d6010c25c82c10cf6265401389d901f63342181c05f0a26320217bc7ad021d07ce02184b909aa120c0a88dfd17e60c0a087c513020207cc08782f6860f017c63942f780be45cc6e0410fa116043a0f9c1010c420c1c0218dad05ee07ca1b6c86500050bde24184b9008611746d68fdd06da2bd434b8d291b660bdc8ca8d6085ef05ac09084f509060cf400187931c1a351417b8df286db3f740218dad0d2e34a44ec8cde86cb0634829909a86c729c467743538bce44ea087c05f0d2e377a081c1031d4a0b7408781cc86930c3c4df407581be059419e807484b305d412c416982de05a44f541018202266a114c6a1022504060808229062d02ce35080b2862f017c6be4301a2ee3032114c22902020c02181c4f70c2a054a180c6210d2e089458d42ff82e205b45e042d9873219e212ec04720ad040634b810082a3120c0a8404b890a134c880851d0bd62fcc033825d036a012c17f41018a260404114425d89a617ac880851d1f4e005c74a91d682033f74080862104ba27dc013813b008612e40b380df15220b645868d2d0906134c28e91011bfa35b47f580650a0618bc7d185490ade1c0c38485cb038a34c4204846885b327dc112802684bb0974622805f190a17740178121090635b427a82b5a32e41dc825425d8c420974013905f224a) (ReplayFast.packedGroup 6 0x32ca103c0011bb107e60008dd683ef000460341ef800235420f3c0011ba907660008d7a83a700045b341cd8002376a0e0c001182106c60008c16835f00045e341ad80022f920d1c001156d067e0008d4682f300046ac4169800234da0a2c0011ab904de0008d56826b00046ad412f80022c72087c001191903ce0008c3e81d3000464540c780023222059c00115a5029e0008c7e813b00045cf40898002323a042c00118b90206269856505d1017e000801319f1009e01d8e8a803f12ec0134001803e0004114400b93d6059406f888510821ef43d38ed50f1a002c05340278ad60512000c001004e07d4000805b81aa0b2c17e402780b6007c000851301aa00ec246805f010205a401385d7010a099c16683c102ba02246278c810c0e131a044c00101d600ec133847b01123c948e580e881130dcc1944085803e016c02f800101aa00ec2468513010205a40138299021e1a5c044808518d201cc64040858bae000414c80d50a2611ec0428acf18dd021612d808481132b3c1b54085959e0cfa040c00101aa00ec246851301e60c1a02fc5130269016e00f800101aa00ec24682fb0c420a6434b808102d2009c2eb805f092a080409781370112046c023805b0dc6057407a80a10942129c25d82cd1e5e369c5aa8b6f0166377a040c6970002035401d848d0532017c5678de280f7039c1934073857613f40b8821680db0b045bc403d81aa0b2c01e401f845e01cc00082fb0a26188401d80d500da0a2c42982cb094212940408b8d0ab60bf40978137003e008402d80eb0492027403d831d065a031c2bc82548103035442984a105962884145803b1d1602dc0408f21010a07e475d4081851600847a482490c220e2a036c06d0002035401d82fb0c42144c03980f3053212347cf8495004e388c0448b171de647440238179033e068c30381ad08f606bc04081b1185a05b42ae83fa8363011c37d8717197d06be39082bb02de13f409941ad80023e7c06a803b091a067c17d8621053212548e88ef31c46009c7198805100638dc40f90550f06020407441a38a260dcc23d8c4f0df6020465341798002035401d8299092a022402380f3162e0bec31091d11c46080408d848d1f3e009c0bc81a308f606b438b8da4835b000406a803b091a05e4100811b07620aec19e82068347000406a803b091a38cc3ff8e0d034606b4075805f1b4906b628981ad0e2e31b20d6c4c500be2d2466841a39c6620143cc88070f8a181c15d82b081d3144c074417980be354a095c4fd02f102162528d9105f61884042812b03f207dc0f3831d04aa170c08880c681830b2c0fa82fc80db000406a803b05f6188428980f305321234036805f16b631cc7cf84950182009c0448ef3008e1bec6628571037e056c2068405064901b600080d50076123403980f300d905a67cf800082ab1ab435a86171a0d01ce2b2815509b201ca0b0c9c5205a27020aac10f0d2e1a94000805f149636020a6cda900760b1414d820a828b05f42cc414381aa12ec42941158c2217f410e83bc821f281400040f38d4a03cc4cd40fb843e0b140e9408f892200fc14c808f04021824772805b00b204dc83f86c11e060b8c797873b07560c94888886e81e7424400040f181aa44e2076cf9f0025039e219842c80a30414028407d8db21cb2028c0db0231000600086a501f500660658cc080031a9400c899b00020a1c073400180a200040f740518d4a01f44cd80e700a20064076847b00022d5c3d68401176101460008051069503b635280f10032266c028807d00022d5c14f8f1f20aa03b440e81b1175103c602880010d2e0dcc5e640518d4a0142073c00117bd01f6000807d05f600b413240d3802e21b203ec0011336006431080d300fa0b3413640d39336000434b82f2818705f42b5852910d901ce25d831a80031a9400040518032266c00080fb0c4201cc06b82cd09e23a2c0c081a91c76030c028847b02e630245ea85cf0aae181c1fd81671dea2ec2028c1810cca3bd406b84f1086a1a5c02840c3894e006c21a85eb0426083c75d81b52066366a039c0191336000407d86211dea3a2c00b82cd030238ec250807308f211c423983b901ae06a421a87370a2618a406183f30645030e8b58d9b041101ce166818109e210d477a80d70d2e0a44028cbb9052a306a026c0730b890066026899b000201440be80190976017c1698300803318844cd80c3009a014428984bb02fa15ac16090930032005c00d8155204a41cc0e58b45039a389c1b7811501ce122423a86230cb60f4c360405180be030c4cd800100a203cc078851300be1eb40138bb1173a45446058161031a157c20b83d5181d01f602f8d3480a303ec000899b0186017c028810f060101464fe837d0a26050c0b080d300a22e9460f807d184606343d983d480a3051434d8c21158e2b24028414597462e9c2eb83ee8287034c2228b93179a2f2c187816501be038433a9030821f030c0e5804d93360004310804d021e00044cd814300be35fa0a1c0c313360004289912302861a5c5fb8ac31582307c0598ba4828703ec000899b0186013489185130d2e2fdc5d284c500be30342ee85ff06e6405c23c88351c1a079412e8736821f017c604829d203103c63d68bf0809b0004061899b01f603cc289845100be013407884a90f5a4062078c51300be))))) (q (q (q (ReplayFast.packedGroup 6 0x3bd403c8fa4801711f4005807b1f2e0c8a03dc4bb210e44c4114877f02fa200458a8e3302f1002e23e84cb00661c447cb84bb0cb23c7c170903d05a63b7c4fe817d0c0e0aec0054007800e01ec18d412982521ea211bc45f0342195c11b420d81be057c0c6833080f7001c03d8185835a1a8c0d841558bd612ec0c18185041a0c42098c073109d01ee003847f03ee132c03d81af02620c740aa81c11e3e1994427818104ff01cc4fe415589e20612098c4451f2e07041208bb301cf059c0ce80e10676226203dc1f700f6070427e816d1e3e213c0d8847709f501ee1f5831d032a0d3425d87a308b20fa2003c47f000e01ec00982fd062e0154265803b01ce0c1c0b6919d04b60d9c00982fd1dea09fc4fe40e786ce0c0432c9153062227f41df830280f70bcc14f8a05092a035401d829901ce395403d803c804709ac3518328800f0554003801308fe00dc01181311dbe0974303807309fa13a44fe87ff100a38243cc8e371dea27ac09487828263008c09881e703de181c039812b088504c60118013026227f40b582a300e605a413fc2b904fd0a8e4fe816b069611ec13fc421047b27f4395843f07ee3b0a098c055099600dc32c82c71dea04c40b6919d046a181c24042198c0e04aa098c0550996159c06f815f031a2d245a58789042a1e8c83882ae81f70cb47a6856680b309ac1a585d307fd008e009802306de017c580825d00b227f415c872102e204c432c8f071eb203ec17882ed20fe0b141498b8d1de20bac04c86dd0e5a28e2098c72100260c8c2ab830b026101660098b0106de0d0a011c03b00260a8c02c81d903ce0eac0e9816d047a27f415c8421058a3c1c07d821905e20bb401182ef04fe3bfa11ec1d307560d0a02cc03b002602ac54d82c51e0e0b4417882ed00b2384c3c4878f10021f5411e89fd01f605ac15c8421061a0864138835f00460bbc77842d781be057c875423d85263aac30084e907760d0a02cc0ab15360d041a5816d05ce27f439080fb1e0e0bb4178907f0cb23d6401d829318b20b5c5c68ef100b208f41a280990e5a0cac52342e786820d0a172c0910aba063477042a3854607640f383ab03a607e40f6834313f90a8e78382d108e209ac1a5819505ca466a003c2e7097600ec1cb89fd073e001c1f3847100bd001e25d83e7002610fc195800713fa05ac00980ab07fa071c52b83cd1439001e4fe816b007602ac0be856b053610041518a3b000e0cf48648179032a2872173cda9097603ec6d482930076004c21f8659043e0b147ac8ef105363e743ee81130bfa11a2119c0df02be08ca0aaca051e3e035401d80e6821b1ffc086877081cf0bec3108299092a3e7c72a820102aa474417383250642102c07391110d2227f41fb848509b2101c25983e2890b17bc15389ee890313a44028e3709fa04ac415821c85af3e4c16b447f9e7e1eb40d68f0508e111ee1a582b7026d0c3e1fe830e873f0ae41cf816888ef219c415447581aa0702239c27713fa01cc09a431189760c42238c6a30225118e1228208874308240b483a121c90fde38d8721065d0a1638c8e24834f05d417d862101ae0b3421a83f7064e38ec25084a5094e069c85e82848407004c0d641c59e3e080a0dbc56509b23ae487c85c30e7e1a0c0db81c488bf15ac1744429829a04d21d0ce831c65058e0b18605106e0e8217cc4290e324712164c17d05f101ee164807a88b305f41694453863a2764114444b96ae27f21ffc3ff0411110e4fe8ef50415110677a820887fb06341fe436d8e3e022c3908171067a05fe1b686708207040c0bf443383ce3ce4196442f90ce1162216c3870f122d22123c2470005030606a80c0884f06bc055838313262eca20fc8a3176510162228409095e1e44202441b9dea0fc20d2c60709f60aec0d240298d4600a220bcef504b50f8608289fc8253059c09440ad806a02b201cc2bb007102fe1f080be842f0aec10b4379a3320de21edc55d09c1054e35c815283cb3c140f2402985f600a2111c22320650da62b984cc836f0da41ed413d836e04f20a9c6b302a5104e53f824c8813111426880910c9e1022207c699035910268af84fa880b05a47f7884e861f0c3c19144039dea07c60be89fd03e2100625d83510db21b7c8d443fd832a08a21f9cee304150ac68a989fc847f01dc3df82b0823b09cc811400f85760cf4007823e8003000408e41fb800207ea1c9c00107250fc6000906c87df00042d24269800209a21f4c00121950f7600090c287a700045be43cf80022aca1e3c00115690f060008ab8877b000457643bb80022dca1dcc00116e90eae0008b6487470004691439d80022e0a1c5c00116f50e260008afe87030004581437d80022e1a1bdc00116fd0dce0008b7686df0004582436b80022b521b3c0011ae10d8e0008d88869700046c2434180022cb219fc00116e10cbe0008dea865b00046f34329800237ba191c0011a410c760008c12863700045fe4317800236ea183c0011b890c0e0008dc6860300046e542fd8002343a17bc00118e90bce0008b5c853f00045af4291800237b2143c001182909de0008de884db00046f8426b8002361a133c00119f109960008d2484bb000468f425b8002331a121c001185d08e60008cd8846b0004654422f80022baa114c00119ad08760008cda8417000466742098002) (ReplayFast.packedGroup 6 0x2ac1c18557038a09744fe81710e42001c76f80f705760cf406991bd09ea1fec2c380871069034e53689d3012e28fa01fc06b000e034c2298095007d034e035800701560e0c4fe813d02de02540aa84490566034a0aac721024207e40b78007008612e40aa84f51e3e05e415d833d04f6000c3cd87930fea38341e581db09c505568448006827b0cb4219802f02421e2438880770f7e11e46b68dfd09ea1804764800f026d002e0928007001613542418bf31e7e06bc1e3831d0382010c25c8d6d1bfa05b40a884f50a16382c1ba88351c1240441f4400b824a001c055800b035e0c740e081f705b627f41c18b631765002e09280071ffa13d4005813d09360c8c4f58b6304b904f601f83f1027a214400480551f1e082a09ec1f9041a08a201fc1e7065a08cc2b3400b807e002a047ca611449002e2f782a71dea27f4395800a807f001c7fe850b0a0612446fe84b9007e0cdc4cc80d5011e0292092d08b000d048e267855701621e247738586821b0ae4069c3930479022e4fe808b057205a2038c4451f9d002e1c9843f07ee2a22003c0d30016043400582f300e20a7c0aa8307000e00bc024824104b6059c2ae80df1e0a0c5c22381fe81a7034c005810c822321d4898410d86ce0366351830081a7001c00582fd024201c4024806b1e0a0c5c26583eb060e05b48ce825b1e3e0b045ab8301033e27f439589a1084a0aec7618e7d141901c6003800b00e20c0c069830701b20d9c18085d1021a451c12d410d8e3205d477a89fd0e5605c415c8423149e28e44d58d0b148d0366181810d106a0364180410d81563824120825b07ba226206cc849087a059c4fe81a704b5034e181809b08e20d9a04dcb0b09e2096c03cc24513f901c6003800b06060bf46a280950f120c1c3d18f4d04b60b24181836700f20c0202cc4d90bce159475c851d06220de40db400b80b2002c003807109b200cc024806b1e0a17ac06984fd015a076406c89a7102a1ffc40281ef1c121e6471b809b0416037c2ae8167164a36d42c380ff13fa0e6438a833903020b3c1fa409b81361c640e640d99e0a0eac27e85eb09b2111404880ab08f2043404d820b01be15740b3858707f2048c2778835107218040f783391c1a38243b88797008208848b1821501f2062c127811b009a0a0428f81110409026e0ec85770ae206ac0ba83af039a3bd418c89fd0e563d4c04d81710572108c78740ad83a211f44d387ff10163bb428884cb07b220243c288050f3200cc0248091088a055c7048e0d09fa167c70284e31c2614fc85d807b0fce15540cd819904ae049406f81670ca202b41aa821b1fa5034e78280d303a60eac0aa81e681a711f42f584d90066034c1a585f1026e3c1c168846b1c25034e2b285e91c0a16c2038c06b0b3e3c1403884fd01a6126c0ec81211c6a05b40118dae81a719cc23e806d134e099c3ff85f11c1a453476f40719e0a1364038819303cd01c626c859f0ce601b40c9825c80b30164005800701b20bec310824109fa136478285eb07a201c4069820b039a07bc2ae81670e32048a073cb25052a10d44fe40d989fa012478280d909360484771820b01ce07bc039844a821b3c1438c8dae81cf05b478284fd05960a340e685df1056039c41c84990f2e0fec13a800281cf1c642ef882b238a20d420c8e0d20020c7a06cc4d901a7132c23e89a70ffe202c131899e80f7138c70990451c7e42ea02cc2fb0c42002c2cf8007006611140248673012201641dd8f0503ce11f4036825d0482159c06f8071026e043471940718bd6035c26c82cb051a214c3318297064207a4252917505c501b623e84cb0066048489880710efe1df40c888011c1a202c22b84551c263bb44cf8603071d01661f5800a8047177c17c400b8016001c02c806d065a01ac01184fd01ae01ec0b989a7100a38dc069822907e2059c7e5835c81a7069c05b89fd00e605e203dc4fd07720dcc14e843b04520fc47cc832902ce0a3438c812302f101b601480590016001c310803300d601b41a0834b09fa018c38c8b2b1c4a20e423c80d9100613543128fd11c2e13a427d90b7083a18040b491af21a101b6019804900f60904069846d13fa10d406b806c81a711142b380df0abe196417082c10cca05747d5407b88fa1eb4267844503ce01ec073820a80f702dc0d3827f03dd0166005800700d601641dc8323065a048433384fd02da11e40b9813d04d60ca415382f880b302ac003806b0016016417d80db0bde0a9c069847908fa01ec26a86250d5611bc28881e304ba099427e871913ca3c6c4f741e3809216cc03c832e81a700cc388825d04ca13f414240598c4201ac069830f03fa11e423e81e3027a0164133413d89aa189485b846f17e610ec1ac88770bde04e432b86551e4e1bd409e864083fb00cc38881fd04b9034e31080d308f211f40f186ab053a144413387eb0695078e24d91b503cd034e019871104ce0974236844a801700a4005407b8936073403cc121032a351482881e28017002c310800700f209ac1a081d90976135403d85ed046e1ff423182b080f7012403580ab01b6099c82487890f463d347e880d3041101e603c87ad03f101e67cb82c90f5a126c10580df02be2a42005c00708fa188401984bb001609ac1a0871104ce060c7758169074211f471987ff1c1a060c2f684bb046e)) (q (ReplayFast.packedGroup 6 0x15c439b80670042011c032907306e207940c580af0f1a1edc3c788691fd6186428e818b0462033c39885bb0dee1a042a88b4105a20e4418f40cf8a3a134c52585c10362173470a408f8dda3fac0e9406f88ca00c202ac60d02ed00c677a89fd0d3218840b787210c9e002c2bb80ab011e04546fe8d6d0c0213d40188449058a04fa018c0550005003e15d8a6c80073f541608d6d0a1613d40cd8dfd008627f42688db901ee000c1388313001e0f047d18f35214d003e300802f024201bc3bf877d00ee1efc706800f1d6604bc0c58030800718246dc819b13fa15c400580d3005e048409880f90006037419e80cf025e3e8c79a83ad04460ab40ad82dd03721fdc732413189a21e4c70680b11d660b440c58ee50061034e6dc89fd109e0cf415d872b01a5045608a82c102620a34175817f851a18440cb8ef0826327f4390857702620c6c0cf8121067a0aec3958a0d227a29b2098c527026104560d6852706cd023e31089fd0c9e023c08a817f06ce01cc0b4417f823e0a6458b4115858a0a4c17581151de1023e31090911bfa35b40cd83410c0213d42858f35011e04fe0b48035011504f619e82bb02fd04a6020836f160211f424d873703ca008403281bf04a61a6412682cb04cd049625c80430549047e24a803b058203540e440ef94d60ab453e8315076a2a02073d19d041102b61d1828713b208e2018c0251f45004e21783a8800b00c40738013035a00142f580ef023e08242fc817503b202b42508eea823f013432784d1000a1114048855d0fc61f7c401883509fa059c8e384e881df013401880e7000a004c0d6803308a205a41f780ef0412157408dc4fd081103be0b4864f09fa3bd404540e7809a039c00585eb023e07ca073c55d009a134400280310c4217ac04884fd006e059c03489fd164a11e414180e7086e10c407784d317e61f1a077c4fd088a36bc38e8587106a193c3ef40e7800a17ac27e803702ce037c2ae80d7009a11140738211023603e43ce84ae81cf00142ae804d088a062c077889880d3059c06f80d7030210d410782130316046c3d0404d800a00c431085eb00160d8c06b804d040e01a408f80e70471047e06b81ab02ea38bc102841104a901a623c847d05060a1a026c00b00620d8c00285f90472059c06f84fd0aba292c14380330aee1ce400b8e8b13fa1c8423983f909de012e1658274806300142f5800b01560bec02684d30a3a17e4025804900661a641c5837b047213f40b38739091200840328feb0c4600c4274860109f604d417582c504a641040da8e94809701342fc82fb00260014222800b0b3e0a1c0fe84d10096193c1c3404b8f12002c17d8013050e01342cf85f903fa0014025847903ba1cda026c2fb00260014005813d006601240e8859f009a2d541e98207099611f44d387ff101238347048785016201ec88d82d11b6a04d41629142809b3fbc3c48801134e11f40ff404b934e201471b87990ffe382401b84fd164a04a2018c0df0ffe20147068e090f32458c07c818b02360132002c1e904423f748ca859f000a00c434c862100960762018c59f024a001402184b9015611940348031025e05a409f90090aba096411a40318c9e010c25c80ab0062123c6fe845d0c0213d4028808b93fa022c3908171067a19c442f87970f821582002c04309720124005819106c6132c8ca848f026a37f415b82730c0204144fe872102e2047c19e8789000a02c418287c2844307a4092800b050e3f74207421b86ce1a64003420582ea419c16a4177857a087c2fb83ad096d05660bb88251d9e0e941618e7b04c20da42598f3502b20d1c1e241ff8d3a07320fecbb3149608a20fcc20905a23b3c0b441f38d2a08720f4d0e1000d078e34a826483b71a6410441c585ba186a0dbc695065d069e1c586990c41066e2818db6833311c41b14193909209b20c8c20705220e2c0254007800e09e2012c6af0d6e0eb40124173888a12ba0abc69503610556009828682a7103c1434151823227f209ec699050d049e0668e20824b004c19b828880ff0afc33d400b824e01fc0038043001617ac009812501563c1484580690be60eec1de81d30bca037c0b3855d03160cc203fc127000e12e4021800b00260494055848f2116117427a810513fa0fdc03f813d07e209a42c38471106a09ac00087d6827b0cb412281c0824f001c7ee800a80f3159c19681c100863a2c03c4125800e049c005813d024a001c7d481750972004c05580511dd627f407b872b0e4205c451f8471067a05a209ec00b051e001a092c00700163ea41478471069501fe10486a30439002e0058007024a002c003807f1e0a074c1d585f280ff054403f8007008604f20a8c00b024e001a09ec0550996054409e919d045d05468ce83bc827b001c2b1800a824b0dbc58085f280ff002c003807f07760cfc2f940878ff646f203fc00b09b201fc003403f9d022662005c125000e002c01f80870646097409e914713d504f625c804302a2120c6b6850b09aa2fcc5808375202237f2043c00700d6021c22983490f121e8c04a80fa810f001c01f84831ada142c25c806b01560e0c4fe8087012a05bc1dc872103e6054c07b81790ff60aec19e80d2810f001c2418d6d09ea0cfc196812102d607cc6a281fb048d00fe01f849b064609740438b6313d5021e12e800700d6) (ReplayFast.packedGroup 6 0xfc400082fb007a13442bb83e91766068c1e7841f05821e9c70481411086004c2e4878d0f661cd40c48b491a8607841d8842700a60dfc215401380620c6a001c00105823bd44fe80250006013402a805b063600dc27e8073109e010410f828d049a180400981b080b7000401d80d5007a1254033405580020bec310803d09a2024402a80c1006a0a7c08f403580e600d40bc4055863600d418e404d9dea27f4012800300020b040b78095009a0c0c039812102f20104028c21f00f901360128ef5000600f40268479091238d489883b7062d013601e8001058227f40058065015e010410f828d02fe0932001cef5000236e484889fd004a05bc01e864f0e42033c24780031ada37f418e817909ea1804090813c80073bd44fe872100024244012816f05f6188401e8577091e01bc03281f70092000a012cef513fa000417d862100160dbc01282fd0972010c026857105823f54092849b1b724024247859701ee3b7c35b83ad0612088c19e82bb0c5a392c0778a650b7a119c533404d9dea27f4000802505fa1c841918043097205c41b782fb0c420b0484881af009240242478597075a35b415684f505a2048a012cef513fa00f42688091004a0c8c01ac557088a193c056402589fa3bd44fe81710002085c76f802500b606ba012c03d09a200943ff88091c1a1e1401a859f006e0e241c0813b1d6601ec0c581e5093500d627e8ef513fa00944028e37225217343ff8049007a193c22284d108fa0e6c24d402589fa3bd44fe8171042e3b7c01e84e9004a269a018c0950605009623c860102510026004800d09a20154004c55d0c9e134421684af00121eac7b1400180e200941138001009a27f401e80ab006a193c03983670062036c2488ffd1bfa13d4300808a8063009402689fd00e60d9c01e864f0002099c1a086210aee391c0c480cf04d604940ec848f00610096000803d09a201c4133864f004a01441044025804a01344fe800100e200f43278267019e09ac52581d9092a00c2067d10d054220d2012c04d13fa00040388721007a193c0b4826709a2002c2bb80ab01b601441048041058a087c7ed80a501a2023a000c04d13fa00f426880ab0c9e1c840388203000a05c4024826b000205d40678e0d10260092067c26b02e220d47ff8112804b0d04310803d09a215dc0488e0d0dfe02c422288d705a200940438366815b42cc29040018aae082400080e11f7e1114223883506ce0764226858680e31a6401e404d807a1a64026405580223f92028c2e5001a4672026c03d09a2013402a817b03020824028826680ab05a401e84d10122364c1b3864f088a01541338005040609ac02480710e921e440fc80b080ab05a46c98367088a00f432784d105ca1102026cef5009a06b402f803d09a20824028c55d01be3d8c3d584af001a039a026c06b044e00f40558ef500a208241b3855d09fa101201ec00b00aa0a4401e804d047215dc77a80cf074602b41b18473012a001c8488286819f002c01e804d04723bd402a857703323f74239827880ab002c0268055047100f6005804d047200f402a829080fb0a34124824d0672180429a403d8016013411c803d00fa02dc0b683a280fb002c026823906f60e2c0558363015a0e8c0ac8268807b033c03e800b009a08e43318b51016e05ec13c83a313fa11b404a8479007a0a1a067c00b00fa035c06a83a3012a0a1a03ec00b009a08e41bd838b0aee02ac1b180ad074605d40ac82c5043e3bac4fe84a70e420ae47ac9041147201f477840ad8016013411c81ed04bd0136005804d052202b416891b2815b002c06f8167009a0a4442087a70f1a133c069855d0122070c080849e809b002c2ae804d0746033c00583a3031a15747bc87a50f2e04ec14380ad1fe209e2069c00b01be059c09a80d30522210470488350325034e005855d027601341d1818d1ef21e944018b53000e02b4067ca4b041a081a02ac00b000a0e8c2bb8ef513fa05bc02a8135019e034c27a8217091e001a069c00b08e646f40034055801600141d18ef513fa05bc2bb8055021a0d8a02ac0d31b6e002c00283a31dea27f40b7872106f60e2c2bb80dd05d63bc430083390dba39b402a8f3504f217dc27e85350e5a2a1452681d70292297a06ec00b07160dec10f82c520e6034c6db8041000a0e8c2b8828b04fa0a1c0dc80e5021212fc8c68207075a149c00384b914e5034e005800507460374069833904590376005800501560e8c10f82c50082034c19c8ef12082129c54340d3843e0b1477a80410826180427a89fd02de1c84069836308420ae443083ca81a7087c1628ef50082104c30086db13fa05bc1bd838b00aa09e429a80c102420a1a02ac4b903363cd402a40cf801600141d18ef513fa1c842bb8135057611cc19e80071bfa35b407b860109ea033c160872b14d9033e09a89fd067a00d415d816f0e420d8c0458421093a0f2c807858680cf001403385771dea0b044fe80a10e42033c146808e819f3bd44fe8fd5000a019c06781e5015d033e16080a5094e028477a89fd1faa00140338149055e008439b80af815e01cc01881ee815f00c418b408f9dea148c1758ef102921b748308e6d0e5a265c4ee81d71371019e77a82c11faa27f417e80731dbe0a341758ef10dba39b4193406580de023c1608ef513fa1a64310864f09a2))) (q (q (ReplayFast.packedGroup 6 0x59406f812109ce006c3c480770f460d3c1d982d6801f003c009800d21160c5c2f38f97140a126c0fb801f13fa46c477a84f507e5007e090800d0976001c327842502d6006c105817d003e2c540f7401b831a3d7c2734013801a179c25d800b09a614741a9808100061642007c00d07ae0d0411281d8800f002c1b18007001a0024005862105220dec1124007801a002c8458207000e002c25d800f143e0a1a007c00b001201b40074011a11609e2007cf9707450036005800104ee00040db40098b3e002c000800f001a09dc12e8009060e004477a856701f627643d381c10f1a00fc17a834a802300040068009060e46544fe8001001a0024183813701ee07ec15d8001001a0024183800f04ba065400582770b3e02ac34c834b1faa4244160847514aa04845a28e27141500260058001001a09dc327800f04ba133c2228fc10ace002401d8041038204dc303801080130034000800b04ee193c267800f04ba11147e08567032a0eec19f859f01220024253801b0696004c0ae809902f6027c013821f1eb23ee4839900b0292052c16889bb0056296402387890fc216ac2d089b3136a1b8c299811702420704297827d0119009e4fe8001026e07ec30382bb02c1004e000800d001e097400582770c9e133c2228fc10ace006c1a58027026e181c00980a108ea0046008825e804f0004006800f04ba002c13b864f099e11147e0856700360d2c0ca8a21038235143c687b71dea27f41f6832e803700040024009801a002405480138016000413b869905820d2a004c00d0002002c13b864f099e003c12e84451f82159c0bd89fd0d320d2c00481370c0e004450f81c080130004006800f04ba002c13b864f099e11147e0856702f627f434c834b02ba041c00481c0801b004c25d800f0016006c00683a30c9e0e5c4fe804b02fa03d434c805e801b006c01d91530036167c005800d140a066200ec0390269003600d8013088a003c267864f1f82003434c8a05097608248db8168801b28140ed89fd0576089c8908401072610fc006401b8026111425d800f099e002c013801d050e06bc3278fc1176605f458a801b109d0076007800b003a0e8c0908d450f121e343d188010f6e3d3411c802904bd00760248013088a12ec007859f0016193c01a82650e6600744fe804b0e3605f458a8edf08020cf415d81a509ea0b048d58e7314dd007632787490039012e22284cf0b3e0c3c4f5837701c1007e0d0801f007b13d438a81a4806b193c0098445099e04846a28fc10f121e3440087b7005227f434a8ef5043900a60ca801302d60f540ef85cd097608740be81a1162a13d427d8144804f12ec007800b0156036c013886d0146061c4fe802908c6091434c82388053002c0a940278016054c020800f002600dc0058049004e0d8c1d18135024204746a240278092004c222864f0e92076c020800f0156036c2cf80c3168a389c34c826702d2048420140138026422c10d40138026422c502831a802700bc25d800f00261c446a284790f12141c3d18f4d04b605f458a819f00370b0477a89fd08020f92009d08b05f9003e00d80270052003c0098e490135003e00d802700520124007800b088a00d41b18eef041100d67cb802680533e2c7cb81ac804f006c00784cf001600041a582770ace193c0ce80290382009c02e89fd03ce059422380e08053000400d834b001e167c035802900f20c1a014c02f0092003c000856701be157c0ce800b04ee193c00d834b099e024422280e1095e0b040ae87ab0ef238ec0a38215094e3c4a007c59f001e00a4018400f8b3e002c0008b0b016e09dc19781370e6600d400786af05823bd43a089fd0e560aec53d403596160fdc12f400f800204dc1608ef513fa1cac1a881fb001d00c6031800b004b1a541b1401b8b3e00a2009c00106ce422c1a54011857604846a2823f0f1100360b5833d1476025c531400989be0cba002c00b0d3209da001c56f0e120ba2000c03d0122193c004800d0002000c00281790dfe13f441a8b2b02890016001801113fa106c000811b0079000e00280028023000c0028001001a00f426880910069000601e80010006035c7ea90e0801b00040ea80028013000400180d7015611147ee8005001201040d482cb016e214c4fe825b094e1c841ee85f7203e087c728840d039e23aa004c445007a134400080031fba00141818011001a02ac00482cd03023a2c71d801b094e3bd412d816707ba21043d3878d016a0aaa004c00100063f74222819f13fa0aec390833d058224547e189028007000417d8621002600241b7802505fa000c22381250935000e00480010aee000c01282fd133206bc0178049007a193c4f580df0aba13440488387095e1f8c3ba87890f5608540588db505820b62012c03d0012193c00189eb01be059c2ae800109a20244222803709fa12bc3ef84090f3a1ffc76f80ff009613a2004c03d0012000c0f9803c8027000c18783f1007a134400989eb11321e9c3d5878d004a3acc0d740258006000401e8577133205cc17e401380060c3c1f88001007a15dc009822911321e9c3d5878d09ce0c744cc81730605004e001830f07e200042bb801313322a0c0c480d500760b3405284a70ba607d411181c5004a1fc422786070469009617d8621053e41fc1004013812a174c001816d061e) (ReplayFast.packedGroup 6 0x5e009802a8007000c01a80010036011c00b85f30095005e07680030056006c0238017003227f42288f05006211f402780330e4213642f5800b02e22c9424b8049070a3ac200cc0031dea012400b8167020a002c076802b009600cc2ae801b008e3c1401480310e32404c7f140178006001400d83eb008d00563518026800700742ac85eb00321bac00a81b309b6460400b86b70ade000c39e9175025a20ec1ad862d08b5005e2ac801908221bac00a87431b62105400b80212106402200ec01d1c3600b41b3401d85f600b406c40198ab2386c00c802500c500662ac85eb0d3206cc05e856f04aa179470d80150032005c016900904f100562ac81a68023184c0228aaa8013422c004400f8096181c00580730aba04ac0b389fd007e00441fd4009801200fa006c00f13fa003400980c915760464029400d830a00ac00789fd024e0032007c015001e0074015802d003f422c029400f801e00560098015003b003400980c9001a0ec400980570a2600740e8803b008206f401b801f00a612444eb8ff91c7a3cac31d853b017e044c7c081bb0e8e042a01bc037002501060098189006f2aec8c88052802b3a0402d4009801205ac0af89fd1dea0122004c053001200140208227002600ac090801502fa3bd44fe81f108020cf48d38139072228ec2128028802b014c00480050082004c0158121006e012400a87a51c121e5c3d9918f04de13d44fe91b1007a063c0ef85d9005100560208f4d007a00544fe8607006e004c01591b109ea020c8c740159e9a00f406f8093002600ac0908037088a09bc3cc8805039600c423e804f08ae00541158074808300e4009802b024200dc222805909ea36a4020805113fa01241bb809301be01343ec81cb0e2a00c423e804f0a7e1dfc03b87ef10021dcc1a782150672019c03283990a463bc41628f010626036a032c03707920acc03240678672010401b8421004e0b2c032d02704a1013602480df13fa0ddc009802b024200f40e38f4d031e1e9470487970f660d3c0a784210786009c165804d1405016601c805d006e004c01580510092463c87e8799007a201402c845500bf11f4018405d8036011a028c04100260a6c43682cb01b50026029800900b615dc009800d024205b477a89fd00e600e402082c5014a014406d405b9576014a011c053157615dc009800d024200d402984fd02da0a74013802300510026004805315760122004c0530aee002400f800c801315742bb800900a601ac019805b00ba04847f882b50f261e642ef8e09100a22647a0818b0732017c03282df005101960168a270a462d4c01c405f957600c202ec4fd00a5016e23e8d6a80ab174c7a6818f01f9014e02580d90a260d9a026c041043e04243af8139072a3bfa000c00106d5012e00082f68093000412140478002043a01fc00101e500f600080e88073000446e4035800202ca018c001014d00ae000809c8053000404440278002021200fcabb002500760098abb1ffa00740098513110d00767c080138002004c04286a30111006e00086950111004e000801b11ba004c4fe80d5003a2814063401d800201cc7ea82f68027000400d88dd0076004c16680f121ba03ac17b80c70432090a00dc00101aa00ec1458b510286288416582f7018e057400d847913fe038a00dc001144205740a180c701aa2d4417b82cb0026006c0bd800b0486269c01b812b100a1804125401b8002050c06389fd0e42288406a828b002607440478188802700047cf80f2801b000404e800d15760c6a008c5cd00d10036000809d0a26004c00881c1001a0c740d680010aae02740658ef5035e27f417f85d30e421c941ef84210d320ae40c5883d04760a1a009c00100220704006831d013a2ecc00981ad019606bc0c781630225004e00080cd013900460a884b900020ec404e8513018a054a007c0010a260272006c001013a00342898152801b0f1c1e085f28017000427e82f6801305b40af8566800f0d2c0008513018d00160638001800e000400280070d32002c006800f001227f41cb8286801b0034007c00b00210036005800d00120a1c5258207000e0bec0aa83a308420f4c5aa80ab001e05f411c8a8b0f12053403b87bf0fde0072007c00b001a0024143800705f605541d1816b08420ae42b285e7097602ac69f85950e2a13d421480bb09f50026006800b06f60e2c25d80070012089410385f100da04d488783a2801b002400582910d32001e004800f04d6003c00384d1001a002400580ab004e0c747cb82c106460484009818702063ef40e3830f04520ca40af801b06ca1d6c5114013801e002400f8179001a0c8c4fe801302d60aec19e817d080228b200fc00d008236a414d89fd0027003c003800906460c7400f8228801f00c40068007001e050c1658da9211600a4009815680530034003800f00823e440f1400f800e28c40158027001e0034003802913fa46c427884f503c600d418d8ee3082d00d623284fb0ffe383440586951b5e3a62014c02b001a001c3278029006a078c25d81830bd200f47484035801a3e5c17e402ba1160032014c027001e003400380290d2a422c180402988ca1a546d785050361009e502800c80270034020829b13fa003c2b285e70976001c017801f04b611f47e6811109ea12b480f87d8801f004c00781cc803f)) (q (ReplayFast.packedGroup 4 0x13d41638005011500b6002836c80030184000402b800a044a014d1810001009e55d8000804b02e4000402389ba0002010c00506cd00760028362803700141a04019800a09aa00bc00504cd005600282088027001421c400f800a0762005c00502d1002626d8000800b144c000c00b0002001425d8008801700a400a80011f2e0012000c029002e00bc00a800b0092000401f805d1e3e3f7400780388017002c0258001007e0a3c01384b90026004401c4013800200fc001803d071a0f82005c001007e000c01e84510026201471b800b1655004e00b803308a2017401a8b53007213a4300800b134e3f8c23c8031110246bc0f540018002177c0e8801300ba1c6400b80190072006c02483830096008c02f907a80330064000805d056e009c5ab807f00920e641d386048033007400c8038803b005c090816d0002177c0e88013059e006c024838302f6002c4fc8a350a7628ca00dc017024200bc2ef83db056a11840254019802e0484017816d0002177c0e880130e3200641c18049226e0ad200cc04b001604ca000c001002615dc39581d1004e036c21f8f70800327f4212816f002601742bb872b03a21c6400b812100320004718833d00720b2c5068e7d14e900060b7805d006a00043fa883d1056212400585f30079006615d8f1f0071) (q (ReplayFast.packedGroup 3 0x12e4002837d073a402200bc0070055003e00b8007001d005e0038264802b12e4021800520110046005833f2011003e001802a8017009c00f4009804e014a003c6a30001001600483088003009c000801d000a005c00186950055000601080050002005a002c021000a001c00d86210be5001e00c800d2116001c02a80150036188425c804300464024781857505d1001601080050972422c247801d000e0034090802f0022002c6b684f5005a0054049855d21fa412c00c879300521324007402d803a193c8458007001a04846fe817b0c0200b2002c0212116123c00e864f000e003401791951bfa35b42e4800b0c02) (ReplayFast.packedGroup 2 0x16003400a89fd001e005c001800909720014021800700221c840b580010572021c761900906ae0d840094015801204641638019000e005200cc333066a290401282a8800f001c1be4015802e0054004400d8016001c00c800f000210844fe800d1dea0cbc10e80550651006600380090086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31709 : (runProg 6 (evenMask 217) (s31709,get4 s31709 0) p31709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h54 h56 h70 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s31709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,Z4920,Z820,Z820⟩,⟨(R u27 Z1570 27),Z6843,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2541⟩,⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R u116 Z1019 116),Z5603,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1831,Z7139,Z1831,Z1831⟩,Z2832⟩,⟨⟨(R u10 Z485 10),Z4308,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1206,(R Z6318 u104 104),Z1206,Z1206⟩,⟨(R u108 Z2144 108),(R Z7433 u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u70 Z711 70),Z4688,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u27 Z1401 27),(R (R Z6625 u104 104) u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),Z7658,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z866 65),Z5066,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1620,(R Z6877 u128 128),Z1620,Z1620⟩,(R u116 Z2621 116)⟩,⟨⟨(R u70 (R Z294 u69 69) 70),(R Z4020 u8 8),(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u85 Z1072 85),Z5972,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1889 101),(R Z7306 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 (R u54 Z2873 54) 56)⟩,⟨⟨(R u10 Z576 10),Z4412,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1250 u120 120),Z6380,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2205 108),(R Z7463 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u54 Z3178 54)⟩,⟨⟨Z742,(R Z4758 u8 8),Z742,Z742⟩,⟨(R u85 Z1475 85),Z6742,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2385,(R Z7696 u128 128),Z2385,Z2385⟩,Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3750,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z5136,Z909,Z909⟩,⟨(R Z1657 u128 128),Z7076,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R u116 Z2694 116) u120 120)⟩,⟨⟨(R Z348 u69 69),Z4112,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R u70 Z1124 70) 85),Z6021,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u37 Z1960 37),(R Z7345 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z640,Z4516,Z640,Z640⟩,⟨Z1329,Z6494,Z1329,Z1329⟩,⟨(R u108 Z2266 108),Z7512,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z768,(R Z4800 u8 8),Z768,Z768⟩,⟨Z1509,Z6782,Z1509,Z1509⟩,⟨Z2429,Z7739,Z2429,Z2429⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z967 91),Z5431,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,Z7113,Z1762,Z1762⟩,(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4212,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1178 85),Z6253,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7387 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z674,Z4584,Z674,Z674⟩,⟨(R u91 Z1383 91),Z6546,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2294 37),Z7555,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3277⟩,⟨⟨(R Z801 u8 8),(R Z4866 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,Z6819,Z1540,Z1540⟩,⟨Z2455,(R Z7786 u128 128),Z2455,Z2455⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z824,Z4927,Z824,Z824⟩,⟨(R u91 Z1585 91),Z6850,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2570 116)⟩,⟨⟨Z190,Z3886,Z190,Z190⟩,⟨Z1026,Z5736,Z1026,Z1026⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7146 u104 104),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u91 Z541 91),Z4328,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u56 Z1214 56),Z6332,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2155 108),Z7442,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z720 u74 74),Z4724,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1422 91),Z6656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2355 u38 38),(R Z7665 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z885,Z5081,Z885,Z885⟩,⟨Z1626,Z7057,Z1626,Z1626⟩,(R u116 Z2630 116)⟩,⟨⟨(R u70 (R Z298 u69 69) 70),(R Z4032 u8 8),(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5986,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R Z7312 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z590 u44 44),Z4432,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6456,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2251 108),Z7477,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z752,(R Z4765 u8 8),Z752,Z752⟩,⟨(R u85 Z1487 85),Z6765,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2392,(R Z7704 u128 128),Z2392,Z2392⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z930,Z5154,Z930,Z930⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7083,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R u116 Z2698 116) u120 120)⟩,⟨⟨(R u70 Z380 70),Z4140,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1132,(R Z6027 u128 128),Z1132,Z1132⟩,⟨(R u37 Z1970 37),Z7357,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z647,Z4532,Z647,Z647⟩,⟨(R Z1354 u74 74),(R Z6503 u104 104),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2270 108),Z7525,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3263⟩,⟨⟨Z773,(R Z4815 u8 8),Z773,Z773⟩,⟨Z1524,Z6787,Z1524,Z1524⟩,⟨Z2433,(R Z7746 u104 104),Z2433,Z2433⟩,Z3508⟩⟩,⟨⟨⟨Z139,Z3824,Z139,Z139⟩,⟨(R u91 Z979 91),Z5437,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1786,Z7119,Z1786,Z1786⟩,(R u56 (R u54 Z2764 54) 56)⟩,⟨⟨(R Z455 u74 74),Z4228,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1184,Z6260,Z1184,Z1184⟩,⟨Z2086,Z7402,Z2086,Z2086⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z681,Z4612,Z681,Z681⟩,⟨(R u91 Z1388 91),Z6578,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R Z7635 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u56 Z3281 56)⟩,⟨⟨Z805,(R Z4876 u8 8),Z805,Z805⟩,⟨Z1544,Z6824,Z1544,Z1544⟩,⟨Z2465,(R Z7806 u104 104),Z2465,Z2465⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z828,Z4981,Z828,Z828⟩,⟨(R u91 Z1592 91),(R Z6857 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2582 116)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3988 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1030 116),Z5752,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1859 108),Z7158,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u91 Z554 91),Z4348,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1232,Z6362,Z1232,Z1232⟩,⟨Z2170,Z7448,Z2170,Z2170⟩,(R u121 Z3150 121)⟩,⟨⟨Z729,(R Z4736 u8 8),Z729,Z729⟩,⟨(R u91 Z1426 91),Z6732,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,(R Z7677 u128 128),Z2374,Z2374⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,Z5092,Z894,Z894⟩,⟨Z1640,Z7062,Z1640,Z1640⟩,(R u116 Z2677 116)⟩,⟨⟨(R Z323 u8 8),Z4052,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5996,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z7334,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z608,Z4460,Z608,Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6472,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2255 108),(R Z7488 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3211⟩,⟨⟨Z758,(R Z4774 u8 8),Z758,Z758⟩,⟨Z1500,Z6770,Z1500,Z1500⟩,⟨Z2403,(R (R Z7711 u104 104) u128 128),Z2403,Z2403⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3784,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,Z5180,Z934,Z934⟩,⟨Z1712,(R Z7087 u104 104),Z1712,Z1712⟩,(R u54 (R u37 Z2706 37) 54)⟩,⟨⟨Z387,Z4160,Z387,Z387⟩,⟨Z1148,Z6136,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z7364,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z660,Z4552,Z660,Z660⟩,⟨(R Z1358 u74 74),(R Z6529 u128 128),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2274 108),(R Z7531 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u56 Z3269 56)⟩,⟨⟨Z777,(R Z4828 u8 8),Z777,Z777⟩,⟨Z1529,Z6794,Z1529,Z1529⟩,⟨Z2438,(R Z7762 u128 128),Z2438,Z2438⟩,Z3539⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3840,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z989,Z5443,Z989,Z989⟩,⟨Z1813,(R Z7127 u128 128),Z1813,Z1813⟩,(R u54 (R Z2778 u38 38) 54)⟩,⟨⟨(R u10 Z472 10),Z4256,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1189 85),Z6272,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2106 121),Z7409,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3052⟩,⟨⟨(R u10 Z690 10),Z4644,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1393 91),(R Z6606 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R Z7644 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3317⟩,⟨⟨Z811,(R Z4888 u8 8),Z811,Z811⟩,⟨Z1549,Z6830,Z1549,Z1549⟩,⟨(R u57 Z2490 57),(R (R Z7817 u104 104) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z840 1),Z5058,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1606,Z6869,Z1606,Z1606⟩,Z2594⟩,⟨⟨(R u70 Z288 70),(R Z4007 u8 8),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u116 Z1034 116),Z5965,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1879 37),(R Z7166 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨Z560,Z4384,Z560,Z560⟩,⟨Z1241,(R Z6370 u104 104),Z1241,Z1241⟩,⟨(R u108 Z2197 108),Z7456,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u54 Z3172 54)⟩,⟨⟨Z735,(R Z4751 u8 8),Z735,Z735⟩,⟨Z1447,Z6737,Z1447,Z1447⟩,⟨Z2379,Z7688,Z2379,Z2379⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z5100,Z904,Z904⟩,⟨Z1653,Z7070,Z1653,Z1653⟩,(R u116 Z2687 116)⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,⟨(R u54 Z1110 54),(R Z6000 u104 104),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7341,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z612 u74 74),Z4476,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1307,(R Z6489 u128 128),Z1307,Z1307⟩,⟨(R u108 Z2261 108),Z7506,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3251⟩,⟨⟨Z763,(R Z4782 u8 8),Z763,Z763⟩,⟨Z1504,Z6777,Z1504,Z1504⟩,⟨Z2414,(R Z7732 u128 128),Z2414,Z2414⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z5212,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1737 u38 38),(R Z7094 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z396,Z4184,Z396,Z396⟩,⟨(R Z1170 u21 21),Z6162,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1998 101),(R Z7375 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z669 u69 69),Z4564,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),Z6534,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),(R Z7541 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u56 Z3273 56)⟩,⟨⟨Z784,(R Z4847 u8 8),Z784,Z784⟩,⟨Z1536,Z6800,Z1536,Z1536⟩,⟨Z2445,(R Z7774 u104 104),Z2445,Z2445⟩,Z3564⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3859,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1013 u52 52),Z5471,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1818,Z7132,Z1818,Z1818⟩,(R u56 Z2813 56)⟩,⟨⟨(R u10 Z481 10),Z4280,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1199,(R Z6290 u128 128),Z1199,Z1199⟩,⟨(R u10 Z2126 10),(R Z7426 u104 104),(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3105⟩,⟨⟨Z701,Z4664,Z701,Z701⟩,⟨(R u27 Z1397 27),(R Z6621 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R Z7651 u128 128),Z2341,Z2341⟩,Z3327⟩,⟨⟨Z816,Z4906,Z816,Z816⟩,⟨(R u27 Z1554 27),(R Z6838 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2516 121),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z821,Z4922,Z821,Z821⟩,⟨(R u27 Z1571 27),Z6846,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u54 Z2547 54)⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,⟨Z1021,Z5710,Z1021,Z1021⟩,⟨(R u108 Z1846 108),Z7140,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2843⟩,⟨⟨(R u27 Z518 27),Z4319,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u56 Z1208 56),(R Z6319 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 Z2145 108),Z7434,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u70 Z712 70),Z4692,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u27 Z1402 27),(R (R Z6626 u104 104) u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),(R Z7659 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5072,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1621,(R Z6883 u128 128),Z1621,Z1621⟩,(R u116 Z2623 116)⟩,⟨⟨(R u70 (R Z295 u69 69) 70),(R Z4021 u8 8),(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨(R u85 Z1073 85),Z5974,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1890 101),Z7308,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u56 (R u54 Z2874 54) 56)⟩,⟨⟨(R u10 Z577 10),Z4416,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R Z1251 u120 120),Z6383,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2214,(R Z7466 u104 104),Z2214,Z2214⟩,Z3194⟩,⟨⟨Z747,(R Z4759 u8 8),Z747,Z747⟩,⟨Z1476,Z6743,Z1476,Z1476⟩,⟨Z2388,(R Z7697 u104 104),Z2388,Z2388⟩,Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3752,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z920,Z5138,Z920,Z920⟩,⟨(R Z1658 u128 128),Z7077,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R (R u116 Z2695 116) u120 120)⟩,⟨⟨(R Z349 u69 69),Z4116,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1126 85),Z6023,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1961 37),(R Z7352 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2946⟩,⟨⟨Z642,Z4520,Z642,Z642⟩,⟨Z1344,Z6498,Z1344,Z1344⟩,⟨(R u108 Z2267 108),(R Z7514 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z770,(R Z4802 u8 8),Z770,Z770⟩,⟨Z1511,Z6783,Z1511,Z1511⟩,⟨Z2430,(R Z7740 u128 128),Z2430,Z2430⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z5432,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1763,Z7116,Z1763,Z1763⟩,(R u54 Z2758 54)⟩,⟨⟨(R u1 Z417 1),Z4216,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1181,Z6254,Z1181,Z1181⟩,⟨Z2064,Z7390,Z2064,Z2064⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z675,Z4588,Z675,Z675⟩,⟨(R u91 Z1384 91),Z6550,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2296 37),(R Z7556 u128 128),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u56 Z3278 56)⟩,⟨⟨(R Z802 u8 8),(R Z4867 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1541,Z6820,Z1541,Z1541⟩,⟨(R Z2458 u44 44),Z7789,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z825,Z4953,Z825,Z825⟩,⟨(R u91 Z1586 91),Z6851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2571 116)⟩,⟨⟨Z191,(R Z3976 u8 8),Z191,Z191⟩,⟨Z1027,Z5737,Z1027,Z1027⟩,⟨(R u108 Z1853 108),(R Z7147 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2854 u120 120)⟩,⟨⟨(R u91 Z544 91),Z4332,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1219 56),Z6342,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2157 108),(R Z7443 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z724,Z4728,Z724,Z724⟩,⟨(R u91 Z1423 91),(R Z6672 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,(R (R Z7666 u104 104) u128 128),Z2367,Z2367⟩,Z3385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z887,Z5086,Z887,Z887⟩,⟨Z1628,Z7058,Z1628,Z1628⟩,Z2639⟩,⟨⟨Z300,(R Z4040 u8 8),Z300,Z300⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5990,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z7314,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z596,Z4436,Z596,Z596⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6462 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2252 108),(R Z7478 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z754,(R Z4766 u8 8),Z754,Z754⟩,⟨Z1489,Z6767,Z1489,Z1489⟩,⟨Z2394,(R Z7706 u104 104),Z2394,Z2394⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z931,Z5156,Z931,Z931⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7084,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R u116 Z2699 116) u120 120)⟩,⟨⟨(R u70 Z381 70),Z4148,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u70 Z1133 70),Z6108,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u37 Z1971 37),Z7360,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z650,Z4536,Z650,Z650⟩,⟨Z1355,(R Z6504 u104 104),Z1355,Z1355⟩,⟨(R u108 Z2271 108),Z7526,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u56 Z3266 56)⟩,⟨⟨Z774,(R Z4816 u8 8),Z774,Z774⟩,⟨Z1526,Z6788,Z1526,Z1526⟩,⟨Z2434,(R (R Z7747 u104 104) u128 128),Z2434,Z2434⟩,Z3510⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u91 Z980 91),Z5438,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1787,(R Z7120 u104 104),Z1787,Z1787⟩,(R u56 (R u54 Z2766 54) 56)⟩,⟨⟨(R u10 Z460 10),Z4247,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u85 Z1186 85),(R Z6262 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2093 121),(R Z7403 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z683 10),Z4616,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1389 91),Z6580,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z7641,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u56 Z3282 56)⟩,⟨⟨Z806,(R Z4882 u8 8),Z806,Z806⟩,⟨Z1545,Z6827,Z1545,Z1545⟩,⟨(R u108 Z2468 108),(R (R Z7807 u104 104) u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z829,Z4990,Z829,Z829⟩,⟨(R u91 Z1596 91),(R Z6858 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2583 116)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3992 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1031 116),Z5851,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1860 116),Z7161,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2858⟩,⟨⟨(R u91 Z555 91),Z4360,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1233,Z6364,Z1233,Z1233⟩,⟨Z2181,Z7451,Z2181,Z2181⟩,Z3155⟩,⟨⟨Z732,(R Z4738 u8 8),Z732,Z732⟩,⟨(R u91 Z1427 91),Z6733,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,Z7680,Z2376,Z2376⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z896,Z5093,Z896,Z896⟩,⟨Z1643,Z7066,Z1643,Z1643⟩,(R u116 Z2681 116)⟩,⟨⟨(R Z324 u8 8),Z4072,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1095,(R Z5997 u104 104),Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z7335 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u108 Z609 108),Z4464,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6476,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2256 108),Z7502,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3219⟩,⟨⟨Z759,(R Z4776 u8 8),Z759,Z759⟩,⟨Z1501,(R Z6771 u104 104),Z1501,Z1501⟩,⟨Z2404,Z7721,Z2404,Z2404⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3787,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z935,Z5190,Z935,Z935⟩,⟨Z1726,Z7089,Z1726,Z1726⟩,(R u54 (R u37 Z2708 37) 54)⟩,⟨⟨(R u70 Z390 70),Z4164,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1154,(R Z6138 u104 104),Z1154,Z1154⟩,⟨(R u101 Z1995 101),Z7368,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z665 u69 69),Z4556,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1372 27),(R Z6530 u128 128),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2275 108),Z7533,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3270⟩,⟨⟨Z778,(R Z4836 u8 8),Z778,Z778⟩,⟨Z1530,Z6796,Z1530,Z1530⟩,⟨Z2439,(R Z7768 u128 128),Z2439,Z2439⟩,Z3543⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3841,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1001,Z5452,Z1001,Z1001⟩,⟨Z1814,Z7128,Z1814,Z1814⟩,Z2806⟩,⟨⟨(R u10 Z475 10),Z4264,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1190 85),Z6274,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2112,(R Z7410 u128 128),Z2112,Z2112⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z695 u6 6),Z4648,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1394,(R Z6608 u104 104),Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z7646,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3319⟩,⟨⟨Z812,(R Z4892 u8 8),Z812,Z812⟩,⟨Z1550,(R Z6831 u104 104),Z1550,Z1550⟩,⟨(R u57 Z2497 57),Z7835,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z852 u21 21),Z5060,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1609,Z6872,Z1609,Z1609⟩,Z2606⟩,⟨⟨(R u70 Z289 70),(R Z4008 u8 8),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u116 Z1035 116),Z5966,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1881 37),(R Z7172 u128 128),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u56 Z2867 56)⟩,⟨⟨Z565,Z4388,Z565,Z565⟩,⟨Z1244,(R Z6371 u104 104),Z1244,Z1244⟩,⟨(R u108 Z2198 108),Z7459,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u54 Z3173 54)⟩,⟨⟨Z738,(R Z4752 u8 8),Z738,Z738⟩,⟨Z1450,Z6738,Z1450,Z1450⟩,⟨Z2380,(R Z7689 u104 104),Z2380,Z2380⟩,Z3418⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3746,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z5116,Z905,Z905⟩,⟨(R Z1654 u128 128),Z7071,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u116 Z2688 116)⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,⟨(R u54 Z1113 54),Z6006,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z7342 u128 128),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨(R u10 Z1321 10),(R Z6490 u128 128),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2262 108),Z7507,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3252⟩,⟨⟨Z764,(R Z4783 u8 8),Z764,Z764⟩,⟨Z1505,(R Z6778 u128 128),Z1505,Z1505⟩,⟨Z2418,(R Z7733 u104 104),Z2418,Z2418⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z947 27),Z5245,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1755,Z7108,Z1755,Z1755⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z404 u104 104),Z4188,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1175 85),Z6238,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1999 101),(R (R Z7376 u104 104) u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z670 u69 69),Z4568,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),Z6536,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),(R Z7544 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3274⟩,⟨⟨Z787,(R Z4856 u8 8),Z787,Z787⟩,⟨Z1537,Z6801,Z1537,Z1537⟩,⟨Z2449,(R (R Z7775 u104 104) u128 128),Z2449,Z2449⟩,Z3568⟩⟩,⟨⟨⟨Z178,Z3861,Z178,Z178⟩,⟨(R Z1014 u52 52),Z5508,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1819,Z7135,Z1819,Z1819⟩,Z2819⟩,⟨⟨(R u10 Z482 10),Z4288,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1201,Z6294,Z1201,Z1201⟩,⟨Z2134,Z7428,Z2134,Z2134⟩,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z705 70),Z4668,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u27 Z1398 27),(R Z6622 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R Z7652 u104 104),Z2342,Z2342⟩,Z3341⟩,⟨⟨Z817,Z4908,Z817,Z817⟩,⟨(R u27 Z1564 27),Z6839,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2519 121),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z822,Z4924,Z822,Z822⟩,⟨(R u91 Z1580 91),(R Z6847 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u54 Z2558 54)⟩,⟨⟨Z188,Z3881,Z188,Z188⟩,⟨(R u116 Z1022 116),Z5723,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1847 116),Z7143,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2850⟩,⟨⟨(R u27 Z522 27),Z4320,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u56 Z1210 56),(R Z6320 u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2148,Z7435,Z2148,Z2148⟩,(R u121 Z3137 121)⟩,⟨⟨Z713,Z4700,Z713,Z713⟩,⟨(R u27 Z1403 27),(R (R Z6627 u104 104) u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),(R Z7661 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5073,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1622,Z7054,Z1622,Z1622⟩,(R u116 Z2626 116)⟩,⟨⟨(R u70 (R Z296 u69 69) 70),(R Z4024 u8 8),(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R u85 Z1077 85),Z5976,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1891 101),Z7310,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R u10 Z579 10),Z4424,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R Z1252 u120 120),Z6450,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2222,(R (R Z7467 u104 104) u128 128),Z2222,Z2222⟩,Z3203⟩,⟨⟨Z749,(R Z4761 u8 8),Z749,Z749⟩,⟨(R u85 Z1481 85),Z6746,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2389,Z7699,Z2389,Z2389⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,Z5139,Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7080,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R u116 Z2696 116) u120 120)⟩,⟨⟨(R Z350 u69 69),Z4120,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 (R u70 Z1127 70) 85),Z6024,(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨(R u37 Z1962 37),Z7353,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z643,Z4524,Z643,Z643⟩,⟨Z1348,(R Z6501 u104 104),Z1348,Z1348⟩,⟨(R u108 Z2268 108),(R Z7521 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z771,(R Z4807 u8 8),Z771,Z771⟩,⟨Z1513,Z6784,Z1513,Z1513⟩,⟨Z2431,(R Z7742 u104 104),Z2431,Z2431⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z5433,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,(R Z7117 u128 128),Z1765,Z1765⟩,(R u54 Z2760 54)⟩,⟨⟨(R u65 Z443 65),Z4220,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1182,Z6255,Z1182,Z1182⟩,⟨(R u57 Z2067 57),(R Z7391 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z677 10),Z4596,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1385 91),(R Z6570 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),(R Z7566 u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u56 Z3279 56)⟩,⟨⟨(R Z803 u8 8),(R Z4869 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,(R Z6821 u104 104),Z1542,Z1542⟩,⟨(R Z2460 u44 44),(R Z7796 u128 128),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z826,Z4964,Z826,Z826⟩,⟨(R u91 Z1590 91),Z6854,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2577⟩,⟨⟨Z192,(R Z3980 u8 8),Z192,Z192⟩,⟨(R u116 Z1028 116),Z5750,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1854 116),(R Z7150 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u91 Z546 91),Z4336,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1222 u8 8),Z6344,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2160,Z7444,Z2160,Z2160⟩,(R u121 Z3144 121)⟩,⟨⟨Z726,Z4732,Z726,Z726⟩,⟨(R u91 Z1424 91),(R Z6709 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,Z7673,Z2368,Z2368⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨Z888,Z5089,Z888,Z888⟩,⟨Z1634,Z7059,Z1634,Z1634⟩,Z2646⟩,⟨⟨Z317,(R Z4044 u8 8),Z317,Z317⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5992,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z7315,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u108 Z598 108),Z4444,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6464 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),Z7481,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3209 u118 118)⟩,⟨⟨Z755,(R Z4771 u8 8),Z755,Z755⟩,⟨(R u85 Z1493 85),Z6768,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2395,(R Z7707 u104 104),Z2395,Z2395⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z932,Z5163,Z932,Z932⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7085,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2700⟩,⟨⟨(R u70 Z382 70),Z4152,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u70 Z1135 70),Z6112,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u37 Z1972 37),(R Z7361 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z654,Z4544,Z654,Z654⟩,⟨(R Z1356 u74 74),Z6510,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2272 108),Z7529,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3267⟩,⟨⟨Z775,(R Z4826 u8 8),Z775,Z775⟩,⟨Z1527,Z6791,Z1527,Z1527⟩,⟨Z2435,Z7757,Z2435,Z2435⟩,Z3512⟩⟩,⟨⟨⟨Z161,Z3835,Z161,Z161⟩,⟨(R u91 Z982 91),Z5441,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1788,Z7122,Z1788,Z1788⟩,(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u10 Z465 10),Z4248,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u85 Z1187 85),(R Z6264 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2096 121),Z7405,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z684 10),Z4620,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1390 91),Z6582,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R Z7642 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3283⟩,⟨⟨Z807,(R Z4884 u8 8),Z807,Z807⟩,⟨Z1546,(R Z6828 u128 128),Z1546,Z1546⟩,⟨(R u108 Z2474 108),(R Z7810 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z830,Z5003,Z830,Z830⟩,⟨(R u91 Z1597 91),(R Z6861 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2587⟩,⟨⟨(R u70 Z284 70),(R Z4000 u8 8),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1032,Z5872,Z1032,Z1032⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7162 u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u56 (R u54 Z2861 54) 56)⟩,⟨⟨(R u91 Z557 91),Z4363,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1235,Z6366,Z1235,Z1235⟩,⟨(R Z2193 u44 44),(R Z7452 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3158⟩,⟨⟨Z733,(R Z4744 u8 8),Z733,Z733⟩,⟨(R u91 Z1428 91),Z6734,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2377,(R Z7681 u128 128),Z2377,Z2377⟩,Z3413⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3742,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z898,Z5095,Z898,Z898⟩,⟨Z1646,(R Z7067 u128 128),Z1646,Z1646⟩,(R u116 Z2682 116)⟩,⟨⟨Z326,Z4076,Z326,Z326⟩,⟨Z1106,(R Z5998 u104 104),Z1106,Z1106⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7337,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u108 Z610 108),Z4468,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6486,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2258 108),Z7503,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3231⟩,⟨⟨Z760,(R Z4777 u8 8),Z760,Z760⟩,⟨Z1502,Z6773,Z1502,Z1502⟩,⟨Z2406,(R Z7722 u128 128),Z2406,Z2406⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3789,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z5209,Z936,Z936⟩,⟨(R Z1734 u38 38),Z7090,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u70 Z391 70),Z4180,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1156,(R Z6140 u104 104),Z1156,Z1156⟩,⟨(R u101 Z1996 101),(R Z7371 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z666 u69 69),Z4560,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),(R Z6531 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z7537,Z2276,Z2276⟩,Z3271⟩,⟨⟨Z781,(R Z4838 u8 8),Z781,Z781⟩,⟨Z1532,Z6797,Z1532,Z1532⟩,⟨Z2443,(R Z7770 u104 104),Z2443,Z2443⟩,Z3550⟩⟩,⟨⟨⟨Z165,Z3854,Z165,Z165⟩,⟨Z1003,Z5462,Z1003,Z1003⟩,⟨Z1815,(R Z7129 u104 104),Z1815,Z1815⟩,(R u56 Z2810 56)⟩,⟨⟨(R u10 Z478 10),Z4272,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1193,Z6286,Z1193,Z1193⟩,⟨Z2117,Z7424,Z2117,Z2117⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u70 Z699 70),Z4652,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u27 Z1395 27),(R Z6610 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z7647,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3321⟩,⟨⟨Z814,(R Z4901 u8 8),Z814,Z814⟩,⟨Z1551,Z6833,Z1551,Z1551⟩,⟨(R u57 Z2499 57),(R Z7836 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z859 65),Z5062,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1614,(R Z6873 u128 128),Z1614,Z1614⟩,(R Z2616 u52 52)⟩,⟨⟨(R u70 Z290 70),(R Z4012 u8 8),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1036,Z5967,Z1036,Z1036⟩,⟨(R u37 Z1885 37),Z7293,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u10 Z566 10),Z4396,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1248,(R Z6372 u104 104),Z1248,Z1248⟩,⟨(R u108 Z2201 108),(R Z7460 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3174⟩,⟨⟨Z739,(R Z4753 u8 8),Z739,Z739⟩,⟨Z1457,Z6739,Z1457,Z1457⟩,⟨Z2381,Z7691,Z2381,Z2381⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3747,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,Z5117,Z906,Z906⟩,⟨(R Z1655 u128 128),Z7073,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u116 Z2689 116)⟩,⟨⟨Z335,Z4096,Z335,Z335⟩,⟨(R u85 Z1122 85),Z6008,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1958,Z7343,Z1958,Z1958⟩,(R u121 Z2942 121)⟩,⟨⟨Z621,Z4508,Z621,Z621⟩,⟨(R u10 Z1324 10),(R Z6491 u128 128),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2263 108),Z7510,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3253⟩,⟨⟨Z765,(R Z4785 u8 8),Z765,Z765⟩,⟨Z1507,Z6779,Z1507,Z1507⟩,⟨Z2426,Z7735,Z2426,Z2426⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z951 27),Z5258,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1760,(R Z7110 u104 104),Z1760,Z1760⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z4195,Z406,Z406⟩,⟨(R u85 Z1176 85),Z6248,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2000 101),Z7383,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z671,Z4572,Z671,Z671⟩,⟨(R u91 Z1381 91),(R Z6538 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),(R (R Z7545 u104 104) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z798 u8 8),(R Z4857 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1538,Z6804,Z1538,Z1538⟩,⟨Z2450,Z7782,Z2450,Z2450⟩,Z3572⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨Z1016,Z5593,Z1016,Z1016⟩,⟨Z1822,(R Z7136 u128 128),Z1822,Z1822⟩,Z2821⟩,⟨⟨(R u10 Z483 10),Z4292,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1202,Z6304,Z1202,Z1202⟩,⟨(R u10 Z2135 10),Z7429,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u70 Z706 70),Z4672,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u27 Z1399 27),(R Z6623 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,Z7654,Z2345,Z2345⟩,Z3351⟩,⟨⟨Z818,Z4910,Z818,Z818⟩,⟨(R u27 Z1565 27),(R Z6840 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2525 121),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z823,Z4925,Z823,Z823⟩,⟨(R u91 Z1584 91),(R Z6848 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u54 Z2560 54)⟩,⟨⟨Z189,Z3883,Z189,Z189⟩,⟨(R u116 Z1025 116),Z5735,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1848,(R Z7144 u128 128),Z1848,Z1848⟩,Z2852⟩,⟨⟨(R u27 Z531 27),Z4324,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1212,Z6328,Z1212,Z1212⟩,⟨(R u108 Z2154 108),(R Z7436 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u70 Z717 70),Z4704,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u91 Z1421 91),(R (R Z6628 u104 104) u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2354 u38 38),(R Z7662 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z5076,Z883,Z883⟩,⟨Z1623,Z7056,Z1623,Z1623⟩,(R u116 Z2627 116)⟩,⟨⟨(R u70 (R Z297 u69 69) 70),(R Z4028 u8 8),(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u85 Z1083 85),Z5982,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1892 101),Z7311,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u56 Z2879 56)⟩,⟨⟨Z582,Z4428,Z582,Z582⟩,⟨(R Z1253 u120 120),Z6454,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2250 108),Z7474,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z751,(R Z4762 u8 8),Z751,Z751⟩,⟨(R u85 Z1482 85),(R Z6747 u128 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2391,Z7703,Z2391,Z2391⟩,Z3446⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z927,Z5146,Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7081 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2697 116)⟩,⟨⟨(R Z352 u69 69),Z4124,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R u70 Z1129 70) 85),(R Z6025 u128 128),(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u37 Z1969 37),(R Z7354 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z644,Z4528,Z644,Z644⟩,⟨Z1351,(R Z6502 u104 104),Z1351,Z1351⟩,⟨(R u108 Z2269 108),(R Z7523 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3262 u128 128)⟩,⟨⟨Z772,(R Z4811 u8 8),Z772,Z772⟩,⟨Z1521,(R Z6785 u104 104),Z1521,Z1521⟩,⟨Z2432,(R Z7743 u104 104),Z2432,Z2432⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),Z5435,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1773,Z7118,Z1773,Z1773⟩,(R u54 Z2762 54)⟩,⟨⟨(R u65 Z450 65),Z4224,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1183,Z6258,Z1183,Z1183⟩,⟨(R u57 Z2076 57),Z7399,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 Z678 10),Z4600,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1387 91),(R Z6572 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z7633,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3280⟩,⟨⟨Z804,(R Z4874 u8 8),Z804,Z804⟩,⟨Z1543,Z6823,Z1543,Z1543⟩,⟨(R u108 Z2462 108),(R Z7803 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z827,Z4980,Z827,Z827⟩,⟨(R u91 Z1591 91),(R Z6855 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2581 116)⟩,⟨⟨Z193,(R Z3984 u8 8),Z193,Z193⟩,⟨Z1029,Z5751,Z1029,Z1029⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7151 u104 104) u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u91 Z550 91),Z4344,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,Z6354,Z1229,Z1229⟩,⟨(R Z2168 u74 74),(R Z7445 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z3149 121)⟩,⟨⟨Z728,(R Z4734 u8 8),Z728,Z728⟩,⟨(R u91 Z1425 91),(R Z6710 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z7676,Z2371,Z2371⟩,Z3388⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3721,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z892,Z5091,Z892,Z892⟩,⟨Z1635,(R Z7060 u104 104),Z1635,Z1635⟩,(R u116 Z2675 116)⟩,⟨⟨(R Z322 u8 8),(R Z4048 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5994,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z7333,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u108 Z600 108),Z4448,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6470,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2254 108),(R Z7482 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z757,(R Z4773 u8 8),Z757,Z757⟩,⟨Z1496,Z6769,Z1496,Z1496⟩,⟨Z2401,(R Z7710 u104 104),Z2401,Z2401⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z933,Z5176,Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7086,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u54 (R u37 Z2703 37) 54)⟩,⟨⟨Z384,Z4156,Z384,Z384⟩,⟨(R u70 Z1138 70),Z6122,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u37 Z1973 37),(R Z7362 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z656,Z4548,Z656,Z656⟩,⟨(R Z1357 u74 74),Z6526,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2273 108),(R Z7530 u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3268⟩,⟨⟨Z776,(R Z4827 u8 8),Z776,Z776⟩,⟨Z1528,(R Z6792 u128 128),Z1528,Z1528⟩,⟨Z2437,(R Z7758 u128 128),Z2437,Z2437⟩,Z3536⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3837,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z985,Z5442,Z985,Z985⟩,⟨Z1812,Z7126,Z1812,Z1812⟩,(R u54 Z2771 54)⟩,⟨⟨(R u10 Z471 10),Z4252,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1188 85),Z6270,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2100 121),Z7406,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z687,Z4624,Z687,Z687⟩,⟨(R u91 Z1392 91),Z6595,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z7643,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u56 Z3284 56)⟩,⟨⟨Z809,(R Z4887 u8 8),Z809,Z809⟩,⟨Z1547,Z6829,Z1547,Z1547⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7811 u104 104) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z833 1),Z5014,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1598 91),(R (R Z6862 u104 104) u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2592 u118 118)⟩,⟨⟨(R u70 Z287 70),(R Z4004 u8 8),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u116 Z1033 116),Z5960,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1878 37),Z7165,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u91 Z558 91),Z4364,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1238,(R Z6369 u104 104),Z1238,Z1238⟩,⟨(R Z2194 u44 44),(R Z7453 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u54 Z3166 54)⟩,⟨⟨Z734,(R Z4749 u8 8),Z734,Z734⟩,⟨(R u91 Z1429 91),Z6736,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2378,(R Z7687 u128 128),Z2378,Z2378⟩,Z3415⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3743,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z901,Z5099,Z901,Z901⟩,⟨Z1649,Z7068,Z1649,Z1649⟩,(R u116 Z2683 116)⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,⟨(R u54 Z1108 54),(R Z5999 u104 104),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1936 101),Z7338,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u108 Z611 108),Z4472,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6488,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2260 108),(R Z7504 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3233⟩,⟨⟨Z761,(R Z4778 u8 8),Z761,Z761⟩,⟨Z1503,Z6774,Z1503,Z1503⟩,⟨Z2408,(R Z7726 u128 128),Z2408,Z2408⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3791,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),Z5211,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1735 u38 38),Z7093,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u70 Z393 70),Z4183,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1158,Z6148,Z1158,Z1158⟩,⟨(R u101 Z1997 101),(R Z7372 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z668 u69 69),Z4563,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),(R Z6532 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R Z7540 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u56 Z3272 56)⟩,⟨⟨Z783,(R Z4839 u8 8),Z783,Z783⟩,⟨Z1535,(R Z6798 u104 104),Z1535,Z1535⟩,⟨Z2444,(R Z7771 u104 104),Z2444,Z2444⟩,Z3563⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3858,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1011 u52 52),Z5467,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1817,Z7131,Z1817,Z1817⟩,(R u56 Z2811 56)⟩,⟨⟨(R u10 Z480 10),Z4276,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1194,Z6288,Z1194,Z1194⟩,⟨(R u10 Z2124 10),Z7425,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z700,Z4656,Z700,Z700⟩,⟨(R u27 Z1396 27),(R Z6612 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,Z7650,Z2329,Z2329⟩,Z3323⟩,⟨⟨Z815,Z4904,Z815,Z815⟩,⟨Z1553,Z6837,Z1553,Z1553⟩,⟨(R u57 Z2503 57),(R Z7842 u128 128),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5063,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1618,Z6876,Z1618,Z1618⟩,(R Z2619 u52 52)⟩,⟨⟨(R u70 Z293 70),(R Z4016 u8 8),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u85 Z1070 85),Z5968,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7299 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u10 Z567 10),Z4400,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1249 u120 120),Z6378,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2203 108),(R Z7462 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u54 Z3175 54)⟩,⟨⟨Z740,(R Z4754 u8 8),Z740,Z740⟩,⟨(R Z1469 u21 21),(R Z6740 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2382,Z7695,Z2382,Z2382⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z5125,Z908,Z908⟩,⟨(R Z1656 u128 128),(R Z7074 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u116 Z2693 116)⟩,⟨⟨(R Z347 u69 69),Z4100,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1123 85),Z6012,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1959 37),Z7344,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z639,Z4512,Z639,Z639⟩,⟨(R u10 Z1327 10),(R Z6492 u128 128),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2265 108),(R Z7511 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3257⟩,⟨⟨Z766,(R Z4788 u8 8),Z766,Z766⟩,⟨Z1508,Z6781,Z1508,Z1508⟩,⟨Z2427,Z7736,Z2427,Z2427⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z954 27),Z5283,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1761,Z7112,Z1761,Z1761⟩,(R u56 (R u54 Z2754 54) 56)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4204,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1177 85),Z6250,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2009 u104 104),Z7386,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z672 10),Z4580,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1382 91),(R Z6540 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),Z7552,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3276⟩,⟨⟨(R Z799 u8 8),(R Z4861 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,(R Z6805 u128 128),Z1539,Z1539⟩,⟨Z2451,Z7785,Z2451,Z2451⟩,Z3574⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,⟨Z1018,Z5599,Z1018,Z1018⟩,⟨Z1825,(R Z7137 u104 104),Z1825,Z1825⟩,Z2824⟩,⟨⟨(R u10 Z484 10),Z4304,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1203,(R Z6317 u104 104),Z1203,Z1203⟩,⟨(R u10 Z2137 10),Z7432,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u57 Z3118 57)⟩,⟨⟨Z707,Z4684,Z707,Z707⟩,⟨(R u27 Z1400 27),(R Z6624 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,Z7655,Z2348,Z2348⟩,Z3352⟩,⟨⟨Z819,Z4911,Z819,Z819⟩,⟨(R u27 Z1566 27),Z6842,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2537,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31709 ok31709)
