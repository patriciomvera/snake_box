import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s21444 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131956429316192) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 8486511185782886891584) (lf 1433647) (lf 1433647)) (lf 1117015867253227672) (lf 141304358887647)) (node (node (lf 221203) (lf 131956428898400) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 11812274224) (lf 1564851) (lf 1564851)) (lf 140752589668572) (lf 3211553)) (node (node (lf 121506572230797) (lf 1080987066340999196) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 120958896275516) (lf 106115557187741) (lf 106115557187741)) (lf 9298240007368016167116) (lf 3482023)) (node (node (lf 6912598055) (lf 7084360466799689891884) (lf 6912598055) (lf 6912598055)) (lf 8486466157489704943750) (lf 991351) (lf 1116999920575774750))) (node (node (node (lf 10134560903) (lf 1135043458626453624) (lf 10134560903) (lf 10134560903)) (node (lf 1369121227842879528) (lf 1135039062526099552) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 16846119067) (lf 70927023611969)) (node (node (lf 10268893319) (lf 6641539521041959993372) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 6493992581253686394892) (lf 4362543129) (lf 4362543129)) (lf 129757741858980) (lf 3326257)) (node (node (lf 14966579351) (lf 7895981169550786134046) (lf 14966579351) (lf 14966579351)) (node (lf 7084401006900703232156) (lf 140752387571806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 131407411994799) (lf 3359103)) (node (node (lf 97318121808009) (lf 9150548925446248644652) (lf 97318121808009) (lf 97318121808009)) (lf 15906611405) (lf 8389615723) (lf 878304193461829676))) (node (node (node (lf 756683911430455428) (lf 963857191340261406) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 132503030833297) (lf 2023560) (lf 132503030833297) (lf 132503030833297)) (lf 123709890928797) (lf 141304224751809)) (node (node (lf 10404369013426501156891) (lf 9371702679952213475356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 94905178124558541550665754) (lf 90170288537626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121016361) (lf 3350935)) (node (node (lf 15235063971) (lf 1080958479843557416) (lf 15235063971) (lf 15235063971)) (lf 12819325087) (lf 1007733) (lf 125357412974692)) (node (node (lf 4094042157) (lf 1080969475362652206) (lf 4094042157) (lf 4094042157)) (lf 14430134419) (lf 68726792364093) (lf 954870335466537012))) (node (node (node (lf 918828892453732493) (lf 864786795630952494) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094074917) (lf 16577331248) (lf 4094074917) (lf 4094074917)) (lf 105785658228184424664121374) (lf 3383707)) (node (node (lf 4093878299) (lf 9150395794262824747036) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 13288898596) (lf 33539064504349) (lf 33539064504349)) (lf 68726792429613) (lf 3277149)) (node (node (lf 95119098552453) (lf 9371954888128416448552) (lf 95119098552453) (lf 95119098552453)) (lf 141300197695665) (lf 8121131093) (lf 878304192388087836)) (node (node (lf 103915728511141) (lf 1080989266974900276) (lf 103915728511141) (lf 103915728511141)) (lf 14430036119) (lf 141304224522429) (lf 131954483134528)))) (node (node (node (node (lf 1597573) (lf 1035953271707844708) (lf 1597573) (lf 1597573)) (node (lf 131403519221927) (lf 9371954901322555981888) (lf 131403519221927) (lf 131403519221927)) (lf 1794139) (lf 140203773386943)) (node (node (lf 945853788618670227) (lf 1035953268285292644) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564823) (lf 14765064284) (lf 1564823) (lf 1564823)) (lf 15772475619) (lf 3326245)) (node (node (lf 120956816408716) (lf 1080989265364287516) (lf 120956816408716) (lf 120956816408716)) (node (lf 139100906021045) (lf 140750105870396) (lf 139100906021045) (lf 139100906021045)) (lf 9298226494919463764140) (lf 3408249)) (node (node (lf 15503515811) (lf 9150422824656682041388) (lf 15503515811) (lf 15503515811)) (lf 181426532859982) (lf 2040055) (lf 878307491728326696))) (node (node (node (lf 1368199) (lf 756690508969213980) (lf 1368199) (lf 1368199)) (node (lf 97318524526737) (lf 9372081019704308629600) (lf 97318524526737) (lf 97318524526737)) (lf 53332555767837) (lf 70926620958785)) (node (node (lf 10671546503) (lf 9150296715071022415900) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 96766418878476) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 3522869)) (node (node (lf 4362330137) (lf 7084387480700872769566) (lf 4362330137) (lf 4362330137)) (lf 9298023808193998979228) (lf 8855513644349823500462) (lf 107212585435160)) (node (node (lf 828759099802173604) (lf 9371954890327439704108) (lf 828759099802173604) (lf 828759099802173604)) (lf 7449862223) (lf 16980599019) (lf 1026927928967725100))) (node (node (node (lf 1155085) (lf 1144001176435408926) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 12013633548) (lf 132504104607889) (lf 132504104607889)) (lf 9298167940976811344076) (lf 141303956250849)) (node (node (lf 120407194820755) (lf 7822194192156302082076) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001528610971) (lf 8117414153830718210074) (lf 138001528610971) (lf 138001528610971)) (lf 827433) (lf 3227973)) (node (node (lf 55528357437477) (lf 8412499016312405999656) (lf 55528357437477) (lf 55528357437477)) (lf 17114325151) (lf 2007267) (lf 138551552508028)) (node (node (lf 3020201997) (lf 1144046258425413678) (lf 3020201997) (lf 3020201997)) (lf 761941) (lf 114852675792886373586534460) (lf 131954483036212))) (node (node (node (lf 13892968593) (lf 864790094165835828) (lf 13892968593) (lf 13892968593)) (node (lf 134702859460773) (lf 2023622) (lf 134702859460773) (lf 134702859460773)) (lf 9371954918371161194702) (lf 3260685)) (node (node (lf 51131384569883) (lf 9150422815860589019164) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 130852890460196) (lf 68723570860061) (lf 68723570860061)) (lf 139104396091627) (lf 3318163)) (node (node (lf 99517413499013) (lf 9298185926231953539112) (lf 99517413499013) (lf 99517413499013)) (lf 1153027620231151792) (lf 8389566517) (lf 1026927927893983260)) (node (node (lf 130304812916909) (lf 1080969476167958586) (lf 130304812916909) (lf 130304812916909)) (lf 15101255893) (lf 139104127525053) (lf 963886881576763476)))) (node (node (node (node (lf 1335443) (lf 1144039662764933220) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 9298276011418640646208) (lf 16040452263) (lf 16040452263)) (lf 14967087323) (lf 9445881518900173848766)) (node (node (lf 5704687645) (lf 138554572406908) (lf 5704687645) (lf 5704687645)) (node (lf 2023575) (lf 17180983424) (lf 2023575) (lf 2023575)) (lf 893029) (lf 3244331)) (node (node (lf 120958896808076) (lf 9150620974244193681436) (lf 120958896808076) (lf 120958896808076)) (node (lf 106115557138589) (lf 15973531758) (lf 106115557138589) (lf 106115557138589)) (lf 13503516619794991923246) (lf 3539321)) (node (node (lf 8486285992611741450374) (lf 8265006130714777223212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925325) (lf 2039929) (lf 1026927928699289640))) (node (node (node (lf 84122371432583) (lf 864776900026302492) (lf 84122371432583) (lf 84122371432583)) (node (lf 106114751783057) (lf 1144046262049292388) (lf 106114751783057) (lf 106114751783057)) (lf 12839492374438441861148) (lf 141304359002305)) (node (node (lf 1253401) (lf 6641584557038233780252) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 13288701964) (lf 12953526441) (lf 12953526441)) (lf 1108016365720846502) (lf 3522871)) (node (node (lf 6510092317) (lf 1117024659587399710) (lf 6510092317) (lf 6510092317)) (lf 8523358271) (lf 141303419363565) (lf 107213927612460)) (node (node (lf 828759099802157192) (lf 1135039059036438572) (lf 828759099802157192) (lf 828759099802157192)) (lf 16040845519) (lf 17114816731) (lf 1135014320024813612))) (node (node (node (lf 147337511141389) (lf 131952670801960) (lf 147337511141389) (lf 147337511141389)) (node (lf 8855301943827363070096) (lf 1112511163147206668) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 9298154428528259072156) (lf 9482770506747171700960)) (node (node (lf 981886983818403986) (lf 9150359765465805717532) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126003273486450842) (lf 122056126218266) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 893035) (lf 3162443)) (node (node (lf 10773348927599370608674) (lf 8412553059507934543912) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 8657575997) (lf 2023635) (lf 954870333587488792)) (node (node (lf 7315234829) (lf 9297996781644673400884) (lf 7315234829) (lf 7315234829)) (lf 1761367) (lf 139105067180253) (lf 954870335869190202))) (node (node (node (lf 113261375897744) (lf 1008911879311720512) (lf 113261375897744) (lf 113261375897744)) (node (lf 1098979476296319140) (lf 15973376110) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1843297) (lf 3277077)) (node (node (lf 4093878285) (lf 1080969474154692636) (lf 4093878285) (lf 4093878285)) (node (lf 35738221912093) (lf 13288996912) (lf 35738221912093) (lf 35738221912093)) (lf 132507057823917) (lf 3260781)) (node (node (lf 8412526040113757855906) (lf 1135039058768003112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1728707) (lf 16712114357) (lf 1135014318951071772)) (node (node (lf 130303739076749) (lf 9150611983537613340730) (lf 130303739076749) (lf 130303739076749)) (lf 15101255833) (lf 9335178535360133824700) (lf 131955624009812)))) (node (node (node (node (lf 9463472261) (lf 1144040762276560998) (lf 9463472261) (lf 9463472261)) (node (lf 26941189365801) (lf 1117024663211278420) (lf 26941189365801) (lf 26941189365801)) (lf 14967070931) (lf 70927023841377)) (node (node (lf 5838675991) (lf 7084252369413516525592) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 84671790792716) (lf 3825639465) (lf 3825639465)) (lf 130307497681061) (lf 3178801)) (node (node (lf 122606218076311) (lf 9372062967922403770396) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472861) (lf 130856648556636) (lf 139101174472861) (lf 139101174472861)) (lf 132507192058063) (lf 3391869)) (node (node (lf 97318121824421) (lf 9371810775139363586092) (lf 97318121824421) (lf 97318121824421)) (lf 1794243) (lf 17249018041) (lf 1135014319756378152))) (node (node (node (lf 92919001325701) (lf 131951865495580) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390276241) (lf 1135043461646352504) (lf 97318390276241) (lf 97318390276241)) (lf 123709890977949) (lf 141304358904001)) (node (node (lf 1269787) (lf 8486258964412544385052) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 129751768203276) (lf 16711622825) (lf 16711622825)) (lf 8121016421) (lf 3522875)) (node (node (lf 1297089473536032792) (lf 6641602578033813061672) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 12953575599) (lf 132507124990128) (lf 107215269789760)) (node (node (lf 1342130966965370924) (lf 9372080991117006307372) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14430150867) (lf 9372081034554964132026) (lf 1116999921649516590))) (node (node (node (lf 95118293049477) (lf 1008900884195442732) (lf 95118293049477) (lf 95118293049477)) (node (lf 1532083) (lf 1112511164086730778) (lf 1532083) (lf 1532083)) (lf 53332690001951) (lf 9482770504547611443392)) (node (node (lf 1946378253) (lf 9150368772665060474908) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026797) (lf 8707854079378573721626) (lf 35738222026797) (lf 35738222026797)) (lf 16846266603) (lf 3359063)) (node (node (lf 99517413499043) (lf 9150449844055423057960) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744829) (lf 1859795) (lf 1135014318682636312)) (node (node (lf 33538393350157) (lf 1080969475765305396) (lf 33538393350157) (lf 33538393350157)) (lf 14430134471) (lf 141304224719069) (lf 963877535526600768))) (node (node (node (lf 11879456905) (lf 1008922874427998292) (lf 11879456905) (lf 11879456905)) (node (lf 1564857) (lf 1112511168515915868) (lf 1564857) (lf 1564857)) (lf 8657838173) (lf 3277083)) (node (node (lf 6241361933) (lf 9298113862040845713436) (lf 6241361933) (lf 6241361933)) (node (lf 68723570745373) (lf 130853695766576) (lf 68723570745373) (lf 68723570745373)) (lf 139104127590605) (lf 3211631)) (node (node (lf 8412526040113757855876) (lf 6641611587432091074604) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 127008023044231) (lf 16443547861) (lf 878307491057238046)) (node (node (lf 1062946280693858444) (lf 1080980471687053376) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16711852185) (lf 115457138711704186634616894) (lf 1026938375871692886))))) (node (node (node (node (node (lf 1106053) (lf 1117015865977405536) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 1080987068756918336) (lf 7449485359) (lf 7449485359)) (lf 136353804877976) (lf 141304358887615)) (node (node (lf 10403111059) (lf 1117015862554853472) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 12617580604) (lf 1466535) (lf 1466535)) (lf 6913040483) (lf 3277089)) (node (node (lf 121508719730843) (lf 9150593952646429409308) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 122058407919676) (lf 139101174472891) (lf 139101174472891)) (lf 9298240007368016167084) (lf 3539315)) (node (node (lf 11745435815) (lf 9297969755648862617644) (lf 11745435815) (lf 11745435815)) (lf 745551) (lf 1040503) (lf 1135014319085289502))) (node (node (node (lf 11208302727) (lf 1144050657881211000) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381430828) (lf 1144046261780856928) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9224371956933029675162) (lf 70926889590881)) (node (node (lf 14429659287) (lf 7895918118056491204636) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 90169349013516) (lf 8120705081) (lf 8120705081)) (lf 134155788370084) (lf 3375413)) (node (node (lf 14966841503) (lf 8264916051025648255006) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401697964) (lf 130857722298476) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 140203773452463) (lf 3383707)) (node (node (lf 101716168319113) (lf 9371909854331165917228) (lf 101716168319113) (lf 101716168319113)) (lf 14832738445) (lf 8389615675) (lf 878307491996762156))) (node (node (node (lf 756688309476966532) (lf 1008893187614048286) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751733905) (lf 806229005090111500) (lf 106114751733905) (lf 106114751733905)) (lf 139103322218701) (lf 141304224686305)) (node (node (lf 10404369013426366930962) (lf 6641602571436743295004) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 105016045559963) (lf 8117306067439661121562) (lf 105016045559963) (lf 105016045559963)) (lf 843817) (lf 3522881)) (node (node (lf 1017911383462019235) (lf 9150359772062875484200) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 17114325179) (lf 111830139851395718072385586) (lf 126456924602470)) (node (node (lf 3288702989) (lf 1080980470479093806) (lf 3288702989) (lf 3288702989)) (lf 14698569875) (lf 114852675792889672658419772) (lf 1008913530995081268))) (node (node (node (lf 918828892453707908) (lf 1008901983707070510) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 12617932860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202833862815) (lf 3178765)) (node (node (lf 6241361947) (lf 9297969746852769595420) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 120957285662756) (lf 68723570860085) (lf 68723570860085)) (lf 1639370194860933164) (lf 3342685)) (node (node (lf 125905692598437) (lf 8486529186987256873000) (lf 125905692598437) (lf 125905692598437)) (lf 869299194305118384) (lf 8121131061) (lf 878307490923020316)) (node (node (lf 97318390243469) (lf 1135039059573309492) (lf 97318390243469) (lf 97318390243469)) (lf 122609976631495) (lf 139104664527069) (lf 1116999922857476160)))) (node (node (node (node (lf 1204359) (lf 131956697751652) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 1117024661869101120) (lf 12819243183) (lf 12819243183)) (lf 6376104027) (lf 9445881521099734106334)) (node (node (lf 3557007385) (lf 131956697333860) (lf 3557007385) (lf 3557007385)) (node (lf 2023615) (lf 14899282014) (lf 2023615) (lf 2023615)) (lf 15504007331) (lf 3457321)) (node (node (lf 120958896808090) (lf 9150611967044938924060) (lf 120958896808090) (lf 120958896808090)) (node (lf 103916399599773) (lf 14765572188) (lf 103916399599773) (lf 103916399599773)) (lf 9298240007367613317292) (lf 3424633)) (node (node (lf 11745419399) (lf 9297996777246626889772) (lf 11745419399) (lf 11745419399)) (lf 1695949) (lf 2089207) (lf 954870334661230632))) (node (node (node (lf 1630343) (lf 774704907478728732) (lf 1630343) (lf 1630343)) (node (lf 106114751783081) (lf 1080990369707769956) (lf 106114751783081) (lf 106114751783081)) (lf 68725987057693) (lf 14167680481138641207360)) (node (node (lf 14429708439) (lf 9371657643955939688476) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 8707655913298387664908) (lf 12416622761) (lf 12416622761)) (lf 131407143526599) (lf 3359031)) (node (node (lf 6509813785) (lf 9371783745845017919518) (lf 6509813785) (lf 6509813785)) (lf 4362592315) (lf 9372026984762365821102) (lf 107212853870620)) (node (node (lf 792726454291169416) (lf 1080989266438029356) (lf 792726454291169416) (lf 792726454291169416)) (lf 14966972615) (lf 16980599003) (lf 1035935128222482476))) (node (node (node (lf 17985404941) (lf 774711504548495400) (lf 17985404941) (lf 17985404941)) (node (lf 8855301943827497320616) (lf 16577036300) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 8265136760400524181660) (lf 141303956250817)) (node (node (lf 837756402579759250) (lf 8264916049926136627228) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855787295844221082) (lf 8707709964190497603610) (lf 855787295844221082) (lf 855787295844221082)) (lf 991273) (lf 3260741)) (node (node (lf 55528894308389) (lf 8486285992607378423848) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 2007251) (lf 139651064135806)) (node (node (lf 7315234853) (lf 7084387492795500675124) (lf 7315234853) (lf 7315234853)) (lf 14832804051) (lf 141304224768237) (lf 1116999922052169780))) (node (node (node (lf 95668115996806) (lf 1008908580776837178) (lf 95668115996806) (lf 95668115996806)) (node (lf 846777897163571364) (lf 140754065866880) (lf 846777897163571364) (lf 846777897163571364)) (lf 8265145767599913156766) (lf 3293453)) (node (node (lf 237581) (lf 9297996768450533867548) (lf 237581) (lf 237581)) (node (lf 35738221977645) (lf 140748495257636) (lf 35738221977645) (lf 35738221977645)) (lf 139104127639781) (lf 3514795)) (node (node (lf 125906229502117) (lf 1080990365681238056) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620231119024) (lf 16980582645) (lf 1035935127148740636)) (node (node (lf 130304007577741) (lf 9298023806540972556346) (lf 130304007577741) (lf 130304007577741)) (lf 16711868629) (lf 9445872513900345131196) (lf 1008922877850550356)))) (node (node (node (node (lf 1597587) (lf 131956831969382) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 9372062987713613070400) (lf 16040583343) (lf 16040583343)) (lf 14832853203) (lf 9408965512754617893054)) (node (node (lf 1243022086335823890) (lf 139654084034686) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 9076653869361316282518) (lf 6493947545257412608012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 7315693605) (lf 3309867)) (node (node (lf 1302559) (lf 1117024659453181980) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 17181491328) (lf 139101174472885) (lf 139101174472885)) (lf 13503584176538449985582) (lf 3187075)) (node (node (lf 1384489) (lf 1080969475228434476) (lf 1384489) (lf 1384489)) (lf 1695939) (lf 13872528070710259515448) (lf 1035935127954047016))) (node (node (node (lf 92918464454791) (lf 954848892573876252) (lf 92918464454791) (lf 92918464454791)) (node (lf 132504104607919) (lf 9298276031209849946212) (lf 132504104607919) (lf 132504104607919)) (lf 12839492372788973043740) (lf 141304358969585)) (node (node (lf 10268893321) (lf 6862945485923151052828) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 999907978323410956) (lf 12953526425) (lf 12953526425)) (lf 1108012517094375590) (lf 3359035)) (node (node (lf 6510092313) (lf 1135039058096914462) (lf 6510092313) (lf 6510092313)) (lf 4228341791) (lf 132507192107185) (lf 107214061830190)) (node (node (lf 3959808045) (lf 1144046258291195948) (lf 3959808045) (lf 3959808045)) (lf 1827023) (lf 17114816699) (lf 1144021519279570988))) (node (node (node (lf 95117487743109) (lf 1116985076229275688) (lf 95117487743109) (lf 95117487743109)) (node (lf 434227) (lf 135802974847002) (lf 434227) (lf 434227)) (lf 9298167940976408625308) (lf 9482770506747171700928)) (node (node (lf 981886983952621714) (lf 9371720694350722990108) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998078618) (lf 129752707727386) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 909419) (lf 3195211)) (node (node (lf 95119098552483) (lf 1080966176425066536) (lf 95119098552483) (lf 95119098552483)) (lf 8657575985) (lf 2023603) (lf 1026927927625547800)) (node (node (lf 33538393350181) (lf 7822284277342989189172) (lf 33538393350181) (lf 33538393350181)) (lf 12618104422856248672278) (lf 139105067180221) (lf 1026927929907249210))) (node (node (node (lf 113261375897734) (lf 131954281414720) (lf 113261375897734) (lf 113261375897734)) (node (lf 1098981675319574692) (lf 16577839214) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 70925010329693) (lf 3162395)) (node (node (lf 6241361933) (lf 9150449837458353291292) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311917) (lf 120958090969136) (lf 68723839311917) (lf 68723839311917)) (lf 139104396091597) (lf 3309933)) (node (node (lf 8412490009117514285188) (lf 1144046258022760488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1859779) (lf 16980549861) (lf 878294296917508126)) (node (node (lf 130304812884109) (lf 1080990366889197626) (lf 130304812884109) (lf 130304812884109)) (lf 16711868569) (lf 9445872510601273245884) (lf 1117009268907638868)))) (node (node (node (node (lf 11074084997) (lf 136355549569144) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 1135039061720793172) (lf 35737416622125) (lf 35737416622125)) (lf 16846151899) (lf 70927023841345)) (node (node (lf 5838725143) (lf 7084360455804573614104) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 8117261023746805940236) (lf 3825639449) (lf 3825639449)) (lf 134706081079461) (lf 3211569)) (node (node (lf 12819095707) (lf 9372080982320913285148) (lf 12819095707) (lf 12819095707)) (node (lf 103915996946589) (lf 140752253354076) (lf 103915996946589) (lf 103915996946589)) (lf 132507192058031) (lf 3416479)) (node (node (lf 92919941079177) (lf 1080980470344876076) (lf 92919941079177) (lf 92919941079177)) (lf 1925315) (lf 1153058410315284664) (lf 1144021519011135528))) (node (node (node (lf 92919001391241) (lf 1116978479159509020) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030833321) (lf 1144050660901109880) (lf 132503030833321) (lf 132503030833321)) (lf 139103053766869) (lf 141304358772929)) (node (node (lf 32437673631771) (lf 1080956280014962716) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 130851279847436) (lf 16711622809) (lf 16711622809)) (lf 843877) (lf 3178813)) (node (node (lf 1335331) (lf 6862963506918730334248) (lf 1335331) (lf 1335331)) (lf 12953575583) (lf 1153054011731837104) (lf 116561319952468)) (node (node (lf 1342130966965354530) (lf 7084360467899201519662) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 14698586323) (lf 2072701) (lf 1135014320159031342))) (node (node (node (lf 774704907479523460) (lf 1026915282704957484) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466531) (lf 12013830180) (lf 1466531) (lf 1466531)) (lf 69825498701855) (lf 9482761497348356702400)) (node (node (lf 4093878299) (lf 6862999529118679597084) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 96768029491236) (lf 35738222026781) (lf 35738222026781)) (lf 16040943843) (lf 3424599)) (node (node (lf 125905692565667) (lf 9371810772940340330536) (lf 125905692565667) (lf 125905692565667)) (lf 106115557171377) (lf 1859763) (lf 1144021517937393688)) (node (node (lf 59926672416781) (lf 9298023803242437673012) (lf 59926672416781) (lf 59926672416781)) (lf 14430134423) (lf 141304224719037) (lf 1008913531800387648))) (node (node (node (lf 97316510998665) (lf 1135023663994601556) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515687) (lf 9396355084) (lf 1515687) (lf 1515687)) (lf 15101321437) (lf 3293467)) (node (node (lf 6241624093) (lf 8265105201110486532124) (lf 6241624093) (lf 6241624093)) (node (lf 95507501207548606221221916) (lf 140749300564016) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 139104127590573) (lf 3285391)) (node (node (lf 1368103) (lf 7084333445201925619756) (lf 1368103) (lf 1368103)) (lf 963883583311200390) (lf 16443547829) (lf 954870333990141982)) (node (node (lf 1062952877965025420) (lf 9371900858127027437632) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16711950489) (lf 115457101795695841518534718) (lf 1117010368419266646))))) (node (node (node (node (node (lf 1204357) (lf 1135030264486920288) (lf 1204357) (lf 1204357)) (node (lf 11142328850567662002214) (lf 9150593972437638709312) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 136354475983000) (lf 140204578824415)) (node (node (lf 14161207443) (lf 1135030261064368224) (lf 14161207443) (lf 14161207443)) (node (lf 1466519) (lf 1622152) (lf 1466519) (lf 1466519)) (lf 15504023779) (lf 3227941)) (node (node (lf 121508719730829) (lf 9371954881531346681884) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665325) (lf 129754989428796) (lf 103916399665325) (lf 103916399665325)) (lf 8855504637150434525356) (lf 3252619)) (node (node (lf 11342766215) (lf 7084387488397454164012) (lf 11342766215) (lf 11342766215)) (lf 876623) (lf 974951) (lf 878296496611885096))) (node (node (node (lf 13355786375) (lf 1144052856904466556) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381414440) (lf 9298276029010826690656) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1810525) (lf 70926889590849)) (node (node (lf 10671546515) (lf 8264852999531353325596) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 8707601870102859120652) (lf 8120639529) (lf 8120639529)) (lf 1099008066820260004) (lf 3391797)) (node (node (lf 999903581552459926) (lf 9150359766565317345310) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401632412) (lf 140753461313646) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9372026984762366017742) (lf 3408255)) (node (node (lf 101716705222793) (lf 9150593961442522431532) (lf 101716705222793) (lf 101716705222793)) (lf 15906480269) (lf 8523833403) (lf 954870334929666092))) (node (node (node (lf 756688309946753158) (lf 1116979578671136798) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 132504104607913) (lf 1112473779751305228) (lf 132504104607913) (lf 132504104607913)) (lf 139103322218653) (lf 141304224686273)) (node (node (lf 102815008792731) (lf 6862963500321660567580) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528627387) (lf 96767358402586) (lf 138001528627387) (lf 138001528627387)) (lf 991333) (lf 3547567)) (node (node (lf 1351717) (lf 9297933724652820332584) (lf 1351717) (lf 1351717)) (lf 12819226783) (lf 2023669) (lf 16107724944)) (node (node (lf 7315267629) (lf 1117024660661141550) (lf 7315267629) (lf 7315267629)) (lf 8043744303020015894674) (lf 114852675792889672658288700) (lf 1026927929504596020))) (node (node (node (lf 11745353873) (lf 131953073455150) (lf 11745353873) (lf 11745353873)) (node (lf 103916265447589) (lf 16577429564) (lf 103916265447589) (lf 103916265447589)) (lf 140202699612319) (lf 3195149)) (node (node (lf 33537051025421) (lf 7084387479601361141788) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 122056797306916) (lf 33539064438813) (lf 33539064438813)) (lf 1639378441399517228) (lf 3162463)) (node (node (lf 125906229469349) (lf 1080989266169593896) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545776) (lf 8389566565) (lf 954870333855924252)) (node (node (lf 130304007577765) (lf 1144046258828066868) (lf 130304007577765) (lf 130304007577765)) (lf 118211661586583) (lf 139104664527037) (lf 1135014321366990912)))) (node (node (node (node (lf 1335431) (lf 1117018065000661092) (lf 1335431) (lf 1335431)) (node (lf 131404458762415) (lf 1135039060378615872) (lf 131404458762415) (lf 131404458762415)) (lf 6241869851) (lf 9445881521099734106302)) (node (node (lf 5704491033) (lf 1117018061578109028) (lf 5704491033) (lf 5704491033)) (node (lf 1368215) (lf 15838806124) (lf 1368215) (lf 1368215)) (lf 8634112179769926238370) (lf 3162411)) (node (node (lf 990895282651873420) (lf 9371972895929856196636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021021) (lf 14899789918) (lf 139100906021021) (lf 139100906021021)) (lf 1957999) (lf 3449251)) (node (node (lf 15503581351) (lf 9371783753541599313964) (lf 15503581351) (lf 15503581351)) (lf 1679555) (lf 2023655) (lf 963877533915988008))) (node (node (node (lf 13355901063) (lf 810733704497758236) (lf 13355901063) (lf 13355901063)) (node (lf 97318524493969) (lf 9150621013826612281444) (lf 97318524493969) (lf 97318524493969)) (lf 68725718556701) (lf 141304359002361)) (node (node (lf 14429642887) (lf 6346436651858344083484) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 103363488743436) (lf 12416622745) (lf 12416622745)) (lf 131407143297191) (lf 3424567)) (node (node (lf 6510092319) (lf 1080969474288910366) (lf 6510092319) (lf 6510092319)) (lf 4362592303) (lf 9372026984762097385646) (lf 107212988088350)) (node (node (lf 828755251310133384) (lf 9150611975841031946284) (lf 828755251310133384) (lf 828755251310133384)) (lf 16040714439) (lf 16980598971) (lf 131954482970668))) (node (node (node (lf 17985536013) (lf 1026913083681701928) (lf 17985536013) (lf 17985536013)) (node (lf 8855234388183685070992) (lf 990890333708189708) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9298167940976811344028) (lf 141303956119745)) (node (node (lf 981871590655615122) (lf 8412490002516081475612) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1126004373065261234) (lf 13288816666) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1925227) (lf 3293509)) (node (node (lf 55528894341157) (lf 1080959579355201576) (lf 55528894341157) (lf 55528894341157)) (lf 4362575921) (lf 2007219) (lf 878300893584719896)) (node (node (lf 4094009357) (lf 8264979113515059462196) (lf 4094009357) (lf 4094009357)) (lf 16443482325) (lf 141304224768221) (lf 1135014320561684532))) (node (node (node (lf 113260302041222) (lf 1116994971833925690) (lf 113260302041222) (lf 113260302041222)) (node (lf 9002857885867424759972) (lf 16577708126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9371954918371161129118) (lf 3326221)) (node (node (lf 499741) (lf 7822284264148849655836) (lf 499741) (lf 499741)) (node (lf 35738221977629) (lf 8707854084876131860516) (lf 35738221977629) (lf 35738221977629)) (lf 139104396091621) (lf 3178861)) (node (node (lf 125906229436549) (lf 9150620980841263448104) (lf 125906229436549) (lf 125906229436549)) (lf 1153027620096901296) (lf 16712114405) (lf 131954482839580)) (node (node (lf 103915460010125) (lf 1080980471284400186) (lf 103915460010125) (lf 103915460010125)) (lf 14430150809) (lf 9445872513900345000124) (lf 1026937276360065108)))) (node (node (node (node (lf 1597603) (lf 1117019164512288870) (lf 1597603) (lf 1597603)) (node (lf 1071961176731410598) (lf 9372081002112122585152) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16846135515) (lf 2105473)) (node (node (lf 1243039678521868306) (lf 1144050654458658936) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1515577) (lf 6936669403027247153164) (lf 1515577) (lf 1515577)) (lf 827429) (lf 3326251)) (node (node (lf 6375596059) (lf 1135039057962696732) (lf 6375596059) (lf 6375596059)) (node (lf 106115557073053) (lf 122060555403356) (lf 106115557073053) (lf 106115557073053)) (lf 132507192090855) (lf 3219847)) (node (node (lf 3288670245) (lf 9150449846254446313516) (lf 3288670245) (lf 3288670245)) (lf 1794255) (lf 17249018101) (lf 131954482937896))) (node (node (node (lf 92919001325703) (lf 1008892088102420508) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030849681) (lf 1117024664419237990) (lf 132503030849681) (lf 132503030849681)) (lf 123709890978005) (lf 141304358969537)) (node (node (lf 12416393353) (lf 8264898035527627112476) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 120955675049996) (lf 16711688377) (lf 16711688377)) (lf 1108016365720617126) (lf 3440955)) (node (node (lf 1297071879068287000) (lf 9372080983420424912926) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 8523341883) (lf 141303419363505) (lf 107214464483380)) (node (node (lf 1342104577880981538) (lf 9298276000423524368428) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1958095) (lf 16846250171) (lf 878300895061114926))) (node (node (node (lf 95118293082253) (lf 810742500590780460) (lf 95118293082253) (lf 95118293082253)) (node (lf 483379) (lf 12013748250) (lf 483379) (lf 483379)) (lf 1826911) (lf 9482770506747171569856)) (node (node (lf 1286173) (lf 7084333436405832597532) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 130852219371546) (lf 1548349) (lf 1548349)) (lf 16040960235) (lf 3260747)) (node (node (lf 99517145063587) (lf 9150422822457658785832) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268288241712) (lf 2056419) (lf 131954482806808)) (node (node (lf 26941055082509) (lf 8265006135112823734324) (lf 26941055082509) (lf 26941055082509)) (lf 1540295950055694358) (lf 139105067049149) (lf 1116999922454822970))) (node (node (node (lf 9731940489) (lf 1116998270368809024) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123072213014) (lf 17181335680) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510338141) (lf 3195163)) (node (node (lf 6241624093) (lf 9298023790048298139676) (lf 6241624093) (lf 6241624093)) (node (lf 33538661785629) (lf 122057602613296) (lf 33538661785629) (lf 33538661785629)) (lf 139104396091565) (lf 3342701)) (node (node (lf 8412526037914533249156) (lf 9298275998224501112872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 827477) (lf 16980549845) (lf 878296495940796446)) (node (node (lf 846773498580074636) (lf 1117024661466447930) (lf 846773498580074636) (lf 846773498580074636)) (lf 16711950549) (lf 2089087) (lf 1135023667417153620)))) (node (node (node (node (lf 11074117765) (lf 138554572824700) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 9150621006130030886998) (lf 35737416622121) (lf 35737416622121)) (lf 14967070875) (lf 70927023808609)) (node (node (lf 10268893331) (lf 7822284261949826400280) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 8707556834106585333772) (lf 8120639541) (lf 8120639541)) (lf 134156258156770) (lf 3260721)) (node (node (lf 14966579355) (lf 6346436652957855711262) (lf 14966579355) (lf 14966579355)) (node (lf 139100905971869) (lf 129757271130206) (lf 139100905971869) (lf 139100905971869)) (lf 140203907735759) (lf 3441021)) (node (node (lf 97318121824393) (lf 9150539918246993887276) (lf 97318121824393) (lf 97318121824393)) (lf 1925339) (lf 2056315) (lf 878297596391964716))) (node (node (node (lf 6198790635083801870468) (lf 1134992877669023772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751766673) (lf 1144052859924365436) (lf 106114751766673) (lf 106114751766673)) (lf 139103053766813) (lf 141304224751857)) (node (node (lf 10404224882845128286226) (lf 9150341751067296202780) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1531963) (lf 140746884644876) (lf 1531963) (lf 1531963)) (lf 6913040425) (lf 3309885)) (node (node (lf 303139) (lf 7822194198753371848744) (lf 303139) (lf 303139)) (lf 17114341567) (lf 140753663541424) (lf 117660831580246)) (node (node (lf 1417261) (lf 1080966176827719726) (lf 1417261) (lf 1417261)) (lf 14295916691) (lf 70926889492541) (lf 878304193998700596))) (node (node (node (lf 918820095555379332) (lf 131952939237420) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466515) (lf 135802975027248) (lf 1466515) (lf 1466515)) (lf 69825364418591) (lf 3318163)) (node (node (lf 6241361947) (lf 7084360458003596869660) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311931) (lf 8707655926492527198244) (lf 68723839311931) (lf 68723839311931)) (lf 16846282987) (lf 3490135)) (node (node (lf 125906229436579) (lf 1080980470076440616) (lf 125906229436579) (lf 125906229436579)) (lf 141300197728441) (lf 9224480056518695862450) (lf 878294296783290396)) (node (node (lf 33538124849165) (lf 9371810779537410097204) (lf 33538124849165) (lf 33538124849165)) (lf 14967038151) (lf 141304224653533) (lf 1026927930309902400))) (node (node (node (lf 96766755176584) (lf 1008923973939626070) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515671) (lf 10335879194) (lf 1515671) (lf 1515671)) (lf 17248821471) (lf 3326235)) (node (node (lf 51131384569869) (lf 9371909845535072895004) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714830349899516968988) (lf 13289095228) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 130307497500845) (lf 3309935)) (node (node (lf 3154452519) (lf 1080959579623637036) (lf 3154452519) (lf 3154452519)) (lf 1035941177349128326) (lf 16443416757) (lf 1026927928028200990)) (node (node (lf 1062952877763625100) (lf 1080981571198697536) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 136354475983060) (lf 141304358985967) (lf 1026943873429831776))))) (node (node (node (node (node (lf 1335429) (lf 1144037463741677664) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 9298167925027583557696) (lf 11879702695) (lf 11879702695)) (lf 136354475966616) (lf 140204578824383)) (node (node (lf 14161240211) (lf 1144037460319125600) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 120959567724636) (lf 1564839) (lf 1564839)) (lf 15772459235) (lf 3309861)) (node (node (lf 103364630364300) (lf 8486529180390187106332) (lf 103364630364300) (lf 103364630364300)) (node (lf 103916399665309) (lf 130854501072956) (lf 103916399665309) (lf 103916399665309)) (lf 9298240007368015970476) (lf 3375481)) (node (node (lf 15503532199) (lf 1080966176693501996) (lf 15503532199) (lf 15503532199)) (lf 876635) (lf 974935) (lf 878300894658461736))) (node (node (node (lf 1237127) (lf 711654512695427100) (lf 1237127) (lf 1237127)) (node (lf 106114751783085) (lf 9372063005305799114848) (lf 106114751783085) (lf 106114751783085)) (lf 68725987057749) (lf 70926889394241)) (node (node (lf 14429642899) (lf 8412426952121298173980) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 891809492638236684) (lf 8120639513) (lf 8120639513)) (lf 134156258156708) (lf 3424565)) (node (node (lf 2080612377) (lf 9371720695450234617886) (lf 2080612377) (lf 2080612377)) (lf 9298010295745849426076) (lf 9372026984762366017710) (lf 3277185)) (node (node (lf 6789194545579406164104) (lf 9298167914032467279916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1695823) (lf 17114833147) (lf 963877534184423468))) (node (node (node (lf 756688309946753156) (lf 1134993977180651550) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 132503030800529) (lf 135802974732300) (lf 132503030800529) (lf 132503030800529)) (lf 139103053717661) (lf 141304224555201)) (node (node (lf 120407194837147) (lf 7084324429206577840156) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 103364428267546) (lf 138001394393243) (lf 138001394393243)) (lf 8120999977) (lf 3178821)) (node (node (lf 29140078370853) (lf 9371720700947792756776) (lf 29140078370853) (lf 29140078370853)) (lf 17114325167) (lf 2056437) (lf 136352529252472)) (node (node (lf 4094009381) (lf 1135039059170656302) (lf 4094009381) (lf 4094009381)) (lf 1744981) (lf 114852675792889672121417788) (lf 1035935128759353396))) (node (node (node (lf 13892837521) (lf 837768496401563700) (lf 13892837521) (lf 13892837521)) (node (lf 134702591025317) (lf 1622195) (lf 134702591025317) (lf 134702591025317)) (lf 140202699579551) (lf 3244301)) (node (node (lf 51129237069837) (lf 1080966175619760156) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 129753378816036) (lf 68723570860077) (lf 68723570860077)) (lf 132507057873125) (lf 3211615)) (node (node (lf 125905424130181) (lf 9150611973642008690728) (lf 125905424130181) (lf 125905424130181)) (lf 1153027620231151800) (lf 8389566549) (lf 1008913529384468508)) (node (node (lf 103915728511117) (lf 8265006138411358617658) (lf 103915728511117) (lf 103915728511117)) (lf 9076798001593970114710) (lf 139104664395965) (lf 1144021520621748288)))) (node (node (node (node (lf 1597575) (lf 1135032463510175844) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 1144046259633373248) (lf 16040468655) (lf 16040468655)) (lf 6376087579) (lf 9445881521099733975230)) (node (node (lf 5704687641) (lf 136355549151352) (lf 5704687641) (lf 5704687641)) (node (lf 2023591) (lf 15973023854) (lf 2023591) (lf 2023591)) (lf 1876069) (lf 3195179)) (node (node (lf 990895282651873420) (lf 1080990364875931676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138605) (lf 15839314028) (lf 106115557138605) (lf 106115557138605)) (lf 69826438291503) (lf 3473785)) (node (node (lf 15503515783) (lf 7822284272944942678060) (lf 15503515783) (lf 15503515783)) (lf 1794253) (lf 2023639) (lf 1008913530189774888))) (node (node (node (lf 13356032135) (lf 837755302262030364) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849705) (lf 1117024664285020260) (lf 132503030849705) (lf 132503030849705)) (lf 12839366271999406669852) (lf 141304359002353)) (node (node (lf 7895918115861830975622) (lf 6420223628153316507676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 8117414146134136815628) (lf 16711622837) (lf 16711622837)) (lf 1108016365720846534) (lf 3506487)) (node (node (lf 4362313753) (lf 9371954882630858309662) (lf 4362313753) (lf 4362313753)) (lf 4362592287) (lf 9372022478413690945710) (lf 107213659177000)) (node (node (lf 828759099802173576) (lf 1117024660526923820) (lf 828759099802173576) (lf 828759099802173576)) (lf 1695943) (lf 17114816747) (lf 1116999921515298860))) (node (node (node (lf 147337511141389) (lf 1035920282936459304) (lf 147337511141389) (lf 147337511141389)) (node (lf 8855301943827497320592) (lf 1112510063635562508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 9298167940976811278492) (lf 141303419248833)) (node (node (lf 981886983952629915) (lf 1080958479038251036) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 120956614574106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7449976939) (lf 3342661)) (node (node (lf 10773348923201055662114) (lf 7084360464600666636328) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 70922862567473) (lf 2023651) (lf 878307490654584856)) (node (node (lf 7315365933) (lf 1080966177230372916) (lf 7315365933) (lf 7315365933)) (lf 134155184283858) (lf 141304224768189) (lf 1144021519816441908))) (node (node (node (lf 113261375783046) (lf 1135009370343440442) (lf 113261375783046) (lf 113261375783046)) (node (lf 1098981675520925874) (lf 15839158380) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9371950412022486253726) (lf 3227925)) (node (node (lf 761885) (lf 8265006121918684200988) (lf 761885) (lf 761885)) (node (lf 68723839311925) (lf 103365904662576) (lf 68723839311925) (lf 68723839311925)) (lf 132507057823949) (lf 3244397)) (node (node (lf 6641602578041397330052) (lf 1117024660258488360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630403) (lf 16712114389) (lf 1116999920441557020)) (node (node (lf 130304812884133) (lf 9298167921729048674362) (lf 130304812884133) (lf 130304812884133)) (lf 16711950551) (lf 9445872513899808129212) (lf 1035944475614822484)))) (node (node (node (node (lf 873787397950718084) (lf 1135033563021803622) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450033) (lf 1080990368634028116) (lf 1450033) (lf 1450033)) (lf 14832853147) (lf 70927023841401)) (node (node (lf 1243039680132513810) (lf 6641530511643681980440) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 4362543157) (lf 891797398010150924) (lf 4362543157) (lf 4362543157)) (lf 7315693605) (lf 3457327)) (node (node (lf 10671579287) (lf 9298275991627431346204) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472877) (lf 129757136912476) (lf 139101174472877) (lf 139101174472877)) (lf 140203907735783) (lf 3375485)) (node (node (lf 10920724719606218145828) (lf 9298023798844391161900) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1925327) (lf 16712114361) (lf 1116999921246863400))) (node (node (node (lf 84122371432581) (lf 1026906486611935260) (lf 84122371432581) (lf 84122371432581)) (node (lf 106114751766697) (lf 1135039062928752742) (lf 106114751766697) (lf 106114751766697)) (lf 139103322218715) (lf 141304358904033)) (node (node (lf 101165338640520) (lf 8412471988117571960860) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416524441) (lf 122055186694156) (lf 12416524441) (lf 12416524441)) (lf 9076870067985174806694) (lf 3473723)) (node (node (lf 1297089473536049180) (lf 6420241649148895789096) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 12953575611) (lf 141303419347121) (lf 107214867136570)) (node (node (lf 1342130966160048162) (lf 9372062976718496792620) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 5839167571) (lf 16846119099) (lf 878307492130979886))) (node (node (node (lf 112711552868493) (lf 864785696119324716) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482931) (lf 990890334647713818) (lf 1482931) (lf 1482931)) (lf 69825498701911) (lf 9482770506746634698944)) (node (node (lf 237595) (lf 1080959578549895196) (lf 237595) (lf 237595)) (node (lf 35738222026805) (lf 140747824168986) (lf 35738222026805) (lf 35738222026805)) (lf 15906726115) (lf 3342667)) (node (node (lf 125905424130211) (lf 8265006128515753967656) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421873) (lf 2056403) (lf 1116999920173121560)) (node (node (lf 59926672416805) (lf 8412580087702768582708) (lf 59926672416805) (lf 59926672416805)) (lf 14967038163) (lf 141304224719085) (lf 954870336271843392))) (node (node (node (lf 11879456909) (lf 1144019868133081152) (lf 11879456909) (lf 11879456909)) (node (lf 1515699) (lf 17181892736) (lf 1515699) (lf 1515699)) (lf 8657838175) (lf 3244315)) (node (node (lf 4093878285) (lf 9371810766343270563868) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810925) (lf 129754184122416) (lf 68723570810925) (lf 68723570810925)) (lf 132507057627309) (lf 3162479)) (node (node (lf 8412526040113556504708) (lf 9372080988917983051816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 21744091220) (lf 16980549813) (lf 878300893987373086)) (node (node (lf 1062952877965025444) (lf 1135039059975962682) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 15101239449) (lf 70927023726687) (lf 1144030866671910996)))) (node (node (node (node (lf 1122439) (lf 139654084452478) (lf 1122439) (lf 1122439)) (node (lf 35737416605737) (lf 1117024664016584800) (lf 35737416605737) (lf 35737416605737)) (lf 14698569883) (lf 70927023808577)) (node (node (lf 10671562903) (lf 9371810764144247308312) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 8781343810401557757964) (lf 4362543145) (lf 4362543145)) (lf 1099008066820260004) (lf 3309873)) (node (node (lf 122608365592731) (lf 1080956280149180446) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905906333) (lf 130856782774366) (lf 139100905906333) (lf 139100905906333)) (lf 140203907735727) (lf 3539325)) (node (node (lf 101716705222821) (lf 8265105209906579554348) (lf 101716705222821) (lf 101716705222821)) (lf 1053962173398220994) (lf 8523849851) (lf 878300894926897196))) (node (node (node (lf 684626317392527492) (lf 1144000076923781148) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 132504104607917) (lf 1466504) (lf 132504104607917) (lf 132504104607917)) (lf 139103322218709) (lf 141304224751841)) (node (node (lf 10404368998033204142098) (lf 9297915703657241051164) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094124059) (lf 9445723834631716569100) (lf 4094124059) (lf 4094124059)) (lf 991335) (lf 3326269)) (node (node (lf 11208532131) (lf 8412490009113151242280) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 140753663525040) (lf 123158389719136)) (node (node (lf 3288703013) (lf 9150422825756193669166) (lf 3288703013) (lf 3288703013)) (lf 14698602707) (lf 70926889361469) (lf 878307492533633076))) (node (node (node (lf 918828891648401540) (lf 1116987275252531244) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 12013928496) (lf 1482805) (lf 1482805)) (lf 105784551419033653416149022) (lf 3547567)) (node (node (lf 1946378253) (lf 8264952078723155656732) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 103365099356196) (lf 33539064504365) (lf 33539064504365)) (lf 1941613) (lf 3178845)) (node (node (lf 99517413531813) (lf 9298167911833444024360) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728433) (lf 8389599349) (lf 878300893853155356)) (node (node (lf 59926403915789) (lf 9298167918430513791028) (lf 59926403915789) (lf 59926403915789)) (lf 14967038103) (lf 141304224653501) (lf 1035935129564659776))) (node (node (node (lf 1204243) (lf 1144031962760986710) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 11006967844) (lf 2023609) (lf 2023609)) (lf 17248821469) (lf 3178785)) (node (node (lf 103914386186381) (lf 8412724189696705167388) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 990900782289879100) (lf 106115557187765) (lf 106115557187765)) (lf 139104127393965) (lf 3342703)) (node (node (lf 6912548903) (lf 6862999537914772619308) (lf 6912548903) (lf 6912548903)) (lf 1035945575395639430) (lf 9298276040562678857908) (lf 1035935127282958366)) (node (node (lf 8707709976289488437388) (lf 8412724209487914467392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123159665344664) (lf 141304358985919) (lf 1035951072684589152))))))
set_option maxRecDepth 524288 in
private def p21444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25f600d81a100791e162078b968e4f083c038471b875a0dea38cc20312f91c561d7802b00e51c4e2d9834305991c361d7802b00d91c0e00f8b548df7163c50e46f7876a1e12375c3b117a91b160df8aaa8b270eac5af43d38b0e0f4a2c0c5810b2517e62c185f88bf7160c2fd426384a6098a1aac32b06a91b0612c8bd08d731b1435c46ad8e1a1ab235fc6c10d7d1a5636086948d131b04344467d8d8219f2368c7150da11b7637586dc8dd31c6c38c46bd8dd21af2372c6fb0e4d1abe38986ae8dab1c4c37b46d38e261b922a1c7030a850e2636a83888da31b4c1c446af8da20e2213ac6af04e91ab63568274972716345c94b698b162da225ac58d0969253e152894e96b716345ad438186de0e02593c36f164d182e2c5860a85a7096416942d184b20b42309c58b0c2518362c5860c878b0dc41e246118b161842044c25d011112ce2c684b2965b163459644b78b1a12da257c58d095d2ca62c68b2889631634258437f86de0dfa1bdc36f06f512361b9848c8287096c0a143e78b1e0f9a5dcc3b51821154e2a98bb88b0b16042c24b9781be02045cb8050981b0eb41cf4705882a3032337c7050cde025260ec491182d306e1038b669833081c14946fd8dd21bf260bc4d103a22ce260ac5f70a25011e0108023052501160228003008d304e2e0843082f311f432c417182f2001c0b84c11805208440374c0f822e0a4a606c4130ab92fc60788bf0981706e4564c65d0cf51ac613a86c50d6119d638a8674952b2b2454a80dd155d2b2606c80f31591199638a866498130dc41cf4c078fb61f9c30e87e28dc31b8437d86ca980b002c0364c038b62183a4bbcb5704491e764ba895f0c3a25da3c2c603042614aa167c25906820b3a272c0f101b603d454d43858f0a1e8c10e879c87070e141c185c109c921d643b88710c3a21d2600c259059d2ffe13d82148d431b043504bfd877215725e4c0b1012513965e484e497f70afc53e4bf980e62fde00580d297eb0afc56b4bf3801a05ca5f8c0db15312fbe085805c97db0d243074beb8cae194415a836297d31c143374be78102030a339c6730e261b1a36dc70d0db52f960c18214859b09641664be3803e01d40374be1803e006403a804097bf11fc22744db89ba136c2ae4bdd869a04da5edc201022601ca5ecc48f04be05da5ebc013073d2f56304846c97a718042954bd18b5a0b325e7c3730ab92f3615983628cdb1b0433646838df61a0a5e5c69b04451a3634687130d312f26378869308612f1e208846c978b01c45e1c0731783007c03e4bbf803e01d40364bbd871e0e2c5ddc58f0b1611a25dcc2830ab612c25dac0d9176a2ea233cc6fb0cf12ede1ee84688b9f173c2ed855c976b198c389867317352ece1c68bb184ba096c00b4baf81d6013a34fc6e90d3d2eb60028bab874a018a5d4c0eb00952ce60288b3909c51bce37486f2974f0e5c1ce846a8d57162c1a186aa8c1f162c3074b378b5a17aa15cc2b9035d09be12b82ad04dd0b2e12c82ca8e4304f459b46d78dae0e22165c34105951c3e3878720974b15bc2cd4ba3867a18e41b54ba187e211ba160c25501760b025cfc25505811c8e3918720973b0a241b54b9b810202fa5cccb9500992e5e05f8b3b0cc52e5633686c10d9d1a9e38686a68d671c8c3594b93830e12ca5b8c58916e12e461e5855c971f162415c8b70971b0d1c2944b8b850e09e40d7459b8b120ae42cd46d98b12166a354c70f0db1197e32f86a89713162c2d3860a970f03ac06b80ef15352e1612b8313055215dc1374b738b1a2dca387c7230e0d1c2e27a85ee8e031c34385427384ae09ca345c68b0e021c3a5c1c257055209ba5c0c4f102e92dfe33287150d012df62bb85ec8d87197c3614b7b890a12725bcc25704dd2dde2c4856d16e609ec2cd4b758b1215c4157859a96e7121425946a58e361a92355c5b30c1d198633086ab04e912d60c6851b09692dc62b5859a96df169c2ae4b6d8af609c256ec2590b1616cc2ae426d84ae09b2138c25704e12aae0e481cb15552a8656e81d115412dae39186d896d3169c30646718ce202525b3c13f032119c636586fb0ce117ce20b80cc84d7095c13545ef8be6151c2f7494f85460a744a7495b84b20b2a253c5750be112862c68189091612c21b6c4a10a92129a1b4c36d04f20da24acc95b12ae18744ac4a0b941628e430d8a3a96cb15e424e4b639322187c4d44b61856e06ba5afc3dd06f52d760f883a5003a017a377c6ef0d931c143644365850e0d921eac58707a90df61b7837c8d2f078c02f41b18e021a5a0d5c1ab04f606c25adc18d090a12c25acc22116af199438a869a96ab01b40378041007e02ac1a282b716652d4e389868c96a312442714b4f85520d9a5a6c6690d271bec370465d8cba1a4a5a5c4d5073d1a1e3748686969310642ae468f8e2a1a3a5a3c41d073d2cde59b804c968b134c10181b69687065424a814e96830acc1b54b3f8342010259ec68d0e26198a59dc7130ce52ce637986e90cd52cde0a786670d0b1c143424b35884e159c2e243d3876e0f4a599c58d030e0a4a598c3b500e52cbe0ab8167002d2cb60c684b6965728d425e896e93af0a7415189d69653061c2584a1d87ce028c20349bf80aa04422c2c5850b0e2872196c32b065a26fa593c02d07010d5614b82d706a905860a98161002d) (ReplayFast.packedGroup 6 0x83c6674bf380062fca37fc00d09420df234ac6950dfd3496012837c96b32d640274d238cf619740dd40e9857e03a40614d218746040467c4d1f855609aa68ec19b027e05ba68dc49b0932157268cc3b300d932ce1c78cb297af10841638bd69a2f05cc0b8814104d2157268ac3a503e60182615c40d1855304e07a84750816304a5f1cbe319ab2efc66a44e987420e7427484509a2717a40834c33886230cc3714d11883a0f8c04383c49a1f177c2814d0d969a013a685c41119570e8465543d381360f4a637c29d0b0100b60168c6e9a130a340d74d0780760adc05b4d0586d22372606c6fb07f9274e02a81fa91db09241b4489b8676049413e8366913323b444c808d0116274a44cc89b113122761b78c0c9137226c048889c9a0703640254d0180560ebc1bd4cff85660d9a67ec83b19f720dc263882897af2f5c0684cf98032017267bc00318e131b60688c6d019933d6008817491db226446e808f11d933ce0ee80508bcf17a42f3849c99e315842c0498b88c60d2430849858746041403148c7850e061c1b582490081231609f83990036008c00b42f185e20bd417289ca85c3231416d88c305ae231a16dc8c505b60b844c0497f83ca32e2462c8c512fe0bb44c2498399e2265c4c182d7131533c6678898505c62602678c2dd05de25fa677c0a1013a005a676c531197133ae053801699d316342c5852e99cf15f413847258dd21c92593c4ab164d33961ce838f0a621402671c65f0e3d243e260890e93e713044f94ce18d661c5a66fc58d0b16149266eccdd12de13245174cdd899613144b24cdb808e010a2c9c36f0056164a66cc0f9195a2d365a6842e99af0f845994453804a0dea226c44d071e114a66ac03f0082060c5804c8d80323232669c10503ce0182616c40d18591afe35f86e28cfb19f43714cd181ce012a610c01918422f8a667c3b500dd32361d28c8c999b0ed45f14ccb80860fcc1bd450b96ea05ba281c5030722142a664c41d019d16a62d485ab073d331e001800d02ed331610181b8998716945cf4cc18ace10b42e24cbf80560ebc0374cbd8a2e184265dc31d04dd0b3e06282ce997313542834cb78b4e183a65ac41107620e7a655c47f19551a5e00e8696974f2e9c23483490c1932ce1ce850499630f2c657c3cd18c532b6079804a98c3142c28285a918c11a2634486f4995717742244c5389aa14cc10783b51772314c28249c5876611aa4a6c01900ea0172348c94d09962712342c6910d0a2d0a654c00b0085329e26a852a94cb15ec532414f827a053a652c5ad180131960e28c64994704840364ca1890a157260fc4d1038a307c2714afd892e0dda541c3e106f529960b5826c94c729945318a83003201d43818afc977f2efc1a28be28e070ebc012837d0e060dea64fc025193b0dbc2c94c9b8a620da264cc3a30202017264bc28d042932561ee84b10701321664285f288bf117c36986de817f020405f4c938b660d0c3064c8f876604745df4c8d80f62c0e0f5805e8e4f01dc3934aef80ea1c0a556c3a90a21299655680eb14ca2bf41d78b0315de31de025866b0d0e07546234b0788f61122582cb3b017d2c0e532813d155a2994541801f00f201bc0e48051167a31da580c0b501660a4a532cafd06de2a0c00f8aad01d629945808ba90b2619a4581869315bf11d42058ac7879210ba532ca83003e2bf41d78adf0036298c59f8aef155a03ac563836f14ca105c5d4866b0cce19745f48c93008602c464a8b0503860e84634839f160e323c0438c8d0936318a64aca8315be2cfc5778aad03b7076c5d4866b0de63192649ca83003e2bf41d78adf06fa2ab45d4866b0de62b1c20b8b3f15de325458283a1192532560ed8c6499270dbc634839f09ae2ca2648c3a90d5d31962688b50958f2bf45568ac701b202041b78a83003e2ea43318b3b017e319260cc06d183201ba647ca83003e005c09d8b44991b004403f817504be024a645c21104260a4a644c41108f6112a643c12102460a4a60cc34518312cfe00d801f00f22cfa61ac4751869321608d8c83873e03442da82cc9903057400b4c7f822a103c5da40bf822a103c05f4c7d88fe112263dc3e1052531e61098bc498ef08041078b07036f134c0db4c75804e00a41494c0f8236303a639c47d0c1931c6006817498d30dbc6344c6f805e0a4a04ac081012931b61a082cc968f13545a34c6b874a07c400e806298d313546064b95972a2d52633c1d5009931962c98b028e4306543904c6389b2318626b855c98bf15ec1394c5d82de05cc24d8b7898b7003401e4c598e0a157426c839e98af131445e4c558da21b9a629cb730a5131460088172989f1994626c1c30099312e20f855c98130e8428085d18bc617443828c090ab919e626a81e50cf131261da8bbe988f04f45a14c458742310e2ee8500988304f40288b3d168930fe3318050987b0d0c2d98612987712142584c39967a06da61bc6850cce014233cc5330a090e2633c8388986b102c21746cf8d9e30ce336804a986315d42f64c2f8ce630b60408c2b81c602fa614c293015302940548016984f15e41e746738ce62d52612c13d036d2d1e1d88b469847009400b4c218716017260fc6af0dd91b5e36b81b698231b7c2174bd5808e00f236bc6950dad2f4620680c096bf03e40284b5587920dda50ec40d17cd)) (q (ReplayFast.packedGroup 6 0x15e1d9811d180a034a029c05700a61b343798a8118ca2a3202bc703155a299c03a805719aa0e9c1d98134955b1c0c55849ab81ae2e6a381c01f06de0ebc381805700322ec2381caa91572014c36686f318c9014e0298a49147e007c00c86f597620dbc53346f188de0fc423646ed81ba10ba350cb3b017d1a661098123166104de1a98477026d1a26205847501de0f2460845e78202105c2284515816a2c046078c788a23070406d82bf198a2b246ca4389881e0e2405f44e3869a036c15f822301861a621c1c0ef15bd0bc620b80ce83f311fc60941d7892e075c27141ed84061442029c053074e0ebc1d98ab1150a01d466a813595e22c3c5868491183e103c2058acd02022c2a029c05315622a1402bc01f00ea00645f1405380560dec1be8053026a0bc45468057150104d655c8aa900af072c09e84d116a21a245a1405380560df41bd805300ae1c3465f80ab031a0d1410a8521026a2a346cd8a7b14fe2a040e28125003a2ab407f805a826b00ac1be837b0e060bc400d8aa280af014c02b807d1b362a2c5468a7f150207142688491003a2d443768b3b026a298c1c183a300c604046cf41359a662d54544405780ea014c015837d09522ae45548aa3038a13445a8801b03da1bc437a84ab0b261a0c3508ab700ae298c1a68223044a08040c98bc50086044c05880ed0269015e5548ab9038a13445a886f50d421bb459d849100560dec1bb801b15722aa424883c707922ad428a8057089a0fc423f8043157a064c1a9822480af17842f3853f1355014e02981bd00560df41bd870d197e02ac0c68345042a14840fc805703f62ab65318d9b1516049436a8383951a2a04544849101ea102c23a8383183d1b561d18d7480af015c53d41f980560df41bd870305e2006c0fc4053837a00ac1be84a900a607b403a8d9b15162a345478a81099e080c1d48b510a221b5437641ed95722aec55484d304062d4437685930daa2ab455b405380a607b403a81f900560df425681bd06f62ae455484d116a21bb437a859307c20f6459d86a1156e37045808213017e2f1408d8a989b83006c0de802b06de010c0c98161034608841008089181e2f1228ac103017e2a620f6c07d00af07b453f405383f601d4029805500ae14526dfcc130bb21c12609c44f089a0f34382451594c606f40158a8d09a22a045a886f50d421bc434986ed1676366c54581f706fa12ac1b7851502b612745b280170ae60d3460982231512080422887150192367a28aca8d00560df425584d1092236fc6cd8a8b06ee14fc28a8b51078e2274378869318262a2423f87050bb211326dfc49101da24226dec0f1026d36ee1a881369b73007c00d8bb0849f082c038833b049d32060b68c8098a300146284db784ae096c0bb4db59b2203440438c6295df007c5774ca3804e328a5fbc11d17ee2cc26d9c38f073a141a014c029183136c62c6858f00560e02274c3a10a0613a42844daf834a01126d6c1e90bd2140a6d5c46308ce10026d4c58d0701069603c8cbf04161c341d7852d003e06941be837b0aa602ac5994da786de007c5d887029b4b07a469c41b7827a06da62cc3a118b1368e0798c349b430e84280839d089135de1c58d7697a714dc1d9820f09aa2f4a6cfca7d017e2a2a6cec40f0d5d366e2c98a84845f08bc0374c918816134c6484d99833e360a6cbc40d08162b426cac40f022a03026c9c25704b20c9a6c8c25d04b2034261bc1d5186e2d0a625c4211895363e1c78d8d873a14226c5c57716f136261ec855c9b0f002400a816e9b0b0ecc0394d8384ca05c26c0c38b072e1422136c57b04d935fe2a38555094535f66b283809af70f2c2284d658b1e02ac1494ccb864603141944c1587523052577c07900dd0bc600c8aee81d3070407442db85e20b6a64ac025199531060e18c4087570eac64a4563874a359214ec29d0ac5347600d8d1c9a830cd46a04b27875a2c9a610c0751841334e1d18cd299870cd46614727876a1c9a50ec0e3143935e61d98123068e01ca699c3a31a65352e1898d4a99cf0ab46734cbb8aee32ea6bbc3970a0d34e61d08d389aeb105c44e4d7385520daa6b8c5e91acd35be2bd849c971b2e342924d6d8cc632b26b5cb95195935a61d085e91ace0494583c411160d359e20b810308a135960f9805e9ac711d42058cd89ac32c040214cd5803e006402e8c21071633526afc3ab073d10de21b839e8863102c2184bcf86e22f3a642c0050012321205fc0d7017d35760f88508812b035c04a4d5b88c6183a219c40b086535662058c908a5b007c03c8cce8a4f14b41cb85269aaf12741d083ce9a9f168c2e24a958aca353a272c4e51529355622c83d29aa715f41374d5189c2170a6a7c4e10b460b9c2e142a7854e33c26a6c7010b01158e2b182629a970aa42bb826c98df158c6374d49868e18425a9c33f05a506e619f852a81872d4c59d81b9036a0e1c00080c29a8f16042e28d458dd21c226a1c5e1089d35062d285f892ff14cc4bf42ab855615ec0b282709a7f0abc5bc4d3d855e15c41364d3b867e256a69cc5e90a0d2d5e39f8016809f088c5ab804e9a6f15b42cd40e9881a0afc0748ac9198934d615b82929a6704146974d31827a2d12697c01d03da018a696c2b106d533162698cc4834f0a340d34d2b80fa32fa694c2ad04d5349e1cd8016999f) (q (ReplayFast.packedGroup 6 0x1412713c525171a300a712c35316112d6e28d8b5a982330440b94e238a3e0d1c3064e21800a002c0204e1f801a001c0204e1d9416387470dc61f1c35387630b8a0c9c37189451e4e198c322812367c6170c3a281a290c6cf06ed1226290818d091119b63368cac9c2f01d46904bdf8bba2f7a70ac1111991357e20e836f1abd384e6bf85009c2307cc6c2c5df19d91aee07f8d2e85f7007c6c240c3857e030c35d82fa8917062424584b28df306fc37c48e58c961b62170cd770a550b6e17082db11ca236c16c88dc91cb0bac16f88e48143027c050806c9c1f3734443448d89ae1232706c06f068a01b2638c01b18e2010a705c3a10bba33b2704c3c1014e02226a1c47f1a85381e0e18b5e9c0b0cf419b85b89c0700ac1d7837c9c030a0c13b81af04b6095c00e81f102dd32d626a83a1196937fe0d4803c9bfb01e40244df7850609dc12d8df68d1b2d14101868d044137ee38485808c27184c3284071876a01c45984bc1896614ba038cbc100e137e610b80489bef095c0d7816e939f0bbc16e89ce83c7078c6d74df5827a05426f9c019184536be0d08dae9be30e846344def8c0211f432b4ded841e0ed426a85330a51308e12d825d06de308a02bc41d00ad37ae47a82e311c937960818de49bd31acc5cf80b90211379e0f98baa9bcb105c6c84d93820a17a40f98d9298c30e8463085e30a05066601583af074e06640cf8c87045937161148714891312242584da18af61572691cb1b08ea2c8268cc3490e29307603c8a7b01d63072651c3d91945332e1ca84509947021c6f24c89855a3712642c46d07d211ba5d3c11d00e50e5e1cb847b07ae2e9a4e2c41d023a271259fc537167d306629b847f0bba0e846d08cb10a01077e1d081de97cf17a45834b3f8bba140a116c073045a01b2581c115017e103c6654785822a1e12577c3a51605291620e811d019927860898d1884170e8c64c8417020232120f3c57704e506de6318dda834b1e7c0a587a8833b03b4130809281c3103c07082bf027a134c0e38d2317cd0546130815080f301e40ce8b3f17c20694570419d967e06dc5514079948a006403c801f008206940ce803f14ce079c1058a691601079e5778a45003201e400f8041034a2c3c24b814506da00fc037838b00be079c11d8d2914c609844f04b638766328a522c1b7191201e402280b50166007c0db8a4b14922d8c60c4a43948a290c1494daf803637526b4cc9f15612bbe64681b715de32260d28ab095df3224577820b040e32340db8079008a292c5248b00999719d4373846099130ebc64681b715612d8e1d78ab0967b0ca46658108967310f4284452d87423222267c33b013e04920efc5e90a2906de0ef820b040e080459f801f00f214b459c8b1115c203040db41df967e007c03c852d00de32fc03583b316222b84586849501d6077c58780c109a604f45ca805108622c2c3358667159a1a1c364811b022e05441bb8261078e35a453141df83be133a0dbc0eb00a22cf40db4b39874e0ebc6d7837d0aa62c02267c4cf16710e1e23c8b1483772d8c4d240c183922b8205ec0bd018200041c381ba959703640788aca9bcb0f2c1e2430982e231441844de3833e06641494de18602034a6efc27310a937761ce8450958707245614ddb8bd20e8428444e98bd213a26ecc33d0a55375e0788a629b8f08246e34dd584ae096c0b74dd3876604740364dc7841a0a4a60dc2571b8d16f60158199095a306a17ec5bd06a20bf26e8c09f016d37362fa88750c3e18844414d9983c236625cacb9516bd30fe0f0824a982f09844614bf78af609ba1bfc02506fd0c2618480d097db00b464e4b919896034a591c2bf01ca030c61f4af786de22742958cb5082a2fb2573c3cd17211b0606c8115026d145620b8103089d10c606f8d9d187d07b623a843083b710745fb405383462cca024c1db15ee014c0e881db00a607b457b804915b6125c0758c1715ed012607580510cc62cec33586f3009229845408c9f15ea02fc562851515f2133c5a841ed95e2076e02981ed03b62a32350c33706061b02254cc0f0e2907b60298dcd193e1a840ed8b1d16460ea41d7801f06fa12a45d481ed0cd51a8602981db00a637343508ae715a70754390c4950e411a8664f8b1d074e012428a8c4d15a61a843314dcf86e6050400b4dcd80a6076c5874dcb84ca0a4a484c4c7121137261f383fc9b8f0aa41494c2f881a30ba6cec3a91b3930962698203027a1a1461246d780021b5a33ec6ed0cfa30b2376c40d07921bb237cc20309a604f436b46d18da21be26e2cd5316f215dc2264cd58b121012381c33904291a0606d87030d0219d466a4dc38c9e0da26e0c33d0c211afe35f82fc9b6316d41684d9f822a103c2304d9b895a0e026bac0db19ab0afc6ca4c978282123263cc2bf01b62392632c3dd0701307e30285b884470d3410181c10445304618d817485130a2464b4c0b981602f2602c083002d2f8e12b825b02e905e6300817897bb131c4474bc58346066c1494b9b813e0a4a381c1150e0507b637e81ec95bf0cfc10a44e38382138a0f6c4d303d914561d7801f06fa12b41bd83e106de36e400d85150086068c5998c0f02692ae62338654955b00440b7470381b62f72091c123026b084c38a405380a604d452043a7875e36c209ac0530b1a163c00f837f14d1) (ReplayFast.packedGroup 6 0xe4662681c312ed0de6037803b145d0b06327836a818303045584007855a28b4003828706c509b619982c08197353438e403985d2353a003c2ad12d6032c25b810712ce001c71e828b0d1628b443d8d53055a2e1401c864d071a0e3c1c882570ca21c642bd826d16e612141bc4039855a06a45b08039006a05940aa88a7098a1dbc00b48a78ed2005a326c0cb096e041c003864d0ca121fe43f8b2b121521fe43f88b7097222e243fc4c1098e241a326c2ad0af629945168b85019612dc08380070e322dec61d8ced06d101ae00f806a8b8315842b38916896f032c4b38a2d10f6354c32683a3096e32ec1378a2f06d2152c2b8857b1a52006c23f8b0718fa17041cc887f1c72056453188a7098a13244a1895505ce25d2453c8a7099626b451982e713e1229e4b4895105ce24fa43fc0251b9112de32680cb12ce0e8c25b4879854a33c2420c6230c32246238cce1b1179194632884c918ad194648584cb116d193615680cb021638ec61080b6896f0ab405b8b790af615c42a48d29003a1704031805d02b200c471c836f096d032e71e833b145a21ec6a980cb07220e7406780d3197609bc517800506d215ec6948c7d0222170462889bf1c41032e71e833b1c7621ec065838b071e2fe2258c85f098a216a065ce3b0d1628b46a980cb197609bc51783690ae215ec694864d0ca212c40888d5d199a14e2326ca2d019628bc694826f0af6006c2b883690c9e11fc0888cdd0b83057c683805e896f12cc4b144b1882e1122065ca2d096e370c1568e3d06762de42bd8571000e1a2c06583951a0e12c4323845b1152131445344b1923213144864395906a209c22d883e819721ec71e833b019e0e54065800b055a2de42bd85491aa6021c20b8b85199228b432686e30b820da467284b08e1f1c3c6a045c194c62c542e08b1c8c9b0ab45bc85711aa60ff2323c90311fe131c45a44b79c7621ec71e833b019e0e54065800b055a2de42bd85710a922e143458a2d0a560da432883f1096d001e71e833b1c761a2c516887b055a035442083690c9e193400380cb019e2de41f8800b072a0e742a4857b0a5612de1bd84b7039f2a745154007908228b41b486470c9e035471d868b1aa60ab44b381cf10f20e6c1c8871900c6000c0038e388e331c646944879855a354c516868b1c7621041b4864f0c8e073c43f896d14ca2a4c23f887895270e94280496d80920e94283487f945a137c0244719855a2994516884106d2193c326815f19b9073e06a84e517e207ec29581cf188a29941d0850683f70e2c66541cf83f621fc53181cf01b625b438c80f1152525b60788a9e90ff25b4531487990f203d4531487994c6036c56c484982821572420ce3d067638ec345887b055a2de42b88d29016e006c2a58d53108200c41fe88490e2a1bea424c0d5191234a466484a112ce13940318159002e0e4c1cc846c908334a415680b70036035464488411992128402e84e4908334a415680b7003603545bc85710a96354c420805d00b60e341c78159019e259c71c80251819210606a8e330196033c005839500dd10a606a8879085112861c5838f08d9116625084591092115c420445988b2116c43f4e3d855a28b41b14e3b945a0ab419c83629c730ab400b8d29003602da591c1cd164538de19d812483170ce40c58c1a92cf0ab44b34e358c3a246a6cdc02f075a366a48ac623122938ce06a8c8909c92b2e09f817292db2b2c4b64ddd8c962dd25f8c3911bb921f65f88a6287a711741e944a1910e21f422e884286ff0dfc1bd83ad094138c62c4858b0ca10de61bc8d3492d715c45bc4911922212fc265896a9c3b244c48788ba9c3712fc26588b89a6b0f142dc855c946b13b424e468b8b160cf460d4197854a065c345858092df0ce42c6818d1835244651a84c312dd22f645e84c312212a7625d8d34945f0ab405b48fd91fa206a516c2ad00f202da4b6c0db1539259e5bc854b0111258e4b184bb099213144b6496392c612fc261896692c7258c2658a2c945728ac25f8a2e9a6b131451a4b2b922212f445e496585ce298a47ec4c70f2923ee4b28b2b145d23e6216842b0fd521e6216842b10f12296283849c9147228c45288fb08ba2412452c45b08b223f2451c8a51146115c455487b855a0cdc5bc8547059920ce2148835084e20ca214c83d10f610a444245c18b8203ec1e488f88dc70df41f3426d990209b20d3c2b71a0e00ec0d344dd89ba0e7a336c66d0dc52f4628d87149697006403a805e95930ed400f8bb9007e010470680a11a6916be2d7860a95570f2466c4aa18afa05da503c3b51695277e2ee844c93a3277c16b8a069397027c231812492cb272c4b284b912d5272e26384c11455268e03a8da68b930e8c4a645c7879a2c1a2a0c0450082008c58042f984262cc20dacbd1159206d217ac5c70a821722172c2e505be0bdc17a88ea85cb0b9446d82f913a10b9617382e511c5267e17b82e71395248e5558aa0924324844cf892308ba26a2490c9a31242115c49349a388b2116c4d142d985b20bcc17589d0941738445058e1b141d38462fa8e1c8d9f187c3674d31837e34c2246c4990919239615a88e49a2f0e947084ca3883e328a463c18f118d2f8e5f18d169c5f16bc1cf469780ee1a5a716cdfd1c5701d45ae448d828212ac2464c53999e00ac6294e2983e2)))) (q (q (ReplayFast.packedGroup 6 0xc4417f8313055a2db41f880b702da08641ca8db302f62e1c05d80ce872b1274014807f090a24421abc35701ae290a1bccb870902107466480d106760b8471043338052121401c82ad16da0fc405b816d118e30ec259851908a50b86124836a854b032c01c83f70052001c187831105fe0c4c156825716da0fc405b815d02da08641528b870902107466480d10676002c0c88c1a854b2fc40fd80e301be150419e83570a5e14f210cc05b00f62614031836b0a8a12020bdcbf11a71032e03f800706220ab401c817b032e032a0bdc007062205ec4578007062201fc26588d882f705ec01c807f000e0c4417f8313055a086441484cb10750866152836b067a0ccc10c82e086672bec19984cb117e185c46042a584920a92199c1b311d10b860d988b2854b244c26588ba82f701fc003830f062205ec45684cb11a108ce19c823106d5065e19c823306d505ee03f8007061e0c4c0bd8945099626d20bdc07f000e0c3c0cb817b135e0a941f889a0854b01fc003830f055a00e417f89890b460b8416a833306760a941b54333936e249413686b50db60f4a170cba3054b092442f417b800e0c3c17f817b099624ea0bdc1970ace10b4003830f05fe0b5415685a30996250415289470c2e05ec66087170d661c8c17042a597460924425419787ee001c187893d07ee001c187807f099626720bdc93b072a247205dc0e3016d00e605d80390c9e0fdc03f8007062605ec51c842d143105ee05d80390c9e001c1fb830f05fe0c4c0bd896f032e10b425f8a16832f193c25f8a3682f705ec21689b1138e06cc4fb417b9336270c0d989ec8177193c003830f06220bfc47388cf017606cc46b40bb800e0c44327807f122600a44b7890f055622ea01cc64f000e0c4417f80bb11ce02ec19980390c9e01fc00383110366235c065c96f1c3902ee003861505aa02ec06583790ace05ec2d18d4f0e3a1c5c38086b30e4609b431d864f0c2a01fc00382d5032e24c41708a3a832f1854152417b81960de42b380bb0072193c00383590c2a01fc01482ff055a10a42c6896f183605ec5b681450aca065c4fa4565843226f2214c9f313e90de6327800705fe0c4c4fb864f0c2a0de435987230852001c189863b0c9e28f2214c00706260b542d2826d1986350405c84551c6e24ca1bcc0cb0176193c003861500fe0c4c383887914710a9615285808197193c00383f70626286c32783f7000e0bfc4f680bb0c9e0fdc03f8a19000e185416a82a50abe032c6a740bb8666193c1fb80bb12b90cce15580288177001c17f831305aa02ea170ccc31a8202e422a8e36817718ec327861508fa254c17080b9017638dc48f42e192e6330c2d286b90e3e33044b840398c76193c003861507ee0c3c18882ff06260b5423f82e1119e266c5c380b9130e26c44d9803919c2330a01cc56700710b86156802905562f8405b40b1867a183a03fc029055a0aac05b8be100fd024e19e863506d501fe0038029055a2db415583f907f60fcc05b833300620de41888313089a05b40ae857b11ca162418782ff0162097c12b84291a0212646bb8db316ea0d6431a8c1b08d20b8403280cf170e228c559804b0cce2fa4049807f1a69024e693807f80fe024a170cb67095e1354170433382da0aac2c482570666150201ac01b006915161c7838b06760cf423744b1838a248a02dc01900b511666a28d4e807300e4660859f131910a66fe807c80d70cec19c806a872b168c1368ce100710de61af8b7486670d645ba4029945a00a402442c18732005a071c33b00f20daa01bc1c3124500d60cd8aca8053001c18783110626363c01484e907420fdc2274029800e0c441878a2f006e00a401a403780322eaa014c2ad000e0c4c17f8311061e00a45178d8f1b02140c06880cf00160cec60d854504e201e4628836b06f214c410a4035806e095c156800706260bfc188830f00521a2c6c78d8105aa038c01a82c1104e0e5441e882f106e20ac41f88350b460ccc2b286191aa21c942fc42c1806a001c517803b06260c3c28183111bba194201ac257055a001c189830f1b02363c014868b145e00dc07185031bba00d401d896312de037a01ac00706260c3c014868b006e095c1568d811b1e00d4071c33b1aca11a40924035800e0c4c18780290d1600dc32680e318360d641ab803481c7163c22c8a5114f2039c52c40df806201ca01bc00706260c3c281864f00521a2c6c78d81006e28bc014800706260c3c28182ad18360b042a28249048a038c1384035800e0c4c18785031bba28bc17f83110052363c0678d1510f6037c00d80e3006a055400b81859c1202241de83fc81c7006c5f9804081bf0ab467381a901bd00de19d8ba1090100a612b82ad000e0c4c1878d81006e140c124802881bf10a406f84b115862a6a014c28f005100de0c28007061e0ab407180b7006e2b2c673800706260c3c28182ad050e038c1b58311016e00dc5d581850c9613a432880eb01de2ad2214c4291065037e422884301be33ea071c8a7145d037e07180df157d210e4218847017620d4311883c908f21bc311886a9087210c3118846908b20ec43680bb1089229e003830f050e0ab41478257008e0c4c2818ddd030a3604037896f12c521ee1c6839b0a1119366c084a11b1a11b225bc3bd079d06160038313061e36040c1818506f1) (q (ReplayFast.packedGroup 6 0x216e1cd8399056a38141b34853903a206c31287e0909f207c30d881c909b0afc05e484b85621b6a376c6ed012a04ac6164835873220d2423c4c10e8d1bc61cc83930de121161b78b12908715f4139453b87360e340f4853a907f0dbc54244dd8766106c26e416982b205a400b483d84fa2e7241dcdeb05ae0bbc4754837882e37c241ac013019a0c2c069483384ba31b2417c607194d097612e80871a3520a63b0811110711d860768760887719945b98524886710cc21d801b151110ce00d801d000616ec2478b550d961a4c1e48a85193a29ec54580f9086513ae20c8d1a8887106c68d443b8036002427584f910520e7c21b8a3f087612642b984430e0a16241fe482980360ebc54245ef980616ae14384b31719110e2c785ab088510b627a863d0bdd0ade15b842c904f0ac41228ba28f5b15b424e47ab8f7618943dc479d8346006c0228e1f055a05ba3b0c0eb01de2aba3aec02118091c962af86230b011b6e19c86da8e330c445c146418c82114a38bcce304c51b8e06282d28dbb315423046db84560daa253c447094d0a16062834105091b160af8d1e846f0ac411b83628d730aa418783628d6734dc28145878ada23921eac56f08a509d62c382750dba0f52354cc7500e51a46048808d0e9919ce2a384528ccb14940c6852a8a9f122c2598373002d12c62ee83a10a6e079460c85071b66126c63183cb195500de25880370d8a2a922a6c54f0a9919361ff8ba50809192e2c78cd48c2713541d083b519be2f3c3828a06885b060c21641b783de06da2f5ca1f1442189450145c1895634922d2c5170ca9038e1e380e28acb289c51486251411156e2998cb88aa70b5459b82da8aa30c8c4c18a628a9f153c4cb86171329153e30f861b136915364dc89990c4a26da0bdc5e902f5150615482b102e914ee28a8506870b064c10f83850f5e1eb45ad84c10f5514e628a81ef10f514662e585d7179d14562e985e5179d13a608284e8829f12540a740a381461b8a273c41d0199136e1018220897319cc50e4443877e346a1bec37d12321884481437d8c3e18a4482424f9c1a0492017c02f095a0df2126c5d30ab9009e0378027049a093c6f14437888610da24fc3470b4e32dc5b485ed196a17aa249c55f1a8d0f4e2b083d30d521602229c2b50db1037e06f807c88830d14614442d868a2e6a214c56905de098a1cac31d16f90e46220848086f315c469f43598ae20abc13840ad815a33aa186ccef000d0a161868ca484b716bc5c4850681c7123c071423b85060a0413b82851486037452641e381e6036452b41cb947e01e452f40bb88fa2eda03fc0d30211016e02d80bb038601fc52f40bb817629bc03f805b038a297a05dc0bb00fe292452d80cb96ba01d470040bb80fe016c0df8a5e80ff016c03f80bb14b607245248c8d147d02ee03f805b14de072c52d407f80b606f46d78a3e80b7016c03c8a3e80f725643ce861b0c4a189c513405b80b601ec0c9828304ee06bc52f8a7105060a0400f820304421a6c3328baf1492006403a82150e662ec203dca5f00f6016c51f807f0a7101ee52f805b0a72016c538805b0aa60a0c1408203042a24dc4a584f10976252202dca3f04b6032c537855b050602ec6f984b30a9a09dc52f807b0a6a078c36c849f14b6124c444885b111a08ec260805a84b7096c05d43338e960a9630f874684b7085c00c828304ee007c03a8dfd17622d7403f81a90e5d02ee05d80cb1bfa28fa065c53314bd02ee6fc853114ea292451f807f06a60e4203fc25b04ae064c0ca8a5b00362e040b7405b90a6213c25c884c806312fc406402988ce0d24055860f0aae0f9a011c883110a185c4434007945e008c03f8029000e0c4417f83130062016c065801f0176059430a857b05aa004c1c683991a860d5c0688b8706661d943b787710ec21d742e08879084e116205dc01f000e032c014816d02ba059402d802300fe15ec1888313002e02ec2c6854f0aa202241528d570a2a0d64075871886b3163452780ef0e310a962c783fc8177032c014815d02da007c00b800700620d64156831305fe0c44187802900fe008c1af80cb003e05b40ae81650af6095c0208185010e0a942aa8499017601946458cc90a72184a152c185010e01042ae8421019e0d7c03282a5174616e427384db0a710a9615284cb0d22254c0d98940854b1a444d781b313e907ee1b984a280b7001c187831100ea016a018c0790061038e5cc8376817715ec12b8ca1017500c60718031055a08cc00380cb005215ec18882ff06260dac145833b067a08640fd83bd054a0222071c2ad01c50d5e1b8838d089e0f3a199c76719010bc6480891512250a9619d82f1079d08660b6815d0af6095c10c41fb804601fc1fe81fb005108666408d27058200e20fdc03101be1c5417d839307ce0f0464040e380f201ac1b540cb80520ab45b640bb84ae306c0238190807316e45e7402380520aac05d8029004613bc1568039032e032c1fb800706220bfc1898b6d016e0ccc63582a506f20a2c1478d6706d603ac1ab40238176032c01c8029000e0c3c18882ff055a008c5b683f1016e05b410c83788047001c17f82ad007202ec0cb83f706260c445f881fb019600a45b680b7066605b469980e301be0bc402080eb00461a2c1ab852f0a7502ee065803907ee00a42bd8007061e) (ReplayFast.packedGroup 6 0x2e8c413823f02ea1e2c0d28ae0824f0924397409b811a00a43f3809b0fc2037c45b87dd09761f7a04dc0290fc6211404687e710a622dc0d8409989e2058c1b6408d805221142fa808d121e081430b87e305c2211430b82a101320cdc3e5836906d60c04159817f0edd026642286170f96167c2c1800f07261f5419a82a106d2026418a876f01361e5c158819711720daa04dc2e304a60a6414a87b902fa098c1b5833b0f0209b435a86ad024e024404d87570fe60fb43fd4295832e098e159817f81161d5a04cc8450c2e1f54150883d0f960b8c19a856904a6167c2c1837106de1ebc19687b9067223940cb881504f60a5415882b304c608543cb87570d4614340bf87230bf6198422a809907ce1fea196c8450c2e1edc3d74263852a0ac413181470f2d0b860468029108a081430b87e30bea243c14f87d505c20c441b4823f12ca1eba170c2a9108a185c3b782a106d620f419d80070f02049c3ab42a184921d1a14fc2a9066e0bfc1b3427587360e6414583370071081601487e5108a02342fa890f04ea081414f427584ea205c046886e853f00a43f28845011a17d4487805b07360e641b882b1048a06a429f836b06d20a2c19b853884eb023401487e5108a17d4487837306de12cc102c749050e09ec170408d8bea0814046825584ae0952046c845011a09d41fa87f1123a1f2213ac81d0c322002046c0df011a037c02d82050bea211430c82750ffa09541fd80df0f8a0fd44464275908a1864102837504ea0f543f5427587ea0dcc1b784c90f162e4c25d87ee84ab16241cd83990ae22f3c2dc82ff06f108162fa8029108a1f6c1fa87e10fae037c1ba87dc805321141a580290bea186c3ed88d7109e0fd406f81818fea0dd44074029805206044108845069608142658882840b2084422837306de2e4c0d8c4bf10f10606014818101be20720c0c029011b203c1ba87f50ade166c47e4029908a189c04680290302081440289311c46151c2cd81b0840b0604046802907ea081415088e5046a0fbc1a3851f1c46262c30885470b6611541fd859b013e0cbc13a878b0fde1d443f482550fa109d61ba879110121d4c3fc87d304ab0a7c0bf809904aa09d2150c12f040b0fec06f87f10eaa023c5ba87c8830302340148845030208141fa82a1065a213c06f8234865b0e6c1c9836f13160cb45bb80df0a510cb60978517065a0dd41dbc79109862022196c8a30fdd0a8669b82350f82151c2cd423590220dd43fb4205908a189c1028845126220140d8c2350ffa037e06f81b0846b1e3c45b84bd0ffd081669b859b0ffa15bc1ba87ea836334dc4444181801e0e4c03940df89e21eb205cc7a906ea1e9204fc77d06ea1dea014c8450c4a0d2c00783930ede214c46b8029013e1f542d98e2300e5027e01488450696189404f88bd108a037c05c88450696214c3a382350a7902e61a58853072602e206fc8d70696214c1c9851f01731eac3a380b903661eba05cc24100aa037a04fc8450c4a00a409487808053211446b88bf0696214c312836f0692231c47f8463005232f4286851f0faa183c3fd88790b0a1eac19682550b460b740c0809f0eae0a8404c86b103661ebc05c83910fe502e63128567076e150c04784830f9620340b58d7e813f21141a58853117e235c2318349197a21e40c0880b013e02e45cf89150d6e341c0d88883043a0812405c34913951f061a48d5a84e30dd43fe412f90160dd43f8408d8f822dd406a88450c4a0d2c45f88d7124a04bc48687f3011a22f4138857b055b0dd44064271855a03541c6826f04e234bc5c3490d86e215f41e7412f81aa211445f8399071a11441fb812f0ead1f0606a88450c4e1f04486869107f61f0c04887ea8f8318941a588bf0f96022c04888bd07ee1fca348c6910f82022c3a8490d87ea24323edc8050fce1f9430c87da923f247c3f0493387320e3422783f508a124c640e862710010d661ac8d2f06f1201e4038c06924b0e6400980d111fe033246bc8d70c4a187c41245a78b16169c02d8bce92470dcc6b747ad86e61eb2442c015001222140bb48079246201c30f8802924718a43108822923f207c3108800923b023c1fd875492331ff4314880c922b003c1c9806d00de147c4c544a586e615b4252490f9036207c30b881c921b0e642b7835692170c4c5a7490787360e4c482c3391bb1240e1c6800900ba08f403148ff88c61aaa45bc37306de22da423c8470e8523f63cc84c9101d23ae47e880a91d30dcc00a800906da1274134816e91cf15d41e748e586e60dbc28d8b2c834b06940a381490f89201647288250c422012472c6270c36201a45fc8bf104218a440248d987360e341b985070a0207bc44348d79046186c41048c7908a22fc312861b1316208a460c79505621f8245fc6250c4e200a45ec7570c4a1d3a29cc5b91a3614e245cc33b00e522de28b84ae86cb09ec1b248b58992132c40648af86e60dbc4048b930f2122b62c585a7179d10a614b842891530e6c1c988a7904e0ac40cb852e806312ec01848a389761fb2446c7ed011e1d4a3dbc1b30fa91eae3d587b69107220c3cc4847908e1cba444c373002a002428588878ada128a442cd3702dd130640d881309821e5243cc879102d220e3c486250f2d21e640a86250fbd21be41084c10f3121b6580897c90bf207c40d861f0fc1))) (q (ReplayFast.packedGroup 6 0xfbc04583750e81022e19a805d108a0a943a2803f0ae6022a0f1c3c70e8a0174252840280bf0dcc51a405d806e00fc3218744806f00dc39c80150012003c0098b5700ba00fc0f1862909c1017602e803f045e111c39d837306e221142ec85cd00be1cd414b823f05ae1cdc12c828515ba1574396874b0b1e162439e83d30e8d08fe01f805d0bc2298a117c05d007e0e641c6872b089615d412288450bc2017c39a82ed14c5017e01f805d0b9a17642f0837306e2095c2ae827f1b15017601f8009071a08bc02f805d063e0e6400a8371001e0e4c009836f16ae1d1427a842d053a1d1c30a862f047e1cd415b8c6f0b5a0a1438384a70e5a11b45b5873b1aaa1bec39e423f845e1d1401f838d0012017402f829d0c5e1d2c01b8739063e10b43a3861509ea0054009800f16ae15dc65d84c10be21ca439d859d05c20a9a117c03f047e08bc2b58245108a18f43a2422f802a004c004800f16ae00dc39c8217007e1d1c314884506621cd412b8577115a19641178298866300dc39c87470c5200fc63787110d8604b41aa872d0e6e0a14098872a865b0afc56242b7802a0024007801316ae1d1c3a58737056e1cd43878c6e86071ebc3d987a50eea1e9c15183d285c30cc43838723056e17e214ec31f0e1508fe21f823f048b078c39f423f908a08fc01f87450c7a1d1a11fc43f048a08fc42242458b2200dc01f8807060622b43148244847f00fc11f8037065a14d465d873f0e72185401f82a3025a1cec39a8cf10e5a1c2414286a50e6e0b5c14e814502220c7c2ef82e0887f00fc2b5843f0e8e1cfc42280370c521ce221fc23f007e176c0884335806e1ce2181c037007e201c456805b1001091602d87e0847f00dc00a8009001e004c39c872b02622d5a0f1c0370e7200fc31087450117169c3a54037807e0cd439d85750a721cac045838d0012017411f8303062e1cdc39881e308b600dc1b5833903661cca01bc317062609fc15885151b0e00da0f1c53900260e6401f830301a2022c1c6800900ba09dc140836b0bc2078a11fc37306e20da411f82450aba09dc22a424584fe0a2c1b1408b807e115c045423f8732004c2d685cd0acd022e10b803f0396150c2ba88ad0e9610fc3a28245047e00fc2a18845001214e400a861d0e8e0fe42858d4b0e521cd4045872a887f1cfc01f8371087e150a2b3c0d109c910fe21f88e68a870cd439d4539866a00fc39d85358aea1302274c575115913061b88447079d120e1b98371098223ac2c684830ae62dba241c37306de120c25744e18ad61d1a19ac745007e0dcc19a84bb8ae628d219ac3c708b612943a38335098e1d02252c0df0291116e01f84578c8a1d1215bc2b708b50cd639783350e8a00fc12286450a790cd6397803f06e60dbc19a8b930c8a22a219ac72f0906241c19a82b1007e18c41b5433587360dcc1c9836f048a08ac19a445585020d8a01fc03f107e00240078040856f115422b82b70e7909d613a879888b7116c396448387360024007839300260dbc332854f0a490f561b9837104ae36821dbc7a305de1e7a01fc03f0e890cd65c98528807f00fc3a4432f84fa342215bc37106de02ac1f340a38ad2157c3e5403f866a0dcc1b78b9300b617d41cd8009001e0e4c1b78743107e00fc19780a3056e14bc399850f1621028e2fa8371001e0e4c1b7872d0de2028c39e845d16190cbe2c4832e872f00c445784c510290dfe3b784bf0ed50cd6014837306de2e4c3a5863306690cb600a8009001e004c19643358e860cbe25f8746865b1ce45ab81330e510b8601b87308543026c1b8836f01560f9c23e8ab8811b00a40468824853f0e6c1c6837304e215b40b188a4845f003c1c9822e853316441b9836f0a6a12bc423429585de0b743de42758f0e0bbc3c4427186e6221a0cbc413032d09b619e8274847707cc27441e383c608ea131c3a51ab90956012837e84a70bcc4cf4235875a1702049c2b50125027604e8966840b15ac320402f875a00ba014c5bb005107861d68af683630e3c6df41a5882635ea0cbc557072d05fe1ce8db482fb15e46ab403986e60dbc5c94029807205f440d817d0052132c3ca4029813600a40cb817f001e0e4c12186db00dd065e04d808d103e0cf4014836b02ff132c460417d8072026c046837306de05f44138b93104612fc40c417d807205f445b817f0f2e12fc3c9417f916e132c261881482fb00e4046882309961e6a01cc09b011a0ad401c83f502fa037c11a8ba3049205220bec03907ea026c15a8589011a05f442d836705020cf45e7856d046905f601c83f5013602340be82550fee1f3c1fd808f0eb505f604d8039056a024c2c48217039614ec1fa817d0f5a05220bec09b056a00e40078393046601cc33987c082931d041ba873a8073026c1ea803901360ad4046881f0126162419e8367042e072c29d8399071a112409784a503c222142b6839906e60dc40098add0e3203444818b870ed9049e13887ea8073026c15a80df02fa00e45d188270292049a01cc0df00b6162404d808d07360e6411a87cf0ade0a7c01c41498326026c4228399071a0054004800f00260cf45d18367047e092443d817316ae1cd43a0873106220524270844f08f22bb20bec09b01be02340be83c706ea08d441388b7076d05f604d808d08a6097c06f82b5002a00241b7856f046a) (q (ReplayFast.packedGroup 6 0x2e1a04cc0310ae2095c2c4838d06e61dc401481f9093a243415b408b86f200c202fc03100be0de4018858904ae0dcc1b885710aba0e6c1cc838d07260dbc28a8bd70a12141c247858701be1924192844f057a071202fc0310b12095c1b983710ae215741cd839906f214541878305013616e431988d8807f0e341ac803186e600c402f808b013212ec01f4099806e09041238537013d00fe04c808b00b6017c30a8031007e00dc1c68373002a0024007836f0352012441f84f119da010c534816f095e128c570857903c619541f8814700ca06440b58b0101820d042a8416b871a2d2a0a3c1a702d60c0c0a384c30f8d078e004800f0086016c01b8399002a0dc41c9836f0c9e0ff437d846d06762c04032819083af03fc6f341a98062248c018857b0132022c02f803f07360e641c683730012003c1c9801306de13c46768a8514d2128c257804307aa08645fb830717ae379c6a18b8706fd0266045803106de017c0248a69006e2a1401d838d01320dcc5c9805b091e00fc1cd839900120dc40eb8c7d0806101c23e83e704fa0a340d48d1b0b7207ec0f180630ec20dfa0fdc2bd06de0b1c0e241e386de2a141c68b4b0221075e1cd8399071a0dcc1b88579079e07ec2ae81f908fe068c2dc8655060209b41b141c5961612e4566409f92460054004809e834f069c3c5416b8fc61f5c3ec87e702d61de20d3c7970f1a1e6c3b9816b929e0f4a045c08b1035017e018803f006e0dcc422808d0ae6017c42f805d02d6090c158836b06d20a2c28a849c82d700fc422805f10be0174241808c80bb09dc140805c80bf00c401f808d0ae6017a0a5c27f05160daa018c37306de22d40188397115e2e4c26287968293102c37c41318012003c093c36f00862a1205ccb87056d00fe01f808b007e206a045c37306de132c25f808b0f29028e12f82f7076d027e0b7836c81172e4c409403f80b600fc31c8029045e22dc1228817097e208201fc05b011618dc04d84e9048a078c01f408b853a022c04f82ef05ba028c3e5823f0fa9028e045829d013e0bbc16e82f3050a016c14b88450c5e0dcc1b780a3052a1e7c14c87b5043a09d45c982ce8147078c2c583d50b6635fc0b587a0813f022c02d829d052e21143178285013e028c05c82ab0546049c3b387c3026223e40a48dfb07321a9437484290b86125c3fe857906ad052647c805b0b160dcc1b8859d054904c663780910e121a94374814a824f0a7404f80b9024e04c43af412780b60a7414b82850116027c05c82ab0546052438486a5073221143178429024e10ac213876505420d5a093c14502921c2437480a3108a18bc02d858b06e60dc42e282f50b3a168426f855d024e0f1c1b6857e829710a42e282f50b42049a05cc08b013e028c02d829d052e0a1410b858b0172075c40187cb02961f542d98343025a1b8c3c0414b806e0cac2d181c5101a052c2e18d4f152a125c21287af085201546f486a2829700dc38e86a7085204cc0a2814b0eae069c3cb41c580b60dcc1b885790aba35fc0a284290cbe1c7c0e28d4e83af022c04f80a300b60a7414b82a30b0202e4045809f0146016c14e82970b160dcc1b887090dd2078c2bc855d0b3a17140e2c425079d049e57e86ef03ad02e6045809f0146016c14e8297108a18bc1b9837101720dd40e2857f024e0ab44eb8add084e052422c8330838b0a1414e808b013e02e402d8297042e00dc0e2871d0d4e1c0412c8429011e0514637875706da069c27883850f2d09663e187cb054605220e2c05b053a0a5c045809f017222dc12c88450c5e028c17a8d4f09be071415387cb059f12fc3e342a7871a0e6422484290d4a1c2401b836f15fe2a1c63784070faa00ec18588e884b3109c12c8802838b05141b640b98fe622dc25f87ee813f022c02d829d052e0a1415382e105da049c0e287f30546157c2c087090dd202e419885b3013d071615685610546160438486e901722cd4198859d013f0c1c167812d013d02e610b80370b46170c26f81c501720c6c4e943318fa20dd43e942ed908a162c1b983710afa1574486859d0bfe17f421282ed0546124a176c57d042e0054004880302661d5c1378ce7063630443d78be504361ee2170c29d05560a9c0f142b78eca0dd43b442a78116016c14e8297108a18bc2c58399071a22dc1ea859d054e113c15582a30abe09640a487090dd22cd42e2842b121a1d92155c80302621dba153c29d0af6022c14282a7056e09bc155831b0f2e087c3d742b7900604cc3ab42a78b160f542ce805b052e0a8c2af85810e121ba42e184df1245022e02d829d052e2114317808b10410a16142829d8fc622dc25f87de853300dc2d9871316a6019441a4285850a04cc14c8757116e205401b836f150a00ec26187968533016c14b8845053a0a62152c55d054315e40f1429d86e60dbc0f18b650a6e2bc20f1c4cb03c50a6602d8297025a211431788b707fa0a8425f877e852f22fc45684e90ae624641ba87eb0c521fca142c803116e096625f87fe848b15cc456423f8b160dcc1b885b315ba0f542be803e845f22d40f1c8b7072d0526422862f0e4a022e25f88b7102d01760e5821706d500fe15687f2806f1d1402e80370292022c39d874500b600fc2ba88ad066a0174199884482930fd4252408b878e00dc0f183fb011605220f1c03703c6) (ReplayFast.packedGroup 6 0x754633866b0d0e053a1fecb550dc22b1a1eacd9b05250f4e5b98526801b068400d800d10d90ede0238085002d0e7e0f78d82873713fc1ccc1b116f90e5e2e98422872703bc544436f87420dba1c6c4771b750e161d082730afa178c228437f81b622ca1bec1f31a71004e140801286eb04dc55e40e387421404071844886e70e8410e8415054614c424c849b0c250dc61d085e905d6038c280436f882e0872136c24904d9037e03a80de86db07bc1b44359822e046c01a8c0f178a360a1abc3b50a3e0c5c0374355838615321a1c03b0c990cd62a6821f142238645094333861a300a049c1b1012617b215ac6b906c60ad4198c175091623ea195c1a302ae0912190ca81032a29fa18fc01706370f0c0444317876a147c01f834917850c3e10e824909d50c361438b7317190c2e26c8ae6860b0b142dc430388220a5c1d983cb18c6064217bc37d11dd0bd60ec882a85db173463e42eb874235c2170c1ef1bb50b3e0f782ce85470e8429882a285a3001467a42a589b20a9202ec05d0a9d0b3e2988d0e859311fc4ef42b7874a2d2a157c07719a50ab626a8b3904390aae26a8249076214240c8831d0bca10644248176854f006403a83a50ac62fba152c41b0321062e1d98ba680430d24653400d801a00840c5816e817b19d434780bc85471354621412780ea049a061c20301850a8613a8afb06a2298a14fc3a3053b10441d98190853732c4224429980d608da14bc5e30b8d0a56154826a82a300040a84285800a32a213bc3a503d601dc6294275869a3892138c84b06d60cec038426d8762337c5a4819083db03d435f81ec82d30b0c0694009801205a212cc0090eb9092600484dc848f002421b40a9801202a2122c009088108fe004830c815b0024056422f8012127a10ec009140d07ee0048b4683f3002465a41e3801232020e2c0091b7106d60048c58836300242d441a98012320a0d3c009165d0646004839e82c300240b040178012005a0c7c65d1a61062614680071a39061e20e8de109cd06060428d1a82d70974069414783f206c42e68ae7089504c61a78990825f134c10181c101d2103436b4129857e04f40da4127801234841da8bbf003e00646248bb916ba32d4092827d014237fa06fc00918920e9450380c719f102e62db82d081470f0c68d409f838e37d204dcc870d5102661a782248127152c2114091880e018c202408d89a6080c3688c148117061c5b940638af22ff202fc40d176901760048189031e005a01fc009180638bc307403997ba222a01bccdd16e62442018c5a50cb500a619e82b50c6a0d9a00ac1830a51004e13b81cb042e0d8a007c445063e26fa004c031006e004c0148009011a026c049824910390026018856b002a004c004800f0b36049a00ac01300620fe401c8015007e13ec27a812e807f00dc046809b047a024a00ac03900620e6c1c680150ad615b42844039802600c401c803f013615ac00a403f80620fe4014858906e60dc402e855d0f5a15ac0c040398a8e005601882bb0db2004e1b7803114ce00fc2c4803707320e341b9800906e2003c54285950b3215742ce805f0a32018c138803900860fe463e801303de26fa009c58907360e3400a8009001e004c2838c5d02de18cc1838218807300c4138814509be0dbc5428615006e0e3401c816302ca00ec14f8ced0c66161c588808b0122209440b87e50eb2143c09487bb00ca1e0a048c037012202643e787c70e9a143c09487b500ca1dda04cc5690852338c2e140918f7e1d3c2b4829b0e2e170a045c08b0fca028c3df408b81161f3417587b081170bcc1db406386de00c4533858900be14641b983710b2a157401f803707360e641c685090a02090402a86330a6216e41858063020e003c1c980c505922f94039406380be0e6c1b7803114ce162428c838d0a1200fc1b983710b2a15741cc85010c6616e4185803702620fe463e89be80bf0dbc6fe8a84807f00c42c4837306e20dbc02f856b007e18f4533855d0a321734045849d025d00fe422803f00b6072c02e83530fc100fe04c803100be15ac01f8589006e0e641b983710026157445685ad01a202442ea87ad00c6027c19082410091027e422803100c6247c1fa812e80c700c42b5838d00120c5c031808b01710246018805f040a017c018856b115a211401f809100be0264018856b007e00dc00a80090b361eb40ba8a630aa609040fb40998062017c2b5803f0b120dcc1b8809f0aba145410280990b5a13d4060c2db14c5027e42283990012072c02e8d9114aa0d4c3b180db01b2298c6f38a4881332114018805f0ad600fc45682050123247c1fd83f50d221db202fc0310b1200dc02f8091011a026c19e82b501260174124853b06cd02460188589071a0dcc1b8836f0b2a299c2ae81f9011602445588099056e123c6b58b0a812300fc01885950b120e341b9836f14ce07e4045805f18d609c457082b7012212543f6405f807e00c42c4838d06e60dbc02f8b0f14ce16540fc849d01160adc04884910fd902461ba80910f8902661cd838d07262e1c5eb876081170dc41e7405f806200dc1b983710052023404d833d056a024c1b3823d0f5a0c9c0c0856f15b900fe018858904ae0dcc1b882af011600fc2e78b70807f00c42c4825706e60dc42b8855d07360e4c1c6808b17ae00fc02f80991266))))) (q (q (q (ReplayFast.packedGroup 6 0xeb401284410036308c00b80a318d1014e0f0802500b2006c02980c102ca2fdc02140c183c2016400d80530936123420284ef0732043c0604405875a0784012844100b2014c26a81c502c200bc1ddcb01075a0094220801b00861c6c0ab80ad1789030602c848d09360eb4012844109de016c17c84f1043a02e40604399875a00942208c2305f1078602c8053093600a424681e100b613bc1d382f91936014c0f084ef00b2126c1cc8b7902ba05b413e831f80560c7c10e439980a6078427684ef09e231a405c819914c5078608881e08637001455641e18636078200acb8b05620052179c8d311a2187446542e3875a01b47068436857321cc447861f112506e601782b882432244447862510e5014e014805302420da43b081110809048e27a84f3073205c2090c53100a620a2066c9e913b20b8c5064093805e0482029c0530636009438d83f3007604443b0865080a7135402981b909e60164066831b034622741d68d250a62016c179812301250bce0dc83ad00b2033418d81a3004a349428d84410336016c25441b9819a0c6c012871b075a349402c81a309aa07140b08cd682b30efc1dd840080a7044402940fb9c12005a004c05902b22f0c054800880a7014c298802906d206e41bc80530a620eb418d8029019a1b14692851701f615343b082cb14c60bcc48b861f12350b2e47b88f50c2e23ca07dcb0908aa03ec46684c511a106e618d80530a6200a41d683690ec206e4692851b17860b2c214c2dd14c506e602d83ad004a110402c81b90346066c6078bd11a4906e601280590036010a066c0590636006c012804280a7140c18d802500b2006c08880cd09aa014c0b0c3ad06fe04d2067c7130372256a066c15f0085014e02c8503003600942808bb3071e0eb4220848d00a600946388d011c120582029c0cf0e2610a429585250a8e019406682d10106014a067c0cf01a2045c5e282d0863700a403e400989ee002418d821c85bb20ec46d88e305ba237222bc9a7134a18944c8445595f60704584444f908238d448b441b8836307a093c3ad0a2e049a225c5650d9e289430d8a048883163c6d4443780b60eb465f8bb90a3635f21c9c87110c6086c42c42ef85de27444f742ef87260bbc17189e68727273416e89d4807300e442842f1875a148c17883b907010b5e4e789e305ae27da00ac32f002a06ba1bfc349068a14aa00acb3300290bc62ba8b6e85cb2af46b58b1a80530444014420d8cd21a0c6de402980420b9401440218a660eb410680210e290b9602c81e50a660b94281849b02ca2e0c13b42e59b162e140cf8277841e092a066cc4b019900a63b08a63042e072c02c81e50a660eb410780290e2a329c38982db05ca09dc1b342e584fa0d840928c0303da034216fc02d005e31ec38d42d99446287c30f8a0284a722ec484891281f703dc07d8abe833306644c1825313b60b7c4f541a7833e00b40d341ed89aa14cc66f81e5000a0044041808702de05dc68d819f1bc6371c417414f8a6608340a7419986960b644c1414f994e0cf412541219aca00b438d402980b214cc1d6820f194e1c4c38a83490b7a079410b81cb033218145e9812108c6092c67f80290d1636ac618814f03da2c2213bc2db0c6207b617288ce829f1d8408882f081bf09840f6405980b2037c5424059829e09dc1d28c69082a135436a805903e604142f48ddb01560b4c0a1c0ab04f20cdc5b6832881570c9c19282a916d9016653180df14fe053c13b83931502074c26a86d514fa0c840d581f9074a31a405c8bfb12760dfc01583ad00aa01645dc806d049e02a40558b2702850e4e10b81cb086d09de06f8a8914fe053c1d28c69081209dc68b8393152211e421fc49507f909de06f8a7f029e04f413b8a8114c6074c5448b43092a1a1c3668b54886f0e9463483ad03f2135429981eb0ab6337c70585d10956389a216c5e50a1110ae2db82cc88531c4c0dc82cc86eb135429886f717d508d611a89568247048c1d383ad095a146c04d41298a660eb410781290e2a329c1a48cb6829f037c53f80df029e2a1217ccc4b18d100c610b81cb006108d64af861b12c107863b08838829f037c53d80df03c2053c51f803083c3037c0f08a7a829f0c840a78a8083c3037c2158a8883ab01f41274031875a13542998cdf074200ac6f6820f043a333c2558715082606d42e88c0903c215b4283823d08fe00c2094c533075a083c10e871508ca329a093c4670701037e03c81d5074a037c00c8127129a2d2c03a81bd03e6298c0948da715c104a666682011892044c06a80750032369c566812916150756214836f03f208d40ea8ac118fe2b920eac23515a608d403c8adb039210a41b78079158a07e457a8115046a07546f88409172d08d621481d506de2a640fc8ab7022a37c403c8aa91492104c20483a7003e0ed406b89ab167619fc11a871b005e06d41f082f906e910a6214842d03aa007c5698ae3195a19a438d869307ba0e0c572442d885201e456d8af3085712546b5442983aa2a8c55a849501de2d541e486cb0d2630d464f8ab683ab01e45788ab115c20754214836f03f22b343c28b0c88532b8403c8af1156207545858cad0cd61a1c62342f9879a135429886f708fe049400f807900e20be46458b010b2e101a127c24f00d9109e13080ed11b910161508830829f) (ReplayFast.packedGroup 6 0xeb422084d5005e030438d83d91a36181c182402d8042016413c827b003600945d983ad08820eea010c059005207bc24684d500fe00b402d8059005200b4167802100fe02ec063836b07ba151205dc059005200841d28a3f03de00b4167815900fe12341d684d50176043c08f84f300fa0f746cd81af02e22fcc13484410aba106c16383070189047e26a8cdf0a0604662f2824c821f07bc1d683e31b3606bc0be40bb874a0e3c02c802900fe07bc1d68265017613cc1ee8e030a2e2cf423740bb805a016401481ef04ca331c13f8a3f00fe12341d685030bca174c2ae83e306f500b603f8059023200b4010807f075a13541c783a509de047c482810f06d618ec05d410f89aa0eb402c8029004228fc00a807f03de099418d807d021e048608e8186823f13bc1d2838f00fe047c1ee8021147e0eb426a807f025201f4090412986fe182423741219b360eb466f8b630525047e1d6807f023e18041c780ba823f0e94010802909f201640f7826506520c8c1d684d509de337c51f802d00fe047c68d82c70211047e03e81091a220fd40908a90805b01fc02c802903de123426a802d023e016e282850900b617942e98129074e1572094c4191139047e03f802d00b2046651f83a7061d02c620c8442805b008403f802900b20e3c05882cf005a031c1b5833b0dd5031e158839e805b02c402c802900420e9451f807f177a0e3c0f780c709e6046401686eb023e0d04093c109064904661d68265198e319428d8d2a818f0e94010807d00b200a40f780b1147e01fc5de838f091a0eb426a85030bca174c2ae83e31b3611ac1bf80c70526046408740c780fe0e3c1d68bbd00b200a401083a5147e02c40f785030bca12342e9855d07c611a46cd807d059e05641cf826516c2331c20082f10252031c57d402d875a00b41ee846b024e11a20accb75037205c2094c881111e18a443940b180420e9403f84ef016201f44e2810e81630f7403f402180fe016424684d5042e14cc0e580210cf2126c136402180b201fc10b81cb075a13542998cdf005202c46cc802117d902c602c807f042e072c09483ad09aa14cc66f802909f20084058835b17d902c61d68533042e072c02c81ef00a602c40b2832903da0422094c3ad09aa14cc66f83a518d209242758678821f2e1c084883880ff016401481ef00fe3614240807f02b2043c02c802903de13540948c6b18d20c641318cb90936161c7018d010a360efc38a83cf099e101a094c059005204a403f8159021e07bc6c283ad005620f40ea410f80b200a40f7807f1b0a120402c802903de01fc6c28159021e2a420acc059005207bc24684d518d20e9c20f8421147e312c68d842c821f04a402c802903de01fc6c284d5021e141428485e50ba605ac6348423077e366c0ac8b61073e05c45f9831d18d605720b3c8751b9a383c3148894821f04a402c802903de01fc1d684d5021e174c21984ed1bee337c68d8c69077e3402087c07f00b200a40f78d85197231a424d8129021e060403d816702ae0cbc18f418196ea1b6419182790b6e0b4a094c05900fe25fc01481ef1b0a04a20a7c181120102c61d684d50a66337c10b81cb00b200840d3805280ff016401481ef075a135403f85d309f213cc2ef814f062602c40b886650a560ac411581ae829f00a403f85df09e613540a78161196d0606489862911e105f65f9837a829f053c02c802903de01fc2f284f90bbe05ac27983a500fa0ae4548416b96ea166c0b8414f89aa01fc27983ad041e14aa062cb8719f901fe03f80c500520164132826909de14cc02d81ef091a053c2c5851f0a2e05ac5c582de82db21640d9886a82d7162c1d68bf316ce0e041f083d90526181c2ae414f80fe13bc02c802903de13541d6805b0a660314132814f17e60e940aec07d05c502961a0813480f71534225807b014a0cd410f86cf0c462852062c07f09de14cc2988059005207bc0b88b8b1a5a01fc2998059005207bc19483a500fa03120a7cb8b065e06bc59981830a5d0296579847315e901fe1c78059005207bc24683ad09aa337c281849b014a095c132815d02da01fc17f8905047e00b400b816b02fa053c1b5417d86be114c24080b10aae05f4203416b89aa337c33285b903020a4a03fc059005207bc28180a502da05741328257091e0eb426a8cdf074a0e3c03f814f0d560c9408482df06fe181c0b5414f8bfa180c68d802d002e02141e083d480ff095c1d68cdf0cca14ac122814f0cae194c1f780c106f60cfc005807f0649053e5ba8a0b05c9031e42e887304362192052c3a5014a031c03e8cbf0a46380a063c4d5075a053c48283a5014a016401481ef147e140c2478cdf0cca031c1ae80c0818f01f424080c705c9053e1d280a500fa016401481ef065203161918109018a1c32063c14f1101029602c802903de140c1d684d519be085c0e580c7033e00840d38de3005a0294116414f9126186444840cb82120c045c840c7805e0eb402c802903de053c10b81cb09aa337c060835b00a503060168a830525014e1078c3e80530164029849b00520e94635848d018e032c1d380c0821f147c68c8c02818f0164029849b005231ac1d2848d075a135410b85330396337c060c2f90215014e01483a518d201640f88c6b09aa141408580c70e2a146c70140298052014c64d84048147)) (q (ReplayFast.packedGroup 6 0xc341d28db31c1600fc006827706c2083c6f686a916e60a34092811110650036004800c807f14c4281805900120d7c029800d811637b2003c00700b200340f8803107422d2a006c00700b200fc1b78031003e0ed4006824f003e01b4706801b04fa0a4405080a902a62f52006c009001a00fc58980070742135402c807b0a020dbc018801f03de0da4049835700b6298c558810701ee113a03dc3a1043a105424c849b09e2184a02dc009001a00fc003805903de00c400f809308e20e8410e8413082a0dbc00d858916ea346c03d82d11b9e016a049c00916260dbc1d0821d01722bc4531834f013210d421c809306ae029c1658c7901e22a5a053cb7507f6226204cca0305de0d5c5ba844a80f7006c01981530b360d0c2a5856f07ce029c1608448807f001c1d0800900b213542848499093608745348704800f00c402c8e2b001a016401f81ef06d2003401f80310146001c00481bd00b207bc589801f15e21204531834f140601ec27b8357089501ee5ba807b0d560bba049ca0d11e20ba44f4407b869e164403d819301321a74372862b0b7e2c2a03dcb75003605d4245807b046a280425e89fe80f72dd41fd8c70807f001c02c80310036003400484d50a0600d46c0801f007e01bc706806d096a147c534848101462c4c580803d0346229c122807b02aa2cf4011403f8062007c003800d00b200fc1b480c704660dac19d8b30807f0024006800700622c4c051848100b2007c281803f0b161aac28f8b310692183c2a3816b08ae008c1928359021100fe58980a3090200fc03dc9a91322186c4d3403f95e2070c558402380f6298a010c017005212dc20140078012016426a8499000e13f427883b5043a17bc21d4007800e0164018801b076a007c5dc806f1c1a01b4010858b16020cac01e40218062001c02c849b0012008424080a300462c4a010c01b1a6e1b6428580b518b5001e02c849900121354003802109fa13c41da85ab007d01fe1a780cc8043001c355805909361264018801b001a002426a8021076a007c24080a3162601fc2d585eb06d62d040d1804280ff13bc18b407b8382073455340218db2114c010809314c5001e00480c100b200c400684d50176031465c83b50902028c58980070896022c45340078062007c02c801b008600240608481043a003405d80c50936126426a8b1314d201ec62580b306d2001c084807f064d03160f784f102c62c4c5058365006d00a61e08028818313541c584ef087502ee24d801b1a6e1b6405a801f0085029625a896281270994191407f876a1aac2db82d3050e084c5e0400d8012016426a853303ca25fc6bb85030742337c24d830d0876183c35585570062006c0d08481014601fc049800d014a14a2006c05903ca0824118800c814b126424584b302de0a3400383e7184e1002049c5eb162501fe5ba845300420c8c531403180122a12014c0ad07cd00865ba84530331002602c8029038a135402c83ad091a008441b802900620e8401284410ba2227420a84131a361424382801b15ce369c38d83e10012054c18f400989aa00841d08501075a00a4692851b0a1201641318025003620dc64a80090afd016e0838c12805f20f45c582b11666229a014ca3f00420e8402c848d075a13541d385d100b200841d3848d00621354014826300fa37c4382841507421404573802f00560b8a014c059074e123424d8028806300c4010402f8b2e099c2bf40298e0a37c2010c021193e00a2016c1ef1b6e0e941558c6a80530164014802d059e00840f78481014600bc063807f00b60684425836b10c60cdc0b6407f89aa0164014802d005e01fc06382cf0146120401083ad0466016c0d0809306762f0a03fcc6b0632098a02dc2cf03de13540b88c5116ea2e1417f831104c6363c0688b870c8d00be02c8029005a0b3c0518481004200bc02d80a503420eb401280c1003607bc6db8441091a349438d80bb00fd029602c81a1004a0eb4692871b018a0efc052810f09e631a2087c4d502c1029602c81ef0a06146c05240c580b2006c0f78db7075a0094220848d023e146c08c80a580b2006c0f78db7075a009422084d504c62f0c1ac80a5024d016e1d68029005e00b4010802506f601640f7801b075a36dc0128441091a135469283d9023e2f8c28b85d3058a363c2dc402f80b200a40168021003607bc6db8035075a00bc0d1805a80ff140c03f851b07262bea049c059003607bc6db83ad004a11045e281a30342123426a8d250e36024c1f2811f0a362f0c1d286bb04c60e5c63440c180b2008400d802903de00b46db8035059e0eb45ba816b0bca165c02d80a5064502ee2f285d31b1101fe2818517089500b60108c9f00b21234010849b003600b41cc802903de36141d684d5090201fc22980bb0342068c0ab883d06d60a0419b833d120a13b41d680250882006c26a871b07b2346c2dc8185058102ee03f802f067604d2051cd2308ee0e1a017c059005207bc010801b1baa0eb40128441005e358203fc059005207bc016802100fe05940ab80bb0146174c1628322817701640e2819b03460eb402d407f80b200a4016848d0042126c00d839900b207bc00d8dd5075a0094220802f0e36010c1ec8e091602346c2e98607058a0864191405b804a1104060402d80b20084014802d003600945d984f9071e) (q (ReplayFast.packedGroup 6 0x7c019869900e201ec27981fb0492087420c82d309ea066c0d18a6714d2020c2f2857714c6043416d40838136157425a8c9680f7066c0d1801f0d3200cc00d83b109aa337c5e28c870136073c2458b930a4602b42a4855508de17b40f78cb280e30ec403884f509e6048c0b88c5103f60c7402e8b8710fd01c647d8331091605cc0f7839a807709fc14781ae80672dd45b88b8f0ad60e7c0b885ed09fe0922011c0590046010c1d281f118d60ab40048a850012299c00380590046010c58983a50cf22bc4240807b171e028c0198a63069e27fc2628a04806701640118b5d00f60024533800718d6010c240801d03e22e3c2f285d3063a05dc0a0803a80470024533800700f62e3c02184d500660e842f483b506de08741238b13087a008c27a887d029d008e0048a67000e17a402c83a10cf2008c26a83b5048e0e8426a850500b219e40048a67000e17a4531807115e202742c5851d0a2e325c2e8407182622bc2019c00914ce001c03d8b8f013201c427a8b13090200ca038c0990012299c003807b171e2c4c03880230902028c05081ba80e31204018801f00f601640d1801b0012299c00385d30bca02645898b8f006613cc10e80a1014a005c1e18423010603240388a69191502960048a67000e01645c781410076059a019c0a301420b62010c033004100ee01d8a690aba0d0c1dc84068133002403d80430a66299c0038b8f039e2e4c2ac8549079e1204606407b80b2010c0048a67000e026427a817109e601ec635831d076a0ab4091409d869e265430e899880f70164021800914ce001c04c84f502e22dd45f98c5109e601ec26a83b5043a0d5c542801b1b9e027401181231626298c1b782ad048e17441798a4701ca294a04ec17116ea15dc53382e1063a2c4c24080a305ee2e1c5348c4a813301ec021800914ce001c02c84d501160ed404c809d162602843328525096615242aa85ed06de091c083814f01d62ac2050ccb706920d1c038409d811607bc17085d3196605c45898481072a0c245c3814e81330ed426a805901160024533800716ea2dc42b5817105a233dc13e8279073e13fc65b81b10a4a17b402e836f00360752045c3a51c5101ee02c853303ca09da021c00914ce001c02c84d50932126c27684f904da00245338007005313e42768028807f022c68d402989aa0ed410e83330875001e004805909aa001c1d880290a62180421d82cf008611f41ba402980b2135404c807b12fe00fc014409980b201ec4bf80310052001c00f830f0d3209fc1b5407b806200a4003805900f6010c049c01f0d3202261b480c706d501ee1d083a500b200c400d8029000e0ec400484d50932126c06084fd09de162c30486051a36022c0298d730636007c02e836906d614a409082b305a600f419380650195014e03c8030808714cc0f28502807f0db42844029800e00a42988dee8053001c018801f0d3207e402c805309aa00a413180091626010c01f81fb0a12092416981ef02be04342728428807f14cc1c784f700f616242c5803f14b901ee0cd81a3003e1a641d88bc50136321c1ef851f08dd010e018800700b21354014826303f2007c34c807b03f6142410e81ef08320434272801b0086194405a80b301121624462829280f70024018800700b213540148053003e1a6400d83b109ee00d40b88b75008602946748b0080a7016426a802904c600c400d80070762337c2808503074207bc00f869900a6054c0af8bc504b204443b080cf0851014e0148031000e007c34c80590a0607bc26a83b119be006c0218b01027e19941088175002e1c4c0ed809c805300c4003800900b201e401484ef09e20c3c5a585890b162974535803f86aa291a014c0070062007c34c81f900b2126c24c801b0762002426a8cdf087600a413680b10c0a13f468d808b00862c0413d813f18ba005c1eb83bd007d00a626a83a504d9003613d8036800f002402c84d5000e14c400681e503de00c400d80290a020e2c0298905046e0ad202dc03d137e1d84129405380b200c400380290546003429884d50dee07c40f7850114c60e2c66f801b1592014c0a9815f178a09644df876112b60b72029c0070a6200a466e8059001a07bc1bc803100b2006c003853109aa00a4280838b19be1bdc0ba813f00a500a602c80310036003400385310012135424c849b02b613f41da801f06e6087400b8cdf005210ea023c287067a0ce41e940298b62312c1e18422801b001c298800900b21354705850319da35dc1d280c119be0c342fe8d1b001a00c4045802900b618d41b1827b008d016e02c80070a62140c67684d51aee337c004830d018217f468d8031011601ea023cb7300b500a602c80070a62140c67684d51aee337c004830d018217f468d80310116006c03d86350c760d740498047002200a41de8400808f337c186808b0036011c01e81e300ba3474294829300ca0f6c057409383122c02045c01b0346055c1db8bc4807f0f1412e803e80f70164018801b001a001c29884d51aee337c281800919da03042fe8d1b061a0e946d9807b003e010c049865b07ee0fc405a808a8127016468d82bb07f20fcc045c3c5016609746458125178501ee00d80410f3a011a02dc76102223872029cb010b32336a01fc2d3024d003602c80070a6213546bb8cdf0a06002467680c10bfa) (ReplayFast.packedGroup 6 0x1c044403787421854003825b141d00c62f482eb03be0fd401881bd03de00cc02d8de500e100ce30a827f0516162c1b58a0a8063077c175861507ea37942f483a1000e096c019814b141500be00a8027001e17dc23b8615000e00c40178369054200e454c8115006e010c5074039802a009c0078031005e21f430a82a1037a0ea42fb8477000e014433186d31b3e00e4562402f875217dc1d081ef005e016e5548047154500be269802e8063003c2fb83a10c2a001c12d803106d20a845074031875217dc1d084771a721334045802f875217dc23b808500622b12007c3a108ee18540038af914e229cc55d8353005e2b5420b805b010606f402680710cd2298c1b4868301e204e4044800f0077184461e85af0075003e30a887711ee003c1c88a0b13f60de4046c08f13b9022650485af1712038a041c3a1000e096c0198a6306d207644cc405b800e2be40178ad506a629cc53884770c2a016c0de804d0cd21a0c0388a6306d203c46de845d010621cc47889fd001e0fbc70840838c2a00fa038c2eb19620dc202dc3530c2a00cc531836903b2264a019c3a10bd20bac0818d390a0606942bc8c62805f1b045bf8d02804f00541d084770c2a001c013802f191a07ac54785f7075201dc34b8aef00c2000c080805b16062b32017c015004e298c1a883a108ee00bc0f28033037a01e407880510cd21a0c6de811301122a12017c01500e2105c00380270106085c0e583a1005e292c55883af032213646518c611a3600ca038c007004e298c041835108ee21f403881bd03ca02340498a9901c22a8a049c20d00a102360898115159a02266e2870c80e3009c43e800714c6020c1d485f706a20e8423b861504b601c40178a99081e045423080890dce226c33a88f71332365422282e7142900be30a85f7004e298c1d08007005d01c6003825b14c601c4504889b125e04540e68a9881130e8412d89271156111428389351b620b9c495408380f22a3a013c2af1b5a369426b84d9099a085c0e58477010617dc1d48079004e0222045cb03153102260428a7c804f0bac0138ae71a0229a2042c40f022a1b72041cda509ae136410b81cb000e29cc55d8ae705d601fe63f8ad4802b11dc30a848100fe00fc03f8a630c2a120423b8007002a0e940f58083163217dc0388697038e2b8a041c615000e298c1a88477010616fc1d28351000e1a5c57481c701bd005603f8a6306a218542408477000e020c23b800716322aec205801480ff18542408477000e01fc04285f701120e940f9825b1445022630a848100fe001c04285f708ee00dc1a98af300f62aa2042c477000e2c6457c840b06a602145558aba810b102c0038a73074a07cc077838307fa1b7c2478b3b0a06141405f85e515aa03fc0bf86a111dd020e2fb803680ff18542408477000e07a404185f71632021455d8c8d00fd021620584771555020e30a803714460d2c5c48d490bd61acc125407f800e2a3a03dcc911ad901c612d89a880c708cc19c8bfe80bb040407688f080b309e42808a6500b1016e03c83af197e1c341278207113609f40d6825080b30d44066405386fa04140f98cb102f5010e4c5892c807f0da41508a0280772e2413c807f14ca140201cc217040600e46a4804280630ea42fb8615000e080c0e1803f006200ec20781ef1581011e10180308087283c1b2821704061c0c4e4403f8752023201dc25b136500be12d802e807327246e089c08063134c0188d30806f288c6e08a028067298c5518261156e001c55d85f70c2a00cc24a8a3118be2792019c5af0c162e2470940318d2a144a00ac5bf002900be0e689b2805b10ac0c84029882a0bb2013c58f00c500861d08bde801b080c0e5400987420a5a003c00d0012299c00380210c62014c2ef853100b213541da86f7087614942458031003615041b14021801a14c401681790062003429884d5076a337c02c80290336002453386f71602001c013802d0036175c2ee8ac9039e122c010402d80b200a4018819b003600245338007001a175c2ee853109aa162431f862d076a1bdc00f8525178a2c0402e848b010a02b41e783fe8053009c014802d00b2003429884d50012299c00385df0116175c2ee801f003623ec198848b02e609bc02d402d801a135402c8531004e022c029802900fa00e2014c0270012299c003800d0bbe14c402c84d50c5a00c400d83b50a4a122c1bc8174804f1354004800d0a62299c00380590b96009c1da86f719be00fc542402789aa0024006853100b2299c003843309f6177c1da80290c5a10ea011c0791509005607e8c32801b0024533800700b2008c1028015074a2d74635831906d223b433c8243008e00341b340158012299c003802300b200542f4802706d100a601b827b027e317200ac0230012299c0038059004e00a4016809300b200245338007005200b40118027076a081426a8015005e00ca014c0590012299c0038023004e0ed4014803b00660ac4138403b876a13544828088806713d40b883130245005600a8cdc804f0ed426a853303ca083c4828cdf1216009c2958243196e05c4016c4d50932126c27684f904d9008e02c8033003a010c0f8802303f200245338007074a0ec41528c6b072a05c40fd8679169600ec016810a8067008c0fc80230762010c0048a67000e016426a80310036)))) (q (q (ReplayFast.packedGroup 6 0x22e1e4808d17290226041808880c7013c041801d00c6022605080859ad22ada031c04f09a6020c0168a63003a018c70386630cce19a459d8be90d2635640578ad080c7327c5708dfd038603cc04181ef02120f24464404f8106007455d8e070cd21a4c00e8383163e164c588402d803a0b540278ae91576381c33586630cd2197459d869300f62b540168383163d00b65388a7300f2007c1d9811d031638541448111067e1c4c5e284e7005a018c142407b80622c8c6ba811304020bec58f404f803a0214044804f075204bc03d8a988113327c55880c51599021616a801d00f2007c050804f076604740c58e15067e1c4c0168be500c604441428a44809f080c55b80eb069a013a041ce2d00ca37f40448ae90106007404280a115c9020e716806501122ba46fe807915b6032c531801900ea32640418ac10a222b92044cdfd0196298c032801900ea01e40448af9011632640418ac501c22bd2045c07900ca022457c8dfd003a02140508af4811301940448059162102266fe82b7037a3092041c01f00321bd404d4065800e37f201acbc5006a372c0b84041803e01e41a2806517ca0102031c38f07162e84250405f81d6035c54c405795520d4c55e40558bee0ea423b8b028087327c02180a1195a2ada021c4d30792198c3338d590d922adc1bb807901f2132457a820303862d6200ec0fb1631002e17581df07d23404578400380060124544800b00ee00745aa86cb0d2602241c18a7d1516028c011401d80061244546400b87922a3453d80f90181000e0858a8b0766001c5478a89021a2a040018a7d01020224247800b074a03a453181f30086064426b849514fe007454283dd00560e041d58b291595010e659808b1b1d002e04080ef079229ec656808300be199c095866e80072a240038a8f02162a2c08683c90766047420e80550016000c0698043019a0e940eb802c8087042c545811d000e2a241e48a8f021a015400584e7083a034c54080ef067e0b0c19b8a63022207041a682030085015620e811d15020ecc0c58dd300fa015c6bc833f067211b46428cc908fa015407f8a6304ea07044c7405780ae0f74003818b083a0ecc6e9807d074a064426b8b2d07ae28fc5208c63054a0f7c10a8be504f602dc031847d0b2a28fc048896280c710741d98dd300fa001c0c583a5054a04745408a9100c618341a98c8500ce27e202bc41d023a0ecc00389c508de11f4649805701a601f400583a51af20a94306410d8b26008a066ca8114f601f40e18e070cd6198c32e8b3b198a2d1415e800100ae29f461581130199042e544800701422a3a07ec0ef01ae2b3a07dc0fb15e601e454440fb951203ec26f8dfc81f72a2407d8b17003e080c0528ae3003638b455a804d189e00dc33586670d360d3432e8be90442298c5a2819303de000409d816f002e0a14075825f179103ee5448df9038606f415b8ab481ef328c1d080df1abd039e0cb80de81cb15642a48499036d036606c8acc81c7088c53140df8012318a06ec4171955036e0ef83f705d5036653e8c9f15a103460588b1e819f01e460e8a8c819b1c3454240cb83e60ada064cc4115c1031e6208ac0818b080c59140c18922148205ccdb10172064205ec417032102565f480948177036456040b581ba03cc54c40b394c6375c67940b19a622b9201ec3150079018e11880628063039401840918c960242057c3c90dd902b61d182730aee15f42f340a9982a2a42053cadf01a502761d0809c81130f2404440a5832a04f40df868c80bb0d3c02e409b9a16026a051c11d0e19027e24b809e81433244344403f876600ac1ee803f0e29026e208829f0766026a04ec5370bba2cfc23f85071b6638c422484870615026e23d8009032e2eec6314099839204f461c804c802b14dc23f8014812714246c0844118c500b616685b50059023e64980d2811b2f6404b408b8bbe019a044c081081a03741fe8b55185e04ac338404392f6235402a8860807b007c14c80430079021664782a6810710340738b4d19a101c63428d30808f17dc02340678a7e001c29e4061891e1482027c1d9009d01760ec80f7009d016e1bd86ff01f5016600c89a280a711fc0a34025804a0ef41dc8255002d010e0358bcc807f12241c0403b881603cc23a8d0c805f309c55083ce804f05440ce400f8c2a003c013803b15ea0d4c01f802f14c60da402e8007163e2b445318203057e010a01fc0a309022c5401f8a0303e603bc48080ff0632365c281848f07f9010e4f48d3b138100ee013800f000e2c7c55b8af500730d4c01bc2030386313c5e54031839a2132013c00f00f22a2a00ac3a10bd207a46d28db30535003e30a8007002a0e84013800f005e298c1b482a10062105c0808c6b00660e1401b85f70076109c56d4037884e2ba2019c101082e0e840308bad0be6046c03381a8806318541508a63074211dc0038033037a00c42fb83a900762b1419680db022a367c05e86e680670e8430a800704b600cc2fb8a0e806711dc018caf90d022b52017c5e91b26014c2c48032801f009c00a83a108ee1854003800f0bee0ea4017803114c60da41508037007600e4554403b8c2a00ec507403994c603c40de861505420da420b83a1000e00e40218611187a16bc5c48058808718541b488f7088a0e4450589fb07f60de4046889e8073) (q (ReplayFast.packedGroup 6 0x26021814505aa003400483a300262a041a68019015a079c13582730552210c53e827d04f2151c5838c01024a2a2c08a8bfb12510066006801315020d340e9800904c203b402182d5003229f4013800701862a3a013c14503560c840fb89388033040420b80570091004e02180090746003416a80770026006410583af0045006603b8bfb04c20b5401183af0172219a009c3a3028a0b5405681e704d6210c53e827d04f22c1c545812501c21c9c5474009801a09840768a41147e010c0a282d514f607740098019020e00e4059866b0d7a009c69e81e704d609cc62f82a904f2002460c80ce80132a4417e8a8d000e00243088a0b04821532013c00d14f60b540218019020e00e405986690d0619ac35e801303ba09840768a41147e009c02c803d15220bf4546802301ee1c545458113071900f6130801300860b5400c81070072009c034803d04822762034c043001a29ec16a80b30cd61a1c0098a3f013a027c5464059846208a44c04027808600341a88a91002628fc013809d019d009e021800d06a22a4423f834b05aa006408380390026051412080270cae1c4c16b40278bba07f200cc013001a29ec0ee826101da010c0a282d50032230c01e88dd06a22a4423f88df026604b4059882d112e228433586670472374415d868717d222c447084c7004d00f6113823d197e008a00cc0ed05aa34f40f3826b04e60aa442182790a8e113423d847f1522183c1a882ca8027003413080ed0086051416a8a8100fa0d3401c8107105a0a54418400d828a0b540078079108637f4003801905020a0c0e58a71001a004c1a68261042a26ea00cc0431bfa001c16a8145001e210c1e683cb00f2016470b85c9003201d415b803d04c201a41a68af914c22b1463180e1053e2bd2034c07510d1016607680431bfa003c1e683cb00f20b540418107007201a4130805880d3001c6318a7314c231045254059801e020c22382d5020e01e402c8dfd0742001c0a28843078e02f403481f50a1225e424785211576080c554408385aa051403c81f500f2016404140438006010c032801c8087000c021807505aa044403c805901ea05140fa808385aa05140078843182d010e001804300bb37f41d2802e8087000c03c805901da051416a811103ea20aa01cc0ed007201e46fe800704c2010a01cc05d019e0e8401c802280bb29ec0ee814505aa2a041a6826100ba07fc42a829510ad0176540800718822a3a02cc1c903a62aa202bc02105423412021c14505aa071c0fa8043001e0f346ef404394f62a3c6208a8080730ebc65f8039017900fe067804880731224701402f800200bc01c8057191e01640508b0c807300bc1e48039007e015c6b180431619015e2128002807f00bc01c80a1156d00e6000802f00720ecc20e8191023a00fc02b8ba91561015e08e803f1562199c3648b550cd61a7c08e803f09922bc40e184da8073109401c402f80ae00bc588405787921094017800300b2327c55d8d63163d00be21280568003000421280030792017421280fd1bfa001c153802f157501762128ad500af001c6fe800280030004286842501fa015c2058475087e29f45608acd003e006c1d7805a80af000406c403980f2000a000c42501fa000c6fe82a7007202142868425000600041e3802e807311d408a867c805f10340258029976a3364333812b0129005e00b83bd005d003e032800180f200040148af91bfa134c01c8af50752003c17583891589003e03c802900722be400080791bfa020c55484d315ea298c07881cd00a2198c1d486af081232ac0078afa8073000403c80291bfa0e8453081cb0766104468580e7032100c65918bdb006100a60008dfd0742021c0148be714c500a6043803900ae070c0268663167619ac32e8029164a007c03d8ad50316080402e408780f200e46fe8029164a003e033800e807300a402b81c30002134c01c8dfd009a313c331869b010e2c846ce8ad705d6038a043c01f0112006c02b81c3005200e4026866b0cba2d1409d8017198a00046fe83a114ee07141d984110322022c5318bf5010e037a045cdfd07422f9a01cc03900ad02260148057038601c43908ae880e3134c101803901322baa014cdfd00020374014406383860134335865d00e234c405d40299bfa000423f80570742342c65582c900520354031807118ee2ba2038c04b0cd6197433184d3018e367405840638002104c1ce80570386071403181ef05c2346c2c782910516162c53681251241018e041810680af00040418a4914962aec6fe83a100c62a8c02b8cab1a1600a41ce841708262adc54c8d1b0a220b845314057810600046fe83a100f22af402b8067001e14b46898b0680af020c55d8abd00f2015c1018dfd0002019c03c82eb06d20e8400789c1076611ec5838009023a08bc5e34063810606fc09e8070808f2af41d480468003020c00e8001027a013c0df806300e301c455d40638002020c00e804f027a03cc61b404f80f22aa457c80f3039201443318c910009000603c800115f20074050800595ea327c5784001803a020c0168a63009e018c04481c3000a37f4703866b0cc6199c32e8c9117d22d1405880010276006c0f780f30115001604481c3023a107407c8b5f0cd6199c32e8be9198a0af406981c3168a04ec0008c9f15c237f400281c303de) (ReplayFast.packedGroup 5 0x7140038079001e00145318a4b0012004c0f78015003a040c1e583cd0bd20e8400640158006004c0028a6303de00240038abb0036007c03c800f084a005c0178011027e02841c78ab7023a029c0c540139bfa000a006c0e500a6318c03385068013000c6fe8a9914960714003800f078e00145318009003a0f2c1e681b70742017c631848f01020a741bb8ab7160a1b1a004ca99000e2aec001800f078e02d42068ab1193e340455b83d1075230d408a847508bd001e03280038012001c0028a6300060abc5468a7b03a22ebc33586f314c6000c26882af14f607445a840098092001e001800514c617a41d080131ace001c699810503e608ec22880ab028610541694007800a298c0098009150229ec00183a10bd2359c53e8007151e134c0e184310019004e0028a63000600245408007151e290451f8013014a29fc072830b05c1004e24783c700120014531801314f6000c6998a7f1502001c0528a8e802703ac29040098012008c01583af000a298c0f48003074217a45208a3f07960f340da8093090a380a004ca41000a298c0018a3f0012000c1d0800514c617a46b38a7d000e2a3c02a800d960e2a2a004c0151521001600280130006002453f800d150200fc1d1869680270014001800d1502002453f8023075e0e8434b8a7b0056073407880510cc62cec335865d006229f43348683148228fc00982010e2a062c0898a8b071a12c45484013800a000c0068a81001229fc0038023075e0e8434b8a7b0056073407880510cc62cec335865d006229f437e8a8f09a6290451f80f7096202a4545400d800a085c0248007151e080c1a6800914fe000c16a800d03e200cc2718a7c801b085c0248007151e00dc53d4005801200146fe800d1c5a006c0e2801314960e84003801f001e2ac41d7802500b632bc05e4013801a004c1a68037001e001c07883cd0796012c3318b3b0cd619741d081c514e601ec6318ad5017a0ebc5884019874e29a2009cdfd074201e453081c5001e0c0c03c8dfd15ea001c57c83a9074229840e2800f09a60e2456283cb079a318c05e83af15e1003600f807905aa2b6c0e0800d1c2e01d41d18ac101da2d2c15f808103ee001c574820309a6144460589e115c9003603c8adb069a2a8c03c8adb1bfa001c01b8ae8800b002400680050036007c6fe8007003a00bc1c5806d008201ba002c07900ea00140e681c11551001603a800900f200140098aa8800b003c1e3807900322bcc01d8004803301d40048012801b003403a807915b6004e6fe80070059003603c8adb069a2b8c07782d5001a0444551883105ea01e40358bcd046e0112006c05d15c5))) (q (ReplayFast.packedGroup 4 0x107408e83b30aae0ee44e28c7308dd003620e811d0766007c6bc8c8480170fdc1f689c48003000c6fe800d001200040038003001e0f1c0028a630016070c026866b0cd21a7c32e86830d2603446d1801d082e040c06d802100e22c940758353026e08940898193050a17ca005c07915b6002c027801c801b2adc0038abb07520004551800300f22aa4004800514c637f400681490039003620b81030042011a004c001000e000c03c805f0012003455d8aa915462a6455b80bf031e19ea006c003001e0f1c03c800d00c62b1456d8af50102103c08a80bf172e19dc5f486c9012e05341bb400d800e01fc58f4009800e002400e80031bfa0e84007805f00020ecc23d829d08220a9426b8bbb15ce072c5388a5b18822922004c0030012021400480b5000e2aec001800f078e30d464886de801302d40008003001e0f1c004800d1b2e19b4217800708ea2c7c6208ae4801b002405a8001000e000c64f8b11193e0322004c003001e0f1c03c8ac5081a00a45d44001800637f400480030036001c00783c7003e001453181ef001a00740798019000200bc00b838b071e004409f8521091e004c08d81688027071400f8079006a085408b80728003001c00680010039003600480190006001453180eb001e0f341e581c5078e01840db40098006) (q (ReplayFast.packedGroup 1 0xc00f8079001e0014531800900020ecc08e841d0316002c6fe800d042a2f940c68011190a004c0ef89c5184e0fac4b14013883a11f4142808e8023) (ReplayFast.packedGroup 0 0x1453180030002032c6fe4001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21444 : (runProg 6 (evenMask 217) (s21444,get4 s21444 0) p21444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h52 h56 h71 h74 h80 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u52 (R u36 (R u34 Z1821 34) 36) 52)
  have u40 := (R u52 (R u36 (R u34 Z1830 34) 36) 52)
  have u44 := (R u52 (R u36 (R u34 Z1832 34) 36) 52)
  have u4 := (R u52 (R u36 (R u34 Z1834 34) 36) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s21444 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4660 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1148,Z5733,Z1148,Z1148⟩,(R u108 Z2272 108),Z3245⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4885 u8 8) u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1383 91),(R (R (R Z6821 u4 4) u40 40) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2485 u80 80) u104 104),Z3470⟩,⟨⟨Z706,(R Z5174 u56 56),Z706,Z706⟩,⟨Z1529,(R (R Z7706 u40 40) u104 104),Z1529,Z1529⟩,Z2800,Z3830⟩,⟨⟨(R u27 Z954 27),Z5432,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1817,(R u57 (R u27 Z3003 27) 57),Z4244⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5848 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u101 Z2322 101),Z3274⟩,⟨⟨(R u91 Z546 91),Z5060,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1400 27),Z6947,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2590 u98 98) u116 116),Z3551⟩,⟨⟨(R u71 Z768 71),Z5214,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1547,(R (R Z7811 u40 40) u104 104),Z1547,Z1547⟩,Z2845,Z3880⟩,⟨⟨Z1027,Z5485,Z1027,Z1027⟩,(R u101 Z1939 101),(R u57 Z3110 57),Z4324⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4776 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1243,(R (R (R Z6000 u4 4) u40 40) u104 104),Z1243,Z1243⟩,Z2368,Z3303⟩,⟨⟨(R Z642 u5 5),Z5087,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1470,(R (R Z7312 u40 40) u104 104),Z1470,Z1470⟩,(R u52 Z2656 52),Z3613⟩,⟨⟨(R u65 Z866 65),(R Z5323 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u91 Z1591 91),(R u57 Z2915 57),(R Z4028 u8 8)⟩,⟨⟨(R u21 Z1097 21),(R Z5538 u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u121 Z2106 121),Z3178,Z4436⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4815 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u10 Z1324 10),(R (R Z6464 u40 40) u104 104),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2406,Z3341⟩,⟨⟨(R u10 Z677 10),Z5124,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1506,(R (R (R Z7531 u35 35) u40 40) u104 104),Z1506,Z1506⟩,Z2771,Z3746⟩,⟨⟨Z921,Z5402,Z921,Z921⟩,Z1650,(R u57 Z2949 57),Z4144⟩,⟨⟨Z1132,(R Z5639 u56 56),Z1132,Z1132⟩,(R u108 Z2205 108),Z3200,(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4676,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,Z5737,Z1181,Z1181⟩,Z2276,Z3257⟩,⟨⟨(R Z455 u74 74),(R Z4889 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1388 91),(R (R (R Z6857 u4 4) u40 40) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2525 121),Z3496⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z5179 u56 56),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1533,(R (R Z7711 u40 40) u104 104),Z1533,Z1533⟩,Z2804,Z3859⟩,⟨⟨(R u91 Z977 91),Z5451,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u121 (R u91 Z3029 91) 121),Z4272⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4752 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1230,Z5852,Z1230,Z1230⟩,Z2342,Z3283⟩,⟨⟨(R u91 Z555 91),Z5070,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),(R (R Z6974 u40 40) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2594,Z3570⟩,⟨⟨(R u16 Z783 16),Z5247,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1552,Z2855,(R Z3976 u8 8)⟩,⟨⟨(R Z1037 u116 116),Z5493,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u37 Z1972 37),(R u121 Z3136 121),Z4348⟩⟩,⟨⟨⟨Z247,(R Z4783 u8 8),Z247,Z247⟩,⟨Z1247,(R (R Z6070 u40 40) u104 104),Z1247,Z1247⟩,Z2376,Z3307⟩,⟨⟨Z657,Z5093,Z657,Z657⟩,⟨Z1489,Z7347,Z1489,Z1489⟩,(R u52 (R u36 Z2663 36) 52),Z3635⟩,⟨⟨Z896,Z5334,Z896,Z896⟩,(R u91 Z1598 91),(R u121 Z2932 121),(R Z4044 u8 8)⟩,⟨⟨(R u21 Z1101 21),(R Z5583 u56 56),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u34 (R u10 Z2135 10) 34),Z3184,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u71 Z336 71),(R Z4827 u8 8),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1351,(R (R (R Z6572 u35 35) u40 40) u104 104),Z1351,Z1351⟩,Z2429,Z3376⟩,⟨⟨Z681,Z5135,Z681,Z681⟩,⟨Z1510,(R (R Z7544 u40 40) u104 104),Z1510,Z1510⟩,Z2781,Z3756⟩,⟨⟨Z926,Z5406,Z926,Z926⟩,(R Z1656 u80 80),(R u57 Z2953 57),Z4168⟩,⟨⟨Z1136,(R Z5659 u56 56),Z1136,Z1136⟩,(R u108 Z2250 108),Z3204,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1193 71),Z5750,(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u101 Z2304 101),Z3262⟩,⟨⟨(R u10 Z478 10),(R (R Z4899 u8 8) u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1392 91),(R (R (R Z6862 u4 4) u40 40) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 (R u34 Z2553 34) 52),Z3521⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5184,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1538,(R (R (R Z7774 u35 35) u40 40) u104 104),Z1538,Z1538⟩,(R Z2829 u56 56),Z3864⟩,⟨⟨Z985,Z5457,Z985,Z985⟩,(R u101 Z1892 101),Z3052,Z4292⟩⟩,⟨⟨⟨Z172,(R Z4757 u8 8),Z172,Z172⟩,⟨Z1235,(R Z5859 u56 56),Z1235,Z1235⟩,(R Z2353 u38 38),Z3294⟩,⟨⟨Z565,Z5075,Z565,Z565⟩,⟨(R u91 Z1425 91),(R (R (R Z7001 u35 35) u40 40) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2642 u116 116),Z3579⟩,⟨⟨(R u16 Z793 16),(R Z5307 u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u27 Z1560 27),Z2887,(R Z3992 u8 8)⟩,⟨⟨(R Z1041 u116 116),(R Z5504 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u101 Z1998 101),(R u121 Z3143 121),Z4364⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R (R Z4795 u8 8) u56 56),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1253,Z6084,Z1253,Z1253⟩,Z2380,Z3311⟩,⟨⟨(R Z669 u69 69),Z5099,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1498 u85 85),(R (R Z7372 u40 40) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u37 (R u21 Z2710 21) 37),Z3661⟩,⟨⟨(R Z908 u2 2),Z5357,(R Z908 u2 2),(R Z908 u2 2)⟩,(R u16 Z1622 16),(R u121 Z2937 121),Z4088⟩,⟨⟨(R u21 Z1105 21),Z5596,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2170,Z3192,Z4480⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4852 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R Z1357 u74 74),(R (R Z6622 u40 40) u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2435,Z3417⟩,⟨⟨(R u16 Z685 16),(R Z5144 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1514,(R (R (R Z7652 u35 35) u40 40) u104 104),Z1514,Z1514⟩,Z2792,Z3814⟩,⟨⟨Z931,(R Z5413 u56 56),Z931,Z931⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2976 121),Z4184⟩,⟨⟨Z1140,Z5695,Z1140,Z1140⟩,(R u108 Z2256 108),Z3209,(R Z4608 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1202,(R Z5811 u56 56),Z1202,Z1202⟩,(R u101 Z2313 101),Z3267⟩,⟨⟨(R u27 Z522 27),Z4910,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),(R (R Z6924 u40 40) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2574,Z3545⟩,⟨⟨Z763,Z5191,Z763,Z763⟩,⟨Z1542,(R (R Z7806 u40 40) u104 104),Z1542,Z1542⟩,Z2838,Z3874⟩,⟨⟨Z1016,Z5463,Z1016,Z1016⟩,(R u101 Z1898 101),(R u108 Z3097 108),Z4308⟩⟩,⟨⟨⟨Z181,(R (R Z4764 u8 8) u56 56),Z181,Z181⟩,⟨Z1239,(R Z5869 u56 56),Z1239,Z1239⟩,Z2359,Z3299⟩,⟨⟨Z618,Z5083,Z618,Z618⟩,⟨(R u91 Z1429 91),(R (R Z7013 u40 40) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2649 52),Z3596⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5314,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,(R u91 Z1584 91),(R (R Z2908 u104 104) u116 116),(R Z4008 u8 8)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5508,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u121 Z2093 121),Z3155,Z4412⟩⟩,⟨⟨⟨Z290,(R Z4806 u8 8),Z290,Z290⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6276,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2389,Z3315⟩,⟨⟨(R u16 Z673 16),Z5112,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1502,Z7385,Z1502,Z1502⟩,(R u101 Z2734 101),Z3716⟩,⟨⟨Z914,Z5370,Z914,Z914⟩,Z1636,(R u121 Z2942 121),Z4116⟩,⟨⟨Z1109,(R Z5604 u56 56),Z1109,Z1109⟩,(R u108 Z2198 108),Z3196,Z4524⟩⟩,⟨⟨⟨(R u71 Z385 71),(R Z4869 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1379 91),Z6656,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u16 Z2451 16),Z3446⟩,⟨⟨(R u10 Z689 10),Z5163,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1520,(R (R Z7665 u40 40) u104 104),Z1520,Z1520⟩,Z2796,Z3820⟩,⟨⟨Z935,Z5418,Z935,Z935⟩,Z1811,(R u121 Z2980 121),Z4212⟩,⟨⟨(R Z1144 u85 85),(R Z5721 u56 56),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u108 Z2265 108),Z3234,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4664,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1152 21),(R Z5734 u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 (R Z2273 u100 100) 108),Z3246⟩,⟨⟨(R u65 Z443 65),(R Z4886 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z6831 u4 4) u40 40) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2490 57),Z3472⟩,⟨⟨Z707,Z5175,Z707,Z707⟩,⟨Z1530,(R (R Z7707 u40 40) u104 104),Z1530,Z1530⟩,Z2801,Z3841⟩,⟨⟨(R u91 Z967 91),Z5441,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1879 37),(R u57 (R u27 Z3012 27) 57),Z4248⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4728,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5849 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2325,Z3276⟩,⟨⟨(R u91 Z548 91),Z5065,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),(R (R Z6951 u40 40) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2591 u98 98) u116 116),Z3563⟩,⟨⟨(R u71 Z770 71),Z5215,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1548,(R (R Z7815 u40 40) u104 104),Z1548,Z1548⟩,Z2850,Z3881⟩,⟨⟨Z1029,Z5487,Z1029,Z1029⟩,(R u101 Z1940 101),(R u57 Z3112 57),Z4328⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4777 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1244,Z6038,Z1244,Z1244⟩,Z2369,Z3304⟩,⟨⟨(R Z643 u5 5),Z5089,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1476,Z7314,Z1476,Z1476⟩,(R u52 (R u36 Z2657 36) 52),Z3619⟩,⟨⟨(R Z878 u85 85),Z5324,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u91 Z1592 91),(R u57 Z2929 57),(R Z4032 u8 8)⟩,⟨⟨(R u21 Z1098 21),(R Z5555 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u121 Z2109 121),Z3180,Z4444⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4819 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1329,(R (R Z6502 u40 40) u104 104),Z1329,Z1329⟩,Z2418,Z3372⟩,⟨⟨(R u10 Z678 10),Z5125,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1507,(R (R Z7540 u40 40) u104 104),Z1507,Z1507⟩,(R (R Z2776 u38 38) u56 56),Z3749⟩,⟨⟨Z922,Z5403,Z922,Z922⟩,(R Z1653 u80 80),(R u57 Z2950 57),Z4148⟩,⟨⟨Z1133,(R Z5648 u56 56),Z1133,Z1133⟩,Z2207,Z3201,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4680 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1182 71),(R Z5747 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u37 Z2278 37),Z3258⟩,⟨⟨(R u10 Z471 10),(R (R Z4890 u8 8) u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1389 91),(R (R (R Z6858 u4 4) u40 40) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2529 121),Z3512⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5180,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1534,(R (R (R Z7770 u35 35) u40 40) u104 104),Z1534,Z1534⟩,Z2805,Z3860⟩,⟨⟨(R u91 Z979 91),Z5452,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1889 101),(R u121 (R u91 Z3038 91) 121),Z4280⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4753 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1232,(R Z5853 u56 56),Z1232,Z1232⟩,Z2345,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z557 91),Z5072,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z6979,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2632,Z3572⟩,⟨⟨(R u16 Z784 16),Z5257,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u27 Z1554 27),Z2856,(R Z3980 u8 8)⟩,⟨⟨(R Z1038 u116 116),(R Z5495 u56 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z1995 101),(R u121 Z3137 121),Z4352⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z4784 u8 8),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1249,(R (R Z6072 u40 40) u104 104),Z1249,Z1249⟩,Z2377,Z3308⟩,⟨⟨(R Z665 u69 69),Z5095,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1494 u85 85),Z7350,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u52 (R u36 Z2667 36) 52),Z3637⟩,⟨⟨Z898,Z5335,Z898,Z898⟩,Z1606,(R u121 Z2933 121),(R Z4048 u8 8)⟩,⟨⟨(R u21 Z1102 21),Z5587,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u108 Z2144 108),Z3186,Z4460⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4842 u8 8),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R Z1354 u74 74),(R Z6600 u35 35),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2430,Z3378⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z5136,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1511,(R (R Z7545 u40 40) u104 104),Z1511,Z1511⟩,Z2784,Z3763⟩,⟨⟨Z927,(R Z5408 u56 56),Z927,Z927⟩,(R Z1657 u80 80),(R u121 Z2973 121),Z4172⟩,⟨⟨Z1137,Z5661,Z1137,Z1137⟩,(R u108 Z2252 108),Z3206,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4696 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1194 71),Z5751,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u101 Z2307 101),Z3263⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R (R Z4900 u8 8) u56 56),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1393 91),Z6920,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2554 52),Z3524⟩,⟨⟨Z724,(R Z5187 u56 56),Z724,Z724⟩,⟨Z1539,(R (R (R Z7775 u35 35) u40 40) u104 104),Z1539,Z1539⟩,(R Z2830 u56 56),Z3866⟩,⟨⟨Z989,(R Z5460 u56 56),Z989,Z989⟩,(R u101 Z1894 101),(R Z3075 u44 44),Z4296⟩⟩,⟨⟨⟨Z173,(R Z4759 u8 8),Z173,Z173⟩,⟨Z1236,Z5860,Z1236,Z1236⟩,(R Z2354 u38 38),Z3295⟩,⟨⟨(R u108 Z600 108),Z5076,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1426 91),(R Z7004 u35 35),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2644 u116 116),Z3589⟩,⟨⟨(R u16 Z796 16),(R Z5308 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u27 Z1565 27),Z2889,(R Z3996 u8 8)⟩,⟨⟨(R u21 Z1044 21),(R Z5505 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 (R u71 Z1999 71) 101),(R u121 Z3144 121),Z4368⟩⟩,⟨⟨⟨Z285,(R Z4796 u8 8),Z285,Z285⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6260 u35 35),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2381,Z3312⟩,⟨⟨(R Z670 u69 69),Z5101,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1499 u85 85),(R (R Z7374 u40 40) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u37 (R u21 Z2716 21) 37),Z3663⟩,⟨⟨Z910,(R Z5359 u56 56),Z910,Z910⟩,(R u16 Z1626 16),(R u121 Z2938 121),Z4100⟩,⟨⟨Z1106,Z5599,Z1106,Z1106⟩,(R Z2193 u44 44),Z3193,Z4492⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R (R Z4855 u8 8) u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R Z1358 u74 74),(R (R Z6624 u40 40) u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2438,Z3441⟩,⟨⟨(R u16 Z686 16),Z5145,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1515,(R (R Z7661 u40 40) u104 104),Z1515,Z1515⟩,Z2793,Z3816⟩,⟨⟨Z932,(R Z5414 u56 56),Z932,Z932⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2977 121),Z4192⟩,⟨⟨Z1141,(R Z5698 u56 56),Z1141,Z1141⟩,(R u108 Z2259 108),Z3210,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4712 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R Z5812 u56 56),Z1203,Z1203⟩,(R u101 Z2316 101),Z3268⟩,⟨⟨(R u27 Z531 27),Z4980,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z6926,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2585,Z3546⟩,⟨⟨(R u71 Z764 71),Z5192,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1543,(R (R Z7807 u40 40) u104 104),Z1543,Z1543⟩,Z2839,Z3875⟩,⟨⟨Z1018,(R Z5477 u56 56),Z1018,Z1018⟩,(R u101 Z1899 101),(R Z3100 u116 116),Z4312⟩⟩,⟨⟨⟨Z184,(R Z4765 u8 8),Z184,Z184⟩,⟨Z1240,(R Z5870 u56 56),Z1240,Z1240⟩,Z2361,Z3300⟩,⟨⟨Z621,(R Z5084 u56 56),Z621,Z621⟩,⟨(R u91 Z1430 91),(R (R Z7014 u40 40) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u52 (R u36 Z2650 36) 52),Z3598⟩,⟨⟨Z830,Z5315,Z830,Z830⟩,(R u91 Z1585 91),(R Z2909 u104 104),(R Z4016 u8 8)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5510,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u121 Z2096 121),Z3158,Z4416⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4807 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6370 u40 40) u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2392,Z3316⟩,⟨⟨(R u16 Z674 16),Z5115,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1503,(R (R Z7504 u40 40) u104 104),Z1503,Z1503⟩,(R u101 Z2738 101),Z3719⟩,⟨⟨Z916,Z5372,Z916,Z916⟩,Z1643,(R u121 Z2943 121),Z4120⟩,⟨⟨Z1111,Z5606,Z1111,Z1111⟩,(R u108 Z2200 108),Z3197,Z4528⟩⟩,⟨⟨⟨Z391,(R Z4874 u8 8),Z391,Z391⟩,⟨(R u91 Z1380 91),(R (R (R Z6723 u4 4) u40 40) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2462 108),Z3447⟩,⟨⟨(R u10 Z690 10),Z5165,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1521,(R (R Z7666 u40 40) u104 104),Z1521,Z1521⟩,Z2797,Z3823⟩,⟨⟨Z936,Z5420,Z936,Z936⟩,(R Z1813 u100 100),(R u121 Z2981 121),Z4220⟩,⟨⟨(R Z1145 u85 85),Z5724,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u108 Z2268 108),Z3237,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1173 u7 7),Z5735,(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R u108 (R Z2274 u100 100) 108),Z3251⟩,⟨⟨(R u65 Z447 65),(R Z4887 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1385 91),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2516 121),Z3491⟩,⟨⟨Z717,Z5177,Z717,Z717⟩,⟨Z1531,(R (R Z7709 u40 40) u104 104),Z1531,Z1531⟩,Z2802,Z3854⟩,⟨⟨(R u91 Z970 91),Z5443,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1880 37),(R u57 (R u27 Z3014 27) 57),Z4256⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4732,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5850,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2329,Z3277⟩,⟨⟨(R u91 Z550 91),Z5066,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z6956,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2592 u98 98),Z3564⟩,⟨⟨(R Z773 u80 80),Z5219,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1550,(R (R Z7817 u40 40) u104 104),Z1550,Z1550⟩,Z2853,Z3882⟩,⟨⟨Z1032,Z5491,Z1032,Z1032⟩,(R u101 Z1941 101),(R u57 Z3118 57),Z4336⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4781 u8 8),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1245,Z6040,Z1245,Z1245⟩,Z2371,Z3305⟩,⟨⟨Z647,Z5090,Z647,Z647⟩,⟨Z1477,(R (R Z7335 u40 40) u104 104),Z1477,Z1477⟩,(R u52 (R u36 Z2661 36) 52),Z3620⟩,⟨⟨Z883,Z5325,Z883,Z883⟩,(R u91 Z1596 91),(R u121 Z2930 121),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u21 Z1099 21),(R Z5581 u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2112,Z3181,Z4448⟩⟩,⟨⟨⟨(R u71 Z334 71),(R (R Z4822 u8 8) u56 56),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1344,(R (R Z6504 u40 40) u104 104),Z1344,Z1344⟩,Z2424,Z3373⟩,⟨⟨Z679,Z5127,Z679,Z679⟩,⟨Z1508,(R (R Z7541 u40 40) u104 104),Z1508,Z1508⟩,(R (R Z2777 u38 38) u56 56),Z3750⟩,⟨⟨Z924,(R Z5404 u56 56),Z924,Z924⟩,Z1654,(R u57 Z2951 57),Z4156⟩,⟨⟨Z1134,(R Z5649 u56 56),Z1134,Z1134⟩,Z2211,Z3202,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1183,(R Z5748 u56 56),Z1183,Z1183⟩,(R u37 Z2285 37),Z3259⟩,⟨⟨(R u10 Z472 10),(R Z4891 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1390 91),(R (R (R Z6860 u4 4) u40 40) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2537,Z3517⟩,⟨⟨(R Z721 u80 80),Z5182,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1536,(R (R (R Z7771 u35 35) u40 40) u104 104),Z1536,Z1536⟩,Z2806,Z3861⟩,⟨⟨(R u91 Z980 91),Z5453,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1890 101),(R u121 (R u91 Z3040 91) 121),Z4284⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4755 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1233,Z5854,Z1233,Z1233⟩,Z2348,Z3291⟩,⟨⟨(R u91 Z558 91),Z5073,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),(R (R Z6984 u40 40) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2639,Z3575⟩,⟨⟨(R u16 Z787 16),(R Z5264 u56 56),(R u16 Z787 16),(R u16 Z787 16)⟩,(R u27 Z1558 27),Z2857,(R Z3984 u8 8)⟩,⟨⟨(R Z1039 u116 116),Z5496,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u101 Z1996 101),(R u121 Z3138 121),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z4793 u8 8),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1250,Z6078,Z1250,Z1250⟩,Z2378,Z3309⟩,⟨⟨(R Z666 u69 69),Z5096,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1495 u85 85),(R (R (R Z7362 u35 35) u40 40) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2700,Z3639⟩,⟨⟨Z901,(R Z5336 u56 56),Z901,Z901⟩,(R u16 Z1620 16),(R u121 Z2934 121),Z4072⟩,⟨⟨(R u21 Z1103 21),Z5591,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u108 Z2155 108),Z3187,Z4464⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4846 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1355,(R (R Z6612 u40 40) u104 104),Z1355,Z1355⟩,Z2432,Z3380⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z5139,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1512,Z7554,Z1512,Z1512⟩,Z2790,Z3810⟩,⟨⟨Z929,Z5409,Z929,Z929⟩,(R Z1658 u80 80),(R u121 Z2974 121),(R Z4176 u56 56)⟩,⟨⟨Z1138,(R Z5676 u56 56),Z1138,Z1138⟩,(R u108 Z2253 108),Z3207,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4700,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1196 u85 85),Z5752,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z2310 101),Z3264⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z4902 u8 8),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1394,Z6921,Z1394,Z1394⟩,(R u52 (R u34 Z2557 34) 52),Z3525⟩,⟨⟨(R u16 Z728 16),(R Z5188 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1540,(R (R Z7803 u40 40) u104 104),Z1540,Z1540⟩,Z2833,Z3868⟩,⟨⟨(R u52 Z1002 52),Z5461,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u101 Z1895 101),(R u108 Z3090 108),(R Z4300 u56 56)⟩⟩,⟨⟨⟨Z175,(R Z4761 u8 8),Z175,Z175⟩,⟨Z1237,(R Z5863 u56 56),Z1237,Z1237⟩,Z2356,Z3297⟩,⟨⟨(R u108 Z611 108),Z5081,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1427 91),(R (R Z7010 u40 40) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2645 u116 116),Z3593⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5312,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R u27 Z1566 27),Z2894,(R Z4000 u8 8)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5506,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 (R u71 Z2000 71) 101),(R u121 Z3149 121),Z4372⟩⟩,⟨⟨⟨Z287,(R Z4800 u8 8),Z287,Z287⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6262 u40 40) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2382,Z3313⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨Z1500,(R (R Z7375 u40 40) u104 104),Z1500,Z1500⟩,(R u101 Z2729 101),Z3666⟩,⟨⟨Z911,Z5360,Z911,Z911⟩,Z1628,(R u121 Z2939 121),(R Z4108 u56 56)⟩,⟨⟨Z1107,Z5601,Z1107,Z1107⟩,(R (R Z2195 u35 35) u44 44),Z3194,Z4504⟩⟩,⟨⟨⟨(R u71 Z380 71),(R Z4856 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u27 Z1377 27),(R (R Z6626 u40 40) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u16 Z2439 16),Z3443⟩,⟨⟨(R u16 Z687 16),Z5146,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1517,(R (R Z7662 u40 40) u104 104),Z1517,Z1517⟩,Z2794,Z3817⟩,⟨⟨Z933,Z5415,Z933,Z933⟩,(R u36 (R u34 Z1726 34) 36),(R u121 Z2978 121),Z4196⟩,⟨⟨(R Z1142 u85 85),(R Z5702 u56 56),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u108 Z2261 108),Z3211,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4716 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1206,Z5829,Z1206,Z1206⟩,(R u101 Z2317 101),Z3270⟩,⟨⟨(R u91 Z541 91),Z5003,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z6929,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2588 u98 98) u116 116),Z3548⟩,⟨⟨(R u71 Z765 71),Z5193,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1545,(R (R Z7809 u40 40) u104 104),Z1545,Z1545⟩,Z2840,Z3876⟩,⟨⟨Z1021,Z5478,Z1021,Z1021⟩,(R u101 Z1901 101),Z3105,Z4316⟩⟩,⟨⟨⟨Z188,(R Z4766 u8 8),Z188,Z188⟩,⟨Z1241,(R Z5871 u56 56),Z1241,Z1241⟩,Z2365,Z3301⟩,⟨⟨(R Z639 u5 5),Z5085,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1447,(R (R Z7015 u40 40) u104 104),Z1447,Z1447⟩,(R u52 Z2651 52),Z3603⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5318,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u91 Z1586 91),(R (R Z2910 u104 104) u116 116),(R Z4020 u8 8)⟩,⟨⟨Z1095,(R Z5528 u56 56),Z1095,Z1095⟩,(R u121 Z2100 121),Z3173,Z4424⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4809 u8 8) u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6460 u35 35),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2401,Z3326⟩,⟨⟨(R u16 Z675 16),Z5116,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1504,Z7509,Z1504,Z1504⟩,(R u101 Z2740 101),Z3722⟩,⟨⟨Z918,(R Z5386 u56 56),Z918,Z918⟩,Z1645,(R u121 Z2945 121),Z4128⟩,⟨⟨Z1112,Z5607,Z1112,Z1112⟩,(R u108 Z2201 108),Z3198,Z4532⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R Z4876 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1381 91),(R (R (R Z6771 u4 4) u40 40) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2467 108),Z3449⟩,⟨⟨Z691,Z5171,Z691,Z691⟩,⟨Z1526,(R (R (R Z7697 u35 35) u40 40) u104 104),Z1526,Z1526⟩,Z2798,Z3824⟩,⟨⟨(R u27 Z941 27),(R Z5427 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z1814 u100 100),(R u121 Z2982 121),Z4232⟩,⟨⟨(R Z1146 u85 85),(R Z5728 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u108 (R Z2270 u100 100) 108),Z3239,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1180 71),Z5736,(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R u108 (R Z2275 u100 100) 108),Z3252⟩,⟨⟨(R u65 Z450 65),(R Z4888 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R (R Z6850 u4 4) u35 35),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2519 121),Z3495⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5178,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1532,(R (R Z7710 u40 40) u104 104),Z1532,Z1532⟩,Z2803,Z3858⟩,⟨⟨(R u91 Z971 91),(R Z5450 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1885 37),(R u57 (R u27 Z3015 27) 57),Z4264⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4751 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1229,Z5851,Z1229,Z1229⟩,Z2341,Z3280⟩,⟨⟨(R u91 Z554 91),Z5067,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R Z6973 u35 35),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2593 u98 98) u116 116),Z3566⟩,⟨⟨(R u16 Z778 16),Z5221,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1551,Z2854,Z3890⟩,⟨⟨Z1036,Z5492,Z1036,Z1036⟩,Z1958,(R u121 Z3132 121),Z4340⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z4782 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1246,(R Z6068 u35 35),Z1246,Z1246⟩,Z2374,Z3306⟩,⟨⟨Z648,Z5091,Z648,Z648⟩,⟨Z1483,(R (R Z7345 u40 40) u104 104),Z1483,Z1483⟩,(R u52 Z2662 52),Z3632⟩,⟨⟨Z894,Z5326,Z894,Z894⟩,(R u91 Z1597 91),(R u121 Z2931 121),(R Z4040 u8 8)⟩,⟨⟨(R u21 Z1100 21),(R Z5582 u56 56),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2117,Z3182,Z4452⟩⟩,⟨⟨⟨(R u71 Z335 71),(R Z4826 u8 8),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1348,(R (R (R Z6570 u35 35) u40 40) u104 104),Z1348,Z1348⟩,Z2427,Z3375⟩,⟨⟨Z680,(R Z5134 u56 56),Z680,Z680⟩,⟨Z1509,(R (R Z7543 u40 40) u104 104),Z1509,Z1509⟩,Z2780,Z3752⟩,⟨⟨Z925,Z5405,Z925,Z925⟩,(R Z1655 u80 80),(R u57 Z2952 57),Z4164⟩,⟨⟨Z1135,Z5656,Z1135,Z1135⟩,Z2222,Z3203,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1184 71),(R Z5749 u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R u37 Z2291 37),Z3260⟩,⟨⟨(R u10 Z475 10),(R (R Z4898 u8 8) u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1391 91),(R (R (R Z6861 u4 4) u40 40) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2541,Z3519⟩,⟨⟨(R Z722 u74 74),(R Z5183 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1537,(R (R (R Z7773 u35 35) u40 40) u104 104),Z1537,Z1537⟩,Z2824,Z3862⟩,⟨⟨(R u91 Z982 91),Z5455,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1891 101),(R u121 (R u91 Z3041 91) 121),Z4288⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4756 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1234,(R Z5857 u56 56),Z1234,Z1234⟩,(R Z2351 u38 38),Z3292⟩,⟨⟨Z560,Z5074,Z560,Z560⟩,⟨(R u91 Z1424 91),Z6986,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2641 u116 116),Z3578⟩,⟨⟨(R u16 Z789 16),Z5297,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u27 Z1559 27),Z2858,(R Z3988 u8 8)⟩,⟨⟨(R Z1040 u116 116),(R Z5503 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u101 (R u71 Z1997 71) 101),(R u121 Z3142 121),Z4360⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4794 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1251,Z6080,Z1251,Z1251⟩,Z2379,Z3310⟩,⟨⟨(R Z668 u69 69),(R Z5098 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1496,(R (R Z7371 u40 40) u104 104),Z1496,Z1496⟩,(R u37 Z2703 37),Z3641⟩,⟨⟨(R Z906 u2 2),Z5341,(R Z906 u2 2),(R Z906 u2 2)⟩,Z1621,(R u121 Z2936 121),Z4080⟩,⟨⟨(R u21 Z1104 21),(R Z5594 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R (R Z2168 u74 74) u98 98),Z3188,Z4468⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4847 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R Z1356 u74 74),(R (R Z6618 u40 40) u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2434,Z3415⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z5141,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1513,(R (R Z7635 u40 40) u104 104),Z1513,Z1513⟩,Z2791,Z3813⟩,⟨⟨Z930,(R Z5412 u56 56),Z930,Z930⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2975 121),Z4180⟩,⟨⟨Z1139,Z5691,Z1139,Z1139⟩,(R u108 Z2255 108),Z3208,Z4604⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4704,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1201,(R Z5807 u56 56),Z1201,Z1201⟩,(R u101 Z2311 101),Z3265⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4908,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u27 Z1395 27),(R Z6923 u35 35),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u34 Z2560 34),Z3540⟩,⟨⟨(R u71 Z761 71),Z5190,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1541,(R (R Z7805 u40 40) u104 104),Z1541,Z1541⟩,Z2837,Z3873⟩,⟨⟨(R Z1010 u4 4),Z5462,(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R u101 Z1896 101),(R u108 Z3094 108),Z4304⟩⟩,⟨⟨⟨Z178,(R Z4762 u8 8),Z178,Z178⟩,⟨Z1238,(R Z5864 u56 56),Z1238,Z1238⟩,Z2358,Z3298⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5082,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1428 91),(R (R Z7011 u40 40) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2646,Z3594⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5313,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R u91 Z1580 91),Z2900,(R Z4004 u8 8)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5507,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u57 Z2067 57),(R u121 Z3150 121),Z4380⟩⟩,⟨⟨⟨Z289,(R Z4802 u8 8),Z289,Z289⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6270,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2388,Z3314⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z5111 u56 56),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1501,(R (R Z7376 u40 40) u104 104),Z1501,Z1501⟩,(R u101 Z2732 101),Z3670⟩,⟨⟨Z913,Z5366,Z913,Z913⟩,Z1634,(R u121 Z2940 121),Z4112⟩,⟨⟨Z1108,Z5602,Z1108,Z1108⟩,(R u108 Z2197 108),Z3195,Z4520⟩⟩,⟨⟨⟨(R u71 Z382 71),(R Z4858 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1378 91),(R (R Z6628 u40 40) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u16 Z2445 16),Z3445⟩,⟨⟨(R u10 Z688 10),Z5147,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1518,(R (R Z7664 u40 40) u104 104),Z1518,Z1518⟩,Z2795,Z3818⟩,⟨⟨Z934,Z5417,Z934,Z934⟩,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R u121 Z2979 121),Z4204⟩,⟨⟨(R Z1143 u85 85),(R Z5703 u56 56),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u108 Z2262 108),Z3219,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4720 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1212,(R Z5847 u56 56),Z1212,Z1212⟩,(R u101 Z2320 101),Z3271⟩,⟨⟨(R u91 Z544 91),Z5011,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),Z6930,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2589 u116 116),Z3550⟩,⟨⟨Z766,(R Z5204 u56 56),Z766,Z766⟩,⟨Z1546,(R (R Z7810 u40 40) u104 104),Z1546,Z1546⟩,Z2841,Z3879⟩,⟨⟨Z1026,Z5481,Z1026,Z1026⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z4320⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4767 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1242,(R (R (R Z5998 u4 4) u40 40) u104 104),Z1242,Z1242⟩,Z2367,Z3302⟩,⟨⟨(R Z640 u5 5),Z5086,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1455 21),Z7026,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u52 (R u36 Z2655 36) 52),Z3604⟩,⟨⟨(R u65 Z859 65),Z5321,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u91 Z1590 91),(R (R Z2911 u104 104) u116 116),(R Z4024 u8 8)⟩,⟨⟨(R u21 Z1096 21),Z5529,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u121 Z2102 121),Z3174,Z4428⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4810 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,(R (R Z6462 u40 40) u104 104),Z1307,Z1307⟩,Z2404,Z3339⟩,⟨⟨(R u10 Z676 10),Z5120,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1505,(R (R Z7514 u40 40) u104 104),Z1505,Z1505⟩,Z2753,Z3742⟩,⟨⟨Z920,Z5401,Z920,Z920⟩,Z1647,(R u57 Z2947 57),Z4140⟩,⟨⟨Z1114,Z5636,Z1114,Z1114⟩,(R u108 Z2203 108),Z3199,Z4536⟩⟩,⟨⟨⟨Z406,(R Z4882 u8 8),Z406,Z406⟩,⟨(R u91 Z1382 91),(R (R (R Z6798 u4 4) u40 40) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u108 Z2473 108),Z3469⟩,⟨⟨Z705,Z5172,Z705,Z705⟩,⟨Z1527,(R Z7699 u35 35),Z1527,Z1527⟩,Z2799,Z3825⟩,⟨⟨(R u27 Z945 27),Z5431,(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z1815 u100 100),Z2998,Z4236⟩,⟨⟨Z1147,Z5732,Z1147,Z1147⟩,(R u108 (R Z2271 u100 100) 108),Z3241,Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21444 ok21444)
