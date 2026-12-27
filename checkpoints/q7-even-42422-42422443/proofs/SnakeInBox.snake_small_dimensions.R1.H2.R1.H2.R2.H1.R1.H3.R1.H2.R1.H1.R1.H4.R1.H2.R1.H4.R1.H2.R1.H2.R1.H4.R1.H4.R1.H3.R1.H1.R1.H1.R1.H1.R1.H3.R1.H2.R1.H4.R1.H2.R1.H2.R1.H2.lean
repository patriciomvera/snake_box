import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s37283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 9445732855025110859812) (lf 57349)) (node (lf 92919941079177) (lf 9150341748868272947224) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1135009372222488634) (lf 1712209) (lf 1712209)) (node (lf 139104127639781) (lf 990900777659367494) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7379454317793297612932) (lf 3178845) (lf 9445795918614033694780) (lf 7379454317793297612932)) (node (lf 417831) (lf 6641584557038233780252) (lf 417831) (lf 417831)) (node (lf 14832853203) (lf 9298276004821570879540) (lf 14832853203) (lf 14832853203)) (node (lf 2023635) (lf 738665108498317320) (lf 2023635) (lf 2023635))) (node (node (lf 12416393353) (lf 702645109250031640) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472891) (lf 1080987066340999196) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338129) (lf 1144046261109768278) (lf 6510338129) (lf 6510338129)) (node (lf 68727732019293) (lf 738667307521572876) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1843357) (lf 1026926277485690944) (lf 1843357) (lf 1843357)) (node (lf 127008023060679) (lf 8486313014205142695976) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643271) (lf 1044912086343639052) (lf 128108608643271) (lf 128108608643271)) (node (lf 14167680482238152835136) (lf 1044919782924959770) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1204359) (lf 3244337) (lf 1044943972181000234) (lf 1204359)) (node (lf 1342130966965346338) (lf 900822190256504856) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14698586323) (lf 1117015864433901664) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 1062963873282097232) (lf 1957999) (lf 1957999))) (node (node (lf 148439304486918) (lf 3424615) (lf 9445732873716808532038) (lf 148439304486918)) (node (lf 9076653869361316282518) (lf 1135001674567352348) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 131954818678848) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564565) (lf 1062924286098227208) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539877081226) (lf 810733704162213916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808193998979228) (lf 1080956280149180446) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821457) (lf 1144052859924365436) (lf 17248821457) (lf 17248821457)) (node (lf 141304224768189) (lf 1071933684510441484) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 55528894275619) (lf 1135023663659057236) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399305) (lf 9150449844055423057960) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738601) (lf 1112518860668239898) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956250849) (lf 8117504225823265783834) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 1062971565098647594) (lf 11074117765)) (node (lf 7449468971) (lf 9150539907251877609496) (lf 7449468971) (lf 7449468971)) (node (lf 6376054855) (lf 1008916279371497518) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762366017742) (lf 1071978769118249054) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3556974611) (lf 3260783) (lf 8707908152260916215888) (lf 3556974611)) (node (lf 16711622837) (lf 8412526031313100505116) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 1117009269243183188) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2040055) (lf 8781541966586139164680) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 954855485616971816) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 8265105202209998159902) (lf 17114325179) (lf 17114325179)) (node (lf 64328745951333) (lf 1112497968739041288) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445872513899808129212) (lf 9445624755439914237964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499013) (lf 139654083993726) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695883) (lf 8265105207707556298792) (lf 1695883) (lf 1695883)) (node (lf 136904835899561) (lf 114361222430762) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 936838887815594020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 891803995751907463) (lf 3162443) (lf 8191291220809935880252) (lf 891803995751907463)) (node (lf 1482931) (lf 9298194924635115274264) (lf 1482931) (lf 1482931)) (node (lf 8120967253) (lf 7822257255745224917044) (lf 8120967253) (lf 8120967253)) (node (lf 1153054011731837160) (lf 8190984947447971807240) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268893331) (lf 3539321) (lf 8781713150650979549278) (lf 10268893331)) (node (lf 1126003273486450842) (lf 963880281889751068) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862863) (lf 1135043458961997944) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523849851) (lf 9445732839631948070920) (lf 8523849851) (lf 8523849851))) (node (node (lf 12819095707) (lf 837765197531136046) (lf 12819095707) (lf 12819095707)) (node (lf 581699) (lf 6641611585233067819048) (lf 581699) (lf 581699)) (node (lf 134705812644005) (lf 1062924286836965384) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106302) (lf 8707908114877520871436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15503532199) (lf 6198817661073102192664) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 9298275998224501112872) (lf 6376005711) (lf 6376005711)) (node (lf 7181459499) (lf 1112503469786923068) (lf 7181459499) (lf 7181459499)) (node (lf 3244303) (lf 8707755005684329529380) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 8781713118765142343716) (lf 155655)) (node (lf 128105521160357) (lf 131952939302936) (lf 128105521160357) (lf 128105521160357)) (node (lf 184724396580942) (lf 117661167353942) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057823917) (lf 1112519963132674118) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17985282052) (lf 3293533) (lf 8560226107782356140102) (lf 17985282052)) (node (lf 1515687) (lf 8412471988117571960860) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 131954818629690) (lf 16846151899) (lf 16846151899)) (node (lf 2056371) (lf 8117306057544056471560) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 837753102903230488) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557138605) (lf 8486529180390187106332) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838173) (lf 1144046261780856928) (lf 8657838173) (lf 8657838173)) (node (lf 70926889492541) (lf 8191093036038052151308) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880251736216) (lf 1144019867797536832) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1035945575865450695) (lf 9371756729744811786280) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 131407143526599) (lf 1062947927746248716) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002337) (lf 7674692296060883664922) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335443) (lf 3391797) (lf 990906273405468714) (lf 1335443)) (node (lf 130304812884109) (lf 8412553050711841521688) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 1117018063457157220) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538449985582) (lf 1071971068510322768) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155209) (lf 3211625) (lf 8781713137456840015942) (lf 1155209)) (node (lf 3825639449) (lf 7822203199355556839452) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 8486466149786613104704) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114389) (lf 7674692286165279014920) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241361947) (lf 1026906486276390940) (lf 6241361947) (lf 6241361947)) (node (lf 8523358271) (lf 1080959578684112926) (lf 8523358271) (lf 8523358271)) (node (lf 6778806307) (lf 1112473779482869768) (lf 6778806307) (lf 6778806307)) (node (lf 141304224719085) (lf 8117414146134136815628) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773348921001831055364) (lf 131956428857440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 745551) (lf 1008916278968844328) (lf 745551) (lf 745551)) (node (lf 132506789404901) (lf 1112497970618089508) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171700928) (lf 8781587012478017601562) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 73735) (lf 3350935) (lf 1071984262045827114) (lf 73735)) (node (lf 15973466287) (lf 9150548914451132366872) (lf 15973466287) (lf 15973466287)) (node (lf 122609976533143) (lf 1117002670428586030) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762097385646) (lf 1071986465699643500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704687645) (lf 3482023) (lf 9445795929609149972560) (lf 5704687645)) (node (lf 16711622825) (lf 9297969746852769595420) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976408625308) (lf 131956429357152) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2039929) (lf 8560226073697495678984) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 131952670171176) (lf 14832345229) (lf 14832345229)) (node (lf 9371810785588751483038) (lf 9298194927933650157598) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 107598678076773038304280612) (lf 1112503466297262088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023726687) (lf 8707800028486463782924) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8412490009117514285188) (lf 5829873772398985314328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053962173398220938) (lf 8486511172588747358248) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 136904835670185) (lf 120958292295722) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227913) (lf 1062939679261016100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972292462395396) (lf 3293515) (lf 9445669817824467091516) (lf 1188972292462395396)) (node (lf 33538930286629) (lf 774706007795548188) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248956272724) (lf 9150422829054728552500) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153054011597586640) (lf 9445363544462503018504) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14429642899) (lf 3391869) (lf 9445795942803289505896) (lf 14429642899)) (node (lf 35738222026781) (lf 1117002669220626460) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579599) (lf 1080987070099095636) (lf 140202699579599) (lf 140202699579599)) (node (lf 8523833403) (lf 8781713103371979554824) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 1026916381881040942) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369576581) (lf 8264925063722461151272) (lf 15369576581) (lf 15369576581)) (node (lf 15906676901) (lf 806234502648332300) (lf 15906676901) (lf 15906676901)) (node (lf 2105473) (lf 9445795892225754628108) (lf 2105473) (lf 2105473))) (node (node (lf 15503581351) (lf 7822131139562495524888) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 109962841129006) (lf 7449731143) (lf 7449731143)) (node (lf 15906726115) (lf 1112511166368432188) (lf 15906726115) (lf 15906726115)) (node (lf 3178773) (lf 8191291207615796346916) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 990895278289027114) (lf 548883)) (node (lf 1044936279962468516) (lf 9297942723055982067736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16174948557) (lf 1008922876307046484) (lf 16174948557) (lf 16174948557)) (node (lf 139104127590573) (lf 990906275217506384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11611119757) (lf 3277151) (lf 8191345269503022563398) (lf 11611119757)) (node (lf 1466535) (lf 9297915703657241051164) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 1080987068354265146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9224480056518695862450) (lf 8781388844198808289288) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404368998033204142098) (lf 1008889888743620632) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905971885) (lf 9150620974244193681436) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490653) (lf 1080990369707769956) (lf 141302345490653) (lf 141302345490653)) (node (lf 68726792364093) (lf 9445471633052583362572) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6644080675) (lf 126457260105830) (lf 6644080675) (lf 6644080675)) (node (lf 1035945575865442438) (lf 1080966176425066536) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266394278) (lf 1153019920293822476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358969537) (lf 8707709964190497603610) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 73733) (lf 3408183) (lf 1071971067906097194) (lf 73733)) (node (lf 129754989961356) (lf 8486367048604578218008) (lf 129754989961356) (lf 129754989961356)) (node (lf 7852499029) (lf 139654084264062) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735783) (lf 1153035862407045200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13959790728) (lf 3178861) (lf 8560280156475442823248) (lf 13959790728)) (node (lf 8120705081) (lf 1080959578549895196) (lf 8120705081) (lf 8120705081)) (node (lf 121510733455517) (lf 9371954901322555981888) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549813) (lf 8707709954294892953608) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878285) (lf 1134992877333479452) (lf 4093878285) (lf 4093878285)) (node (lf 4228243487) (lf 8412526032412612132894) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 74770213584904) (lf 15772459235) (lf 15772459235)) (node (lf 141304224522429) (lf 8781496932788888633356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125905424130211) (lf 1035953267949748324) (lf 125905424130211) (lf 125905424130211)) (node (lf 876635) (lf 1117002670025932840) (lf 876635) (lf 876635)) (node (lf 136905372803303) (lf 990890335318802468) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482761497348356702400) (lf 9445723842328297963546) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 188423) (lf 3522881) (lf 7674737350748855124028) (lf 188423)) (node (lf 167130062766120) (lf 1080987066072563736) (lf 167130062766120) (lf 167130062766120)) (node (lf 1108007568553853078) (lf 1080987067548958766) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507192107217) (lf 1153057310265835630) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10182981059645284696068) (lf 3473779) (lf 9445732885811436437596) (lf 10182981059645284696068)) (node (lf 94905178124558541550665770) (lf 8412553052910864777244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701855) (lf 1035953272043389028) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943288) (lf 8191345235418162102280) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1302559) (lf 95669055479854) (lf 1302559) (lf 1302559)) (node (lf 8657575993) (lf 837764099965665320) (lf 8657575993) (lf 8657575993)) (node (lf 128108474425509) (lf 999873890375589896) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358985967) (lf 8560280119092047478796) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 1810637) (lf 9371954888128416448552) (lf 1810637) (lf 1810637)) (node (lf 9150666052579047833768) (lf 130853897093162) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178765) (lf 8191201135623248773156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490004103) (lf 3244369) (lf 9445723861019995635772) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 7895918118056491204636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 131954818580532) (lf 1794139) (lf 1794139)) (node (lf 111830139851395718072385586) (lf 7305604282303086018568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 9150539909450900865052) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 1080987070233313366) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980598971) (lf 7305604284502109274124) (lf 16980598971) (lf 16980598971))) (node (node (lf 1302681) (lf 1144009972192886830) (lf 1302681) (lf 1302681)) (node (lf 125358017413252) (lf 9150368779262130241576) (lf 125358017413252) (lf 125358017413252)) (node (lf 57731273482311) (lf 846775145632071692) (lf 57731273482311) (lf 57731273482311)) (node (lf 70927023808609) (lf 7674584209669826576410) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3825541157) (lf 9150296712871999160344) (lf 3825541157) (lf 3825541157)) (node (lf 909391) (lf 837768498280611892) (lf 909391) (lf 909391)) (node (lf 1126030764565946594) (lf 1071960077420576828) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293461) (lf 9445669804630327558180) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1153024867290284074) (lf 1138821)) (node (lf 1044936279962452104) (lf 8412526029114077249560) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16175079633) (lf 131955758039126) (lf 16175079633) (lf 16175079633)) (node (lf 8855504637150434525356) (lf 999913474472263760) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3154370567) (lf 3424613) (lf 9445723866517553774662) (lf 3154370567)) (node (lf 2023615) (lf 109962706780188) (lf 2023615) (lf 2023615)) (node (lf 68725718605853) (lf 9150620990736868098106) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131061) (lf 936823494652805128) (lf 8121131061) (lf 8121131061))) (node (node (lf 6862900449933387776138) (lf 1134990678310223896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401697964) (lf 9298275991627431346204) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821471) (lf 1117024664419237990) (lf 17248821471) (lf 17248821471)) (node (lf 114852565098911132447113276) (lf 990868890009813004) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15235063971) (lf 1008922874092453972) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 900825489865179176) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 936847139119169562) (lf 1908841) (lf 1908841)) (node (lf 141304224751841) (lf 8191246166121964421146) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 303109) (lf 3522871) (lf 1062970465587003434) (lf 303109)) (node (lf 7449468971) (lf 131954818351128) (lf 7449468971) (lf 7449468971)) (node (lf 134155184283858) (lf 8264979110216524578862) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735727) (lf 1062970470351863900) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 3309933) (lf 8560289163674697580624) (lf 10403111059)) (node (lf 94300641436780481642561560) (lf 7084360458003596869660) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103322218701) (lf 1144046259633373248) (lf 139103322218701) (lf 139103322218701)) (node (lf 991351) (lf 8117459179931387346952) (lf 991351) (lf 991351))) (node (node (lf 10478164998020038606860) (lf 837761894164414504) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 8264979101420431556638) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 846775145363636232) (lf 15772442787) (lf 15772442787)) (node (lf 139104127525053) (lf 8191246158425383026700) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 95119098552453) (lf 1144039659006836836) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925325) (lf 8486457129393218813992) (lf 1925325) (lf 1925325)) (node (lf 136904835915945) (lf 1153019921904435236) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260675) (lf 8781713113267584204826) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 8707755018878469062716) (lf 11208302727)) (node (lf 434227) (lf 1080989265095852056) (lf 434227) (lf 434227)) (node (lf 5839167513) (lf 9298194936729743179822) (lf 5839167513) (lf 5839167513)) (node (lf 141303419347177) (lf 6936606350433440595976) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080579607) (lf 3408249) (lf 8781713149551467921500) (lf 2080579607)) (node (lf 138001394393243) (lf 1080969474154692636) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 1117019164847833190) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153058410315284664) (lf 9445723832432693313544) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6375596055) (lf 13423181963) (lf 6375596055) (lf 6375596055)) (node (lf 12953559225) (lf 1026915284315570216) (lf 12953559225) (lf 12953559225)) (node (lf 134706081112293) (lf 1044909888327450632) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358756543) (lf 8560289126291302236172) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6912532515) (lf 8486204919017992585240) (lf 6912532515) (lf 6912532515)) (node (lf 14832738445) (lf 9150620980841263448104) (lf 14832738445) (lf 14832738445)) (node (lf 7315742819) (lf 891816088298897468) (lf 7315742819) (lf 7315742819)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11342651529) (lf 3162451) (lf 9445732868219250393148) (lf 11342651529)) (node (lf 9002857885867424759972) (lf 9150296715071022415900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 9298167918430513791028) (lf 6241869851) (lf 6241869851)) (node (lf 2007251) (lf 8559982879317617229832) (lf 2007251) (lf 2007251))) (node (node (lf 204809) (lf 3178881) (lf 204809) (lf 204809)) (node (lf 68723570810909) (lf 1080981568782778396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1080989269256601686) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 8559982881516640485388) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286297) (lf 1008908580441292858) (lf 1286297) (lf 1286297)) (node (lf 12027736550504854511682) (lf 7084360464600666636328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214755541699262988326) (lf 936847138179645452) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926889590849) (lf 891797393312661530) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 57728185999397) (lf 6862945483724127797272) (lf 57728185999397) (lf 57728185999397)) (node (lf 14966972615) (lf 1008905284121002036) (lf 14966972615) (lf 14966972615)) (node (lf 200119438647402) (lf 936857586157355078) (lf 200119438647402) (lf 200119438647402)) (node (lf 3244315) (lf 8781641061171104284708) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 8707908128071660404772) (lf 155653)) (node (lf 128104447402149) (lf 109962706747416) (lf 128104447402149) (lf 128104447402149)) (node (lf 184724396580942) (lf 1008911881190768704) (lf 184724396580942) (lf 184724396580942)) (node (lf 130307900350637) (lf 1044943977214443590) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1155211) (lf 3195229) (lf 9445804925813288452156) (lf 1155211)) (node (lf 93696104730989123072213014) (lf 6862945485923151052828) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 8265006138411358617658) (lf 16846135515) (lf 16846135515)) (node (lf 2023603) (lf 6936714436824497684488) (lf 2023603) (lf 2023603))) (node (node (lf 101165338640520) (lf 711652313336627224) (lf 101165338640520) (lf 101165338640520)) (node (lf 103916399665325) (lf 9150593952646429409308) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838175) (lf 9150621011627589025888) (lf 8657838175) (lf 8657838175)) (node (lf 68727732019261) (lf 7305649320498383061004) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1581209) (lf 131954281373760) (lf 1581209) (lf 1581209)) (node (lf 118210990497927) (lf 1080962877890134056) (lf 118210990497927) (lf 118210990497927)) (node (lf 131407277777095) (lf 1044933529236733964) (lf 131407277777095) (lf 131407277777095)) (node (lf 14167680481138641207360) (lf 1062934181702877210) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1335431) (lf 3309873) (lf 1062958370958917674) (lf 1335431)) (node (lf 103915460010125) (lf 7822257240352062128152) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 1135030262943416416) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291535) (lf 1112518864292118608) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 148439304617990) (lf 3457383) (lf 8707908146763358076998) (lf 148439304617990)) (node (lf 1515577) (lf 6641611578635998052380) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 1117002671636545600) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852564533) (lf 1071931485487185928) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 954848892238331932) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 9150341752166807830558) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564942032) (lf 806221308240166920) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139105067180253) (lf 1152998479011069964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528894308389) (lf 1026938372113596502) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012041) (lf 9298023796645367906344) (lf 15638012041) (lf 15638012041)) (node (lf 1621353597059760168) (lf 98417296883748) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 141303956250817) (lf 8191291202118238208026) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1155205) (lf 3506491) (lf 1071978764487606314) (lf 1155205)) (node (lf 12752117926) (lf 9298113859841822457880) (lf 12752117926) (lf 12752117926)) (node (lf 5839052823) (lf 1026930677881012270) (lf 5839052823) (lf 5839052823)) (node (lf 9372026984762366017710) (lf 1062977067421630568) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3557007385) (lf 3285391) (lf 8781695128555888640080) (lf 3557007385)) (node (lf 12953526441) (lf 8486313007608072929308) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344028) (lf 1008923977697722454) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2089207) (lf 9445624753240890982408) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 963862688562855976) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 8486511167091189219358) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971941) (lf 936823494652878856) (lf 59930430971941) (lf 59930430971941)) (node (lf 9335178535360133824700) (lf 8117504218126684389388) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 1135043454868357240) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925339) (lf 1080981569588084776) (lf 1925339) (lf 1925339)) (node (lf 136905372803273) (lf 114357195898922) (lf 136905372803273) (lf 136905372803273)) (node (lf 3383707) (lf 990882084149346340) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3195211) (lf 8560226102284798001212) (lf 1122313)) (node (lf 1532083) (lf 1117024659184746520) (lf 1532083) (lf 1532083)) (node (lf 6510256153) (lf 8264979113515059462196) (lf 6510256153) (lf 6510256153)) (node (lf 1085498367919587536) (lf 8559919828922833928200) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268893319) (lf 3187075) (lf 9445795937305731367006) (lf 10268893319)) (node (lf 1126004372998078618) (lf 1008916278163537948) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 8265105231896812109908) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615723) (lf 8707908112678497615880) (lf 8389615723) (lf 8389615723))) (node (node (lf 14966579355) (lf 864786795295408174) (lf 14966579355) (lf 14966579355)) (node (lf 680003) (lf 6862972514117985091624) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1112518859460280328) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099733975230) (lf 8781695091172493295628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745419427) (lf 6420178589958019465240) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 9372062974519473537064) (lf 7449747535) (lf 7449747535)) (node (lf 8255266859) (lf 990895284127760444) (lf 8255266859) (lf 8255266859)) (node (lf 3260687) (lf 8781541981979301953572) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286727) (lf 3195173) (lf 9445804912619148918820) (lf 286727)) (node (lf 128104447385737) (lf 1116987275789402136) (lf 128104447385737) (lf 128104447385737)) (node (lf 184724396580942) (lf 123158725492832) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091597) (lf 1153057307581481030) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 17985404941) (lf 3342685) (lf 8707800060372300988486) (lf 17985404941)) (node (lf 1515671) (lf 8486258964412544385052) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 1117002671233892410) (lf 14967070875) (lf 14967070875)) (node (lf 1859795) (lf 8191093033839028895752) (lf 1859795) (lf 1859795))) (node (node (lf 32437673615379) (lf 864774700667502616) (lf 32437673615379) (lf 32437673615379)) (node (lf 139101174472885) (lf 1080989265364287516) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 9298276029010826690656) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889361469) (lf 8560027917512914272268) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1335331) (lf 117661167083606) (lf 1335331) (lf 1335331)) (node (lf 963883583378350214) (lf 7084387486198430908456) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 127008828350631) (lf 1062926485860220940) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304359002305) (lf 8117414153830718210074) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 729663413244969092) (lf 3424565) (lf 999913472794427434) (lf 729663413244969092)) (node (lf 103365704188044) (lf 8486340027006813945880) (lf 103365704188044) (lf 103365704188044)) (node (lf 981902380739747986) (lf 1117019162968784998) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13503584176538181550126) (lf 1112519963803762768) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14026907785) (lf 3228009) (lf 9445795924111591833670) (lf 14026907785)) (node (lf 8120639541) (lf 7895990175650529263644) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 1080987068756918336) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114357) (lf 8117414143935113560072) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 1035913685531148316) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 6862999530218191224862) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 738665109102297096) (lf 7181492323) (lf 7181492323)) (node (lf 141304224719037) (lf 8191201122429109239820) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348927598900822020) (lf 131956428505155) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 876623) (lf 1026930677478359080) (lf 876623) (lf 876623)) (node (lf 136904835916005) (lf 936847139790258212) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506747171569856) (lf 9445669799132769419290) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1153049056546455594) (lf 1543577607)) (node (lf 130854635823270) (lf 9298122867041077215256) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951430) (lf 1144024268192858158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372022478413690945710) (lf 1112519965682810988) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182836931263069306884) (lf 3359091) (lf 9445804936808404729936) (lf 10182836931263069306884)) (node (lf 16711622809) (lf 7084387479601361141788) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1117015866312949856) (lf 1826911) (lf 1826911)) (node (lf 8121131113) (lf 8707800026287440527368) (lf 8121131113) (lf 8121131113))) (node (node (lf 14832607389) (lf 1116985075893731368) (lf 14832607389) (lf 14832607389)) (node (lf 1581121) (lf 1117024659587399710) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170596) (lf 990866690986631176) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 115457138711704186634747966) (lf 8781587004781436207116) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526037914533249156) (lf 6198808653873847435288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712333) (lf 1080987067146305576) (lf 1712333) (lf 1712333)) (node (lf 9150666052579048063176) (lf 127555362160682) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260681) (lf 1071946878649974820) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098481635332) (lf 3342667) (lf 8191345264005464424508) (lf 9740061028098481635332)) (node (lf 4094107701) (lf 6420178592157042720796) (lf 4094107701) (lf 4094107701)) (node (lf 1549291054145634328) (lf 9297996781644673400884) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1007733) (lf 6051225685288554807304) (lf 1007733) (lf 1007733))) (node (node (lf 10671546503) (lf 3416479) (lf 9445804952201567518828) (lf 10671546503)) (node (lf 68723839311931) (lf 7896161312436369653788) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 9150593983432754987092) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114833147) (lf 9445795890026731372552) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671595673) (lf 131953073414190) (lf 10671595673) (lf 10671595673)) (node (lf 15369674957) (lf 8412499016312405999656) (lf 15369674957) (lf 15369674957)) (node (lf 16443547813) (lf 76969236840460) (lf 16443547813) (lf 16443547813)) (node (lf 70927023841401) (lf 9445804899425009385484) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503515783) (lf 8264852997332330070040) (lf 15503515783) (lf 15503515783)) (node (lf 647239) (lf 1035923583350390830) (lf 647239) (lf 647239)) (node (lf 16846266603) (lf 1044938479656304700) (lf 16846266603) (lf 16846266603)) (node (lf 3195157) (lf 8560226089090658467876) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3326245) (lf 999902477677985834) (lf 548899)) (node (lf 1044928033423917192) (lf 6862999526919656341528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353737) (lf 131955623821396) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127393965) (lf 1112510068198965328) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758603405) (lf 3318163) (lf 8560280150977884684358) (lf 13758603405)) (node (lf 1466519) (lf 810742501396086812) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 9150593969139103825978) (lf 1810525) (lf 1810525)) (node (lf 2007157) (lf 9445471630853560107016) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426366930962) (lf 1026904287253135384) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905971869) (lf 9298194926834138529820) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321437) (lf 9150621013826612281444) (lf 15101321437) (lf 15101321437)) (node (lf 114852675792889672658419772) (lf 846753699786473484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2886000675) (lf 16107765899) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 9150422822457658785832) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 1153057303689166860) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358904033) (lf 8781496940485470027802) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 1153035862406725674) (lf 2483101701)) (node (lf 1062952877763625100) (lf 9298023787849274884120) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 761941) (lf 6862999539014284247086) (lf 761941) (lf 761941)) (node (lf 132507192058063) (lf 1153057308252569680) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 3195245) (lf 8707854109065387671632) (lf 1204243)) (node (lf 3825541145) (lf 9150368772665060474908) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928845) (lf 9150620994035402981440) (lf 123709890928845) (lf 123709890928845)) (node (lf 16443547861) (lf 8781496930589865377800) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361933) (lf 810734803673841694) (lf 6241361933) (lf 6241361933)) (node (lf 8523341871) (lf 8486313008707584557086) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 98415417835528) (lf 15369789603) (lf 15369789603)) (node (lf 139104664527069) (lf 9445579719443640451084) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413499043) (lf 131956697292900) (lf 99517413499043) (lf 99517413499043)) (node (lf 1486246157188972610) (lf 1144024267790204968) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132506789404873) (lf 990882085961695268) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162371) (lf 8707863086577828479002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3547567) (lf 8117459208518689669180) (lf 319495)) (node (lf 20401471528) (lf 9150593950447406153752) (lf 20401471528) (lf 20401471528)) (node (lf 9076798001593970114710) (lf 9150593962542034059310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363561) (lf 5682227753418909384712) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981059645553131524) (lf 3539315) (lf 8707908158857985982556) (lf 10182981059645553131524)) (node (lf 94905178124558541550665754) (lf 8486340029205837201436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 131956697792612) (lf 69825364451359) (lf 69825364451359)) (node (lf 141303956185273) (lf 8560280116893024223240) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2080595991) (lf 98967590363188) (lf 2080595991) (lf 2080595991)) (node (lf 11806492703664705601592) (lf 864785697729937448) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676963) (lf 999873892053663752) (lf 15906676963) (lf 15906676963)) (node (lf 141304358985951) (lf 8707854071681992327180) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2751782947) (lf 7895909108658213191704) (lf 2751782947) (lf 2751782947)) (node (lf 1941709) (lf 1080989266169593896) (lf 1941709) (lf 1941709)) (node (lf 9150666052578913616040) (lf 140749501890602) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195149) (lf 8560136017098110894116) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92919001325703) (lf 3260753) (lf 8560289152679581302844) (lf 92919001325703)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376104027) (lf 1080980470881746996) (lf 6376104027) (lf 6376104027)) (node (lf 2023669) (lf 7674539163777948139528) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 8265105201110486532124) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161129118) (lf 9150593984532266614870) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816747) (lf 7674539165976971395084) (lf 17114816747) (lf 17114816747))) (node (node (lf 15100797081) (lf 109963243511860) (lf 15100797081) (lf 15100797081)) (node (lf 125358554284164) (lf 9297942731852075089960) (lf 125358554284164) (lf 125358554284164)) (node (lf 61029942616135) (lf 891789696731340812) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023808577) (lf 8560027925209495666714) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2751766537) (lf 9297870665461944008728) (lf 2751766537) (lf 2751766537)) (node (lf 14027448519) (lf 864790096044884020) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 1153024870713393212) (lf 1941613) (lf 1941613)) (node (lf 3326229) (lf 8191345250811324891172) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 936857579513495594) (lf 1204357)) (node (lf 1342104577880973346) (lf 8486313005409049673752) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 8855446076609906966728) (lf 1026943871886327904) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298240007368015970476) (lf 1112511167710609488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5301854215) (lf 3539301) (lf 8560289158177139441734) (lf 5301854215)) (node (lf 1368215) (lf 954857689472204828) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 1135039059975962682) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566565) (lf 990866690986557448) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043492070650799079562) (lf 711654512359882780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808194401697948) (lf 9372062967922403770396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474257) (lf 1135039062928752742) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852675792886373586534460) (lf 999876089398771724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15235080355) (lf 1026937272601968724) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 7822284270745919422504) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 1112503467505221658) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224751809) (lf 8560181047596826542106) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9463472261) (lf 3211577) (lf 1071977664975962154) (lf 9463472261)) (node (lf 385063) (lf 1117002668952191000) (lf 385063) (lf 385063)) (node (lf 1761367) (lf 1080966176827719726) (lf 1761367) (lf 1761367)) (node (lf 132507191861423) (lf 1071977669606621276) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14161207443) (lf 3342701) (lf 8707863116264642429008) (lf 14161207443)) (node (lf 12953526453) (lf 900818891990007836) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 9298276011418640646208) (lf 139103322218653) (lf 139103322218653)) (node (lf 1040503) (lf 8191246156226359771144) (lf 1040503) (lf 1040503))) (node (node (lf 10537361549) (lf 864783491928686632) (lf 10537361549) (lf 10537361549)) (node (lf 17114341567) (lf 9150422816960100646942) (lf 17114341567) (lf 17114341567)) (node (lf 1053968771944571042) (lf 891787497708085256) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9445872513900345131228) (lf 8560181039900245147660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125905692598437) (lf 1135033559263707238) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679499) (lf 1080980470076440616) (lf 1679499) (lf 1679499)) (node (lf 136905372803301) (lf 103366105989162) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293443) (lf 9445795899922336022554) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8781541995173441486908) (lf 13355786375)) (node (lf 483379) (lf 9150611964845915668504) (lf 483379) (lf 483379)) (node (lf 8120967255) (lf 1117024660661141550) (lf 8120967255) (lf 8120967255)) (node (lf 132507057856721) (lf 7305541231908302716936) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838675991) (lf 3424633) (lf 9445795936206219739228) (lf 5838675991)) (node (lf 855787295844221082) (lf 9150449837458353291292) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195735) (lf 136355549610104) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521933496) (lf 8560289124092278980616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375858207) (lf 125355869429860) (lf 6375858207) (lf 6375858207)) (node (lf 17248559293) (lf 131952939434024) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 1112516660436992008) (lf 15906709733) (lf 15906709733)) (node (lf 140204578824415) (lf 8707863078881247084556) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6912598055) (lf 1080949682676662296) (lf 6912598055) (lf 6912598055)) (node (lf 15906480269) (lf 1117024660258488360) (lf 15906480269) (lf 15906480269)) (node (lf 8255283307) (lf 936852081955274803) (lf 8255283307) (lf 8255283307)) (node (lf 3326221) (lf 8117459195324550135844) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13490135177) (lf 3195219) (lf 8707908141265799938108) (lf 13490135177)) (node (lf 1098981675520925874) (lf 9297870667660967264284) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255168603) (lf 9150620987438333214772) (lf 8255168603) (lf 8255168603)) (node (lf 2007219) (lf 8707556831907562078216) (lf 2007219) (lf 2007219))) (node (node (lf 466969) (lf 3277185) (lf 466969) (lf 466969)) (node (lf 11658900736126696767516) (lf 9150548916650155622428) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6510338141) (lf 1080990368768245846) (lf 6510338141) (lf 6510338141)) (node (lf 16846119099) (lf 8707556834106585333772) (lf 16846119099) (lf 16846119099))) (node (node (lf 12953297049) (lf 1026922978950807610) (lf 12953297049) (lf 12953297049)) (node (lf 12027664488512300269574) (lf 900818892795314216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118569510) (lf 1112503466565697548) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70926889394241) (lf 936833390257455130) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57727112224777) (lf 8264898033328603856920) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 1135006073687605300) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399517284) (lf 936857582130823238) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277083) (lf 8560289139485441769508) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 8781695104366632828964) (lf 286725)) (node (lf 128104447402121) (lf 954857689203769368) (lf 128104447402121) (lf 128104447402121)) (node (lf 184724396580942) (lf 131954281644096) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127639725) (lf 1062958375723958342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 3244381) (lf 8117504250012521594950) (lf 1269899)) (node (lf 1515699) (lf 7084306414808068325404) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 1080969476167958586) (lf 14832853147) (lf 14832853147)) (node (lf 2056419) (lf 7305649318299359805448) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 756688309610414104) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 9298167905236374257692) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329681) (lf 1117024664016584800) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889558125) (lf 7674584201973245181964) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1843353) (lf 1116998270033264704) (lf 1843353) (lf 1843353)) (node (lf 127007083520135) (lf 9150395800859894513704) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777063) (lf 1112516660705427468) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002361) (lf 1071941381091835930) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1204363) (lf 3326257) (lf 1071965570347876394) (lf 1204363)) (node (lf 130304812884133) (lf 7896044216647034552344) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 1144037462198173792) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538450182222) (lf 1071971067906097203) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 148439304618014) (lf 3539303) (lf 8781695123058330501190) (lf 148439304618014)) (node (lf 4362543157) (lf 6862972507520915324956) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 8486457142587358347328) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980582645) (lf 1152996279987814408) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946378253) (lf 963856091493089308) (lf 1946378253) (lf 1946378253)) (node (lf 4362592303) (lf 9297915704756752678942) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 1112466082901360648) (lf 6913040483) (lf 6913040483)) (node (lf 139105067180221) (lf 7305757406889440149516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10773132748219717271556) (lf 131955757768790) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1044949476249747592) (lf 9371810772940340330536) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196222757368004648) (lf 846775147242684452) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 141303419248833) (lf 8560226083593100328986) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1351813) (lf 3522875) (lf 1153043558988234794) (lf 1351813)) (node (lf 130854635823270) (lf 8265105198911463276568) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976631495) (lf 1035937877135769646) (lf 122609976631495) (lf 122609976631495)) (node (lf 8855513644349823500462) (lf 1071984266676387944) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704491033) (lf 3309935) (lf 9445777915210640457808) (lf 5704491033)) (node (lf 16711688377) (lf 1080962877084827676) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811278492) (lf 131955758268502) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023655) (lf 8117504215927661133832) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730843) (lf 1008898684836642856) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 9150593953745941037086) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918501) (lf 936847137911209992) (lf 64328745918501) (lf 64328745918501)) (node (lf 9445872510601273245884) (lf 8191291194421656813580) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6641602578041397330052) (lf 1144050654123114616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794187) (lf 9150548923247225389096) (lf 1794187) (lf 1794187)) (node (lf 136905372803241) (lf 135803645329450) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178761) (lf 999889283538305060) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3244363) (lf 8707800054874742849596) (lf 9740061028098481635332)) (node (lf 1466531) (lf 1135039057694261272) (lf 1466531) (lf 1466531)) (node (lf 8120868889) (lf 8486340042399976734772) (lf 8120868889) (lf 8120868889)) (node (lf 1153054011731837136) (lf 8707493781512778776584) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14429659287) (lf 3219847) (lf 9445804944504986124382) (lf 14429659287)) (node (lf 1548349) (lf 1035937875927810076) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 1080981572540874836) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389615675) (lf 8781695088973470040072) (lf 8389615675) (lf 8389615675))) (node (node (lf 14966579351) (lf 963865987097739310) (lf 14966579351) (lf 14966579351)) (node (lf 15369609417) (lf 7084333443002902364200) (lf 15369609417) (lf 15369609417)) (node (lf 16443613413) (lf 1071955126732570632) (lf 16443613413) (lf 16443613413)) (node (lf 9445881518900173848766) (lf 9445777877827245113356) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503515811) (lf 6641539518842936737816) (lf 15503515811) (lf 15503515811)) (node (lf 663631) (lf 9372080988917983051816) (lf 663631) (lf 663631)) (node (lf 109412288176133265261609002) (lf 1112510066856788028) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3293455) (lf 9445624768634053771300) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3227941) (lf 891816085010481194) (lf 548871)) (node (lf 128105521160329) (lf 6862972505321892069400) (lf 128105521160329) (lf 128105521160329)) (node (lf 22549364817) (lf 16107765932) (lf 22549364817) (lf 22549364817)) (node (lf 139104396091565) (lf 990906273405468723) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 147336437276676) (lf 3162463) (lf 8781587036667273412678) (lf 147336437276676)) (node (lf 2023609) (lf 1080956280014962716) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 8412724206189379584058) (lf 14698569883) (lf 14698569883)) (node (lf 1859763) (lf 8560027915313891016712) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 109961364463640) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557073053) (lf 9150611967044938924060) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838161) (lf 9372063005305799114848) (lf 8657838161) (lf 8657838161)) (node (lf 68727329366109) (lf 8707601870102859120652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2617548835) (lf 123158725222496) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 8264979106917989695528) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143297191) (lf 1112518859728715788) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969585) (lf 8191201130125690634266) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1089541) (lf 3522869) (lf 1044949469739221034) (lf 1089541)) (node (lf 129754989961380) (lf 9150422813661565763608) (lf 129754989961380) (lf 129754989961380)) (node (lf 1744981) (lf 136355549380728) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 1153035862406725683) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1712269) (lf 3309929) (lf 9445804931310846591046) (lf 1712269)) (node (lf 4362543145) (lf 8264925057125391384604) (lf 4362543145) (lf 4362543145)) (node (lf 123709890978005) (lf 9150593972437638709312) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549861) (lf 8191201120230085984264) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069837) (lf 131951865454620) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 7896017198347805163550) (lf 4228341791) (lf 4228341791)) (node (lf 6913024035) (lf 806234502379896840) (lf 6913024035) (lf 6913024035)) (node (lf 141304224653533) (lf 8560136003903971360780) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773348927599102173188) (lf 1117015862219309152) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 745539) (lf 1035937876733116456) (lf 745539) (lf 745539)) (node (lf 128108608659657) (lf 1112503468176310308) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770506746634698944) (lf 8191345245313766752282) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 1071986461069115434) (lf 2617319431)) (node (lf 4362461225) (lf 8412724187497681911832) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553951382) (lf 1080981569990737966) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192107241) (lf 1153051258992459884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981046451145162756) (lf 3391859) (lf 8707863122861712195676) (lf 10182981046451145162756)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 1135030264822464608) (lf 69825498701911) (lf 69825498701911)) (node (lf 8658034793) (lf 8781587002582412951560) (lf 8658034793) (lf 8658034793))) (node (node (lf 121508719730829) (lf 1116985074618228776) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362575929) (lf 783720904437121064) (lf 4362575929) (lf 4362575929)) (node (lf 130307766132963) (lf 990890333439754248) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711704186634616894) (lf 9445669791436188024844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412526040113556504708) (lf 6420169582758764707864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832771277) (lf 9150593959243499175976) (lf 14832771277) (lf 14832771277)) (node (lf 9150666052579048063144) (lf 129754385449002) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293449) (lf 7305757420083579682852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972293469052932) (lf 3178833) (lf 8560280145480326545468) (lf 1188972293469052932)) (node (lf 3825639461) (lf 6641539521041959993372) (lf 3825639461) (lf 3825639461)) (node (lf 1549304248956272664) (lf 8265006135112823734324) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1007715) (lf 693629112224530440) (lf 1007715) (lf 1007715))) (node (node (lf 14429708439) (lf 3441021) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504349) (lf 8265096193911231774748) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 1117024663211278420) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980599019) (lf 693631311247785996) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302685) (lf 1116988374428614702) (lf 1302685) (lf 1302685)) (node (lf 125358554317000) (lf 8486285992607378423848) (lf 125358554317000) (lf 125358554317000)) (node (lf 9003074085041039229092) (lf 98415686270988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023841377) (lf 738675004102967322) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8486285992611741450374) (lf 8412426949922274918424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449862223) (lf 1116988376643207214) (lf 7449862223) (lf 7449862223)) (node (lf 16040943843) (lf 1062952878165819452) (lf 16040943843) (lf 16040943843)) (node (lf 3227925) (lf 8707800041680603316260) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 1044938474622779434) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 7084360455804573614104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15101206729) (lf 1117009267364134996) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007368016167116) (lf 999913472794427443) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758734477) (lf 3514795) (lf 8707854103567829532742) (lf 13758734477)) (node (lf 1564839) (lf 837764099160358940) (lf 1564839) (lf 1564839)) (node (lf 68725987057755) (lf 9298167921729048674362) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389599349) (lf 846751500763217928) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501148690) (lf 131951597019160) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100905906333) (lf 1117024659453181980) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345490641) (lf 1117024664285020260) (lf 141302345490641) (lf 141302345490641)) (node (lf 114852675792889672658288700) (lf 891789696731267084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87650737709102135901454371) (lf 16107765827) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012103) (lf 9297996775047603634216) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 846775146571595802) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358904001) (lf 9445579727140221845530) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 106501) (lf 3473719) (lf 999920069864292394) (lf 106501)) (node (lf 1433647) (lf 963880281621315608) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 8486313017503677579310) (lf 14832804051) (lf 14832804051)) (node (lf 132507192058031) (lf 999920069864292403) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221203) (lf 3244397) (lf 8781641085360360095824) (lf 221203)) (node (lf 8120639529) (lf 9297942725255005323292) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 1117024661869101120) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547829) (lf 9445579717244617195528) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241624093) (lf 1116979578335592478) (lf 6241624093) (lf 6241624093)) (node (lf 8523341855) (lf 9150395795362336374814) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 74774776987656) (lf 15772475619) (lf 15772475619)) (node (lf 139104664527037) (lf 7674737324360576057356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905692565667) (lf 1117018061242564708) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695949) (lf 7896161319033439420456) (lf 1695949) (lf 1695949)) (node (lf 132506789404841) (lf 1062947929356861476) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195139) (lf 8707908122574102265882) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3162439) (lf 8191246184813662093372) (lf 581639)) (node (lf 20401618990) (lf 9298167903037351002136) (lf 20401618990) (lf 20401618990)) (node (lf 6510272597) (lf 8486529190285791756334) (lf 6510272597) (lf 6510272597)) (node (lf 132507192074449) (lf 6051162634893771505672) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981059645553180676) (lf 3252619) (lf 8781695135152958406748) (lf 10182981059645553180676)) (node (lf 94905178115550791936065562) (lf 9150422815860589019164) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418591) (lf 1117018065336205412) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315284712) (lf 8707854069482969071624) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4228112411) (lf 102266125246522) (lf 4228112411) (lf 4228112411)) (node (lf 12953575613) (lf 109962706878504) (lf 12953575613) (lf 12953575613)) (node (lf 130307497681061) (lf 1044909887320383496) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358887647) (lf 8781641047976964751372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3154452519) (lf 8264843990133075312664) (lf 3154452519) (lf 3154452519)) (node (lf 1679501) (lf 9298185926231953539112) (lf 1679501) (lf 1679501)) (node (lf 1925227) (lf 140754065293354) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 8707709969688055742500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490004101) (lf 3293521) (lf 8707863105269526151228) (lf 13490004101)) (node (lf 134702859460773) (lf 8412426952121298173980) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869907) (lf 1080981570393391156) (lf 6241869907) (lf 6241869907)) (node (lf 2056437) (lf 8117261021547782684680) (lf 2056437) (lf 2056437))) (node (node (lf 1677910025) (lf 3408255) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311925) (lf 8412679153700431380508) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 9298167937122211463254) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114816731) (lf 8117261023746805940236) (lf 17114816731) (lf 17114816731))) (node (node (lf 1581215) (lf 1008905281906409524) (lf 1581215) (lf 1581215)) (node (lf 125358554316932) (lf 9371729708147047514152) (lf 125358554316932) (lf 125358554316932)) (node (lf 57731273252903) (lf 891811141905858572) (lf 57731273252903) (lf 57731273252903)) (node (lf 70927023611969) (lf 8707601877799440515098) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7046766629) (lf 6420223625954293252120) (lf 7046766629) (lf 7046766629)) (node (lf 14966989007) (lf 109963243782196) (lf 14966989007) (lf 14966989007)) (node (lf 68726792478821) (lf 1153057306910392380) (lf 68726792478821) (lf 68726792478821)) (node (lf 3162395) (lf 8560280132286187012132) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 990900775847247914) (lf 1335429)) (node (lf 1342130966160039970) (lf 9297969744653746339864) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 102157552558725185994768402) (lf 1035951071141085280) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298226494919463764140) (lf 1044949474772582480) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5301985311) (lf 3359079) (lf 8707863110767084290118) (lf 5301985311)) (node (lf 2023591) (lf 1008900885000749084) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 963880284305670208) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566549) (lf 999873890375516168) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618172539944263818) (lf 94568469520412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401632412) (lf 9372080982320913285148) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101305041) (lf 1135043461646352504) (lf 15101305041) (lf 15101305041)) (node (lf 141304224768237) (lf 1044912086343565324) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1017911383462019235) (lf 131955623551060) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 128106595147913) (lf 8265006128515753967656) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498665) (lf 1044933530176258074) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224686305) (lf 8707755000186771390490) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 1153042459476590634) (lf 11074084997)) (node (lf 516143) (lf 7896161310237346398232) (lf 516143) (lf 516143)) (node (lf 6376054867) (lf 9150422825756193669166) (lf 6376054867) (lf 6376054867)) (node (lf 140203773452495) (lf 1044957171353976926) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 3162479) (lf 8781650092559614853200) (lf 14161240211)) (node (lf 12416622761) (lf 7896017197248293535772) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717661) (lf 9372081002112122585152) (lf 139103053717661) (lf 139103053717661)) (node (lf 974951) (lf 8560181037701221892104) (lf 974951) (lf 974951))) (node (node (lf 12684861595) (lf 109962438205480) (lf 12684861595) (lf 12684861595)) (node (lf 12819325103) (lf 1080969474288910366) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 891811141637423112) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131196) (lf 8707754992490189996044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229469349) (lf 136355549110392) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794255) (lf 9150539916047970631720) (lf 1794255) (lf 1794255)) (node (lf 132506789388489) (lf 135802974158890) (lf 132506789388489) (lf 132506789388489)) (node (lf 3318163) (lf 846766893926006820) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 9445624781828193304636) (lf 13355901063)) (node (lf 417827) (lf 9298185917435860516888) (lf 417827) (lf 417827)) (node (lf 6510272537) (lf 1135039059170656302) (lf 6510272537) (lf 6510272537)) (node (lf 141303419347153) (lf 7674476113383164837896) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080563207) (lf 3449251) (lf 8707908159957497610334) (lf 2080563207)) (node (lf 1126004373065261234) (lf 9298023790048298139676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862875) (lf 138554572865660) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315186360) (lf 8707863076682223829000) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10551960982613777399830) (lf 16107536523) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559289) (lf 1116987276863143976) (lf 17248559289) (lf 17248559289)) (node (lf 130307766132901) (lf 1062924286098300936) (lf 130307766132901) (lf 130307766132901)) (node (lf 140203773386943) (lf 8781650055176219508748) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745435815) (lf 9150287705672744402968) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 1135039058768003112) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 936852088599216188) (lf 7315742763) (lf 7315742763)) (node (lf 3162383) (lf 8191246171619522560036) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13490266249) (lf 3227993) (lf 9445777904215524180028) (lf 13490266249)) (node (lf 1098979476296319140) (lf 774711505353768988) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 1117024661063794740) (lf 6376087579) (lf 6376087579)) (node (lf 2056439) (lf 8781343808202534502408) (lf 2056439) (lf 2056439))) (node (node (lf 3825410057) (lf 3309953) (lf 3825410057) (lf 3825410057)) (node (lf 106115557187765) (lf 8412724189696705167388) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051153) (lf 1117024663345496150) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 8781343810401557757964) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15100780697) (lf 131953878720570) (lf 15100780697) (lf 15100780697)) (node (lf 12027736546106338197510) (lf 8264952085320225423400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563297027211302) (lf 999876089398845452) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 70926620958785) (lf 990876586591207450) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7046897705) (lf 8486258962213521129496) (lf 7046897705) (lf 7046897705)) (node (lf 16040845519) (lf 864793394579767354) (lf 16040845519) (lf 16040845519)) (node (lf 200119438647396) (lf 1112503470458011718) (lf 200119438647396) (lf 200119438647396)) (node (lf 3293467) (lf 8707863092075386617892) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 548869) (lf 3457315) (lf 9445777891021384646692) (lf 548869)) (node (lf 101716168319113) (lf 1008900884732313624) (lf 101716168319113) (lf 101716168319113)) (node (lf 22549241934) (lf 1135012670757371968) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091621) (lf 1112518863621029958) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3277149) (lf 8191291226307494019142) (lf 1155085)) (node (lf 1564857) (lf 8264898035527627112476) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 1008916280176803898) (lf 14967070931) (lf 14967070931)) (node (lf 2056403) (lf 7674584199774221926408) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 783709907374686232) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021037) (lf 9371954881531346681884) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321745) (lf 1135039062526099552) (lf 6510321745) (lf 6510321745)) (node (lf 70926889492573) (lf 8117306059743079727116) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1843393) (lf 1135012668542779456) (lf 1843393) (lf 1843393)) (node (lf 127008023044231) (lf 9297969753449839362088) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608413863) (lf 1062926485121556492) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304359002353) (lf 7305757414586021543962) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335435) (lf 3375413) (lf 1153030364848504874) (lf 1335435)) (node (lf 130303739076749) (lf 8264979098121896673304) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 131956697563236) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 1071971072536854608) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1216014783430770694) (lf 3178857) (lf 9445777909713082318918) (lf 1216014783430770694)) (node (lf 3825639465) (lf 900815593455075356) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861148) (lf 1080980471687053376) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114405) (lf 7305757404690416893960) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093878299) (lf 1008892087766876188) (lf 4093878299) (lf 4093878299)) (node (lf 4362592287) (lf 1008900885134966814) (lf 4362592287) (lf 4362592287)) (node (lf 7181475939) (lf 806229004821676040) (lf 7181475939) (lf 7181475939)) (node (lf 139105067049149) (lf 7674692288364302270476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10773348927599102173218) (lf 1026943869671735392) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 647235) (lf 963880282695057448) (lf 647235) (lf 647235)) (node (lf 1621361843598295080) (lf 891811143516471332) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482770506747171700960) (lf 8707800036183045177370) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1062977062656868394) (lf 1105927)) (node (lf 15973343398) (lf 1080981568514342936) (lf 15973343398) (lf 15973343398)) (node (lf 122609976631447) (lf 131954818531374) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372026984762365821102) (lf 1153049059969204328) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704687641) (lf 3342703) (lf 8781713142954398154832) (lf 5704687641)) (node (lf 12416524441) (lf 9150395794262824747036) (lf 12416524441) (lf 12416524441)) (node (lf 9298154428528259072156) (lf 1117010368754810966) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023639) (lf 8191291192222633558024) (lf 2023639) (lf 2023639))) (node (node (lf 12684861581) (lf 1026913083346157608) (lf 12684861581) (lf 12684861581)) (node (lf 17114325151) (lf 9150620975343705309214) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418583777378) (lf 936823497270362120) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 2089087) (lf 8560226075896518934540) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113757855906) (lf 1144052853146370172) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925259) (lf 8412724196293774934056) (lf 1925259) (lf 1925259)) (node (lf 132506789159081) (lf 120952453488682) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211529) (lf 1044925280483098660) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496369373188) (lf 3260747) (lf 8781587031169715273788) (lf 1188963496369373188)) (node (lf 1466515) (lf 9298275989428408090648) (lf 1466515) (lf 1466515)) (node (lf 8120967193) (lf 1080966177230372916) (lf 8120967193) (lf 8120967193)) (node (lf 1153054011731804368) (lf 8781280757807751200776) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10671546515) (lf 3375485) (lf 8781713156148537688168) (lf 10671546515)) (node (lf 35738222026805) (lf 131954818383900) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612319) (lf 9150548947436481200212) (lf 140202699612319) (lf 140202699612319)) (node (lf 8523833435) (lf 9445777875628221857800) (lf 8523833435) (lf 8523833435))) (node (node (lf 14966841503) (lf 1008901983371526190) (lf 14966841503) (lf 14966841503)) (node (lf 15369674953) (lf 900815594260381736) (lf 15369674953) (lf 15369674953)) (node (lf 134706081079461) (lf 1153019920025387016) (lf 134706081079461) (lf 134706081079461)) (node (lf 9408965512754617893054) (lf 8781713105571002810380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745419399) (lf 6862900447727854010392) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 837765199745728558) (lf 6375989319) (lf 6375989319)) (node (lf 16040960235) (lf 999902483382517820) (lf 16040960235) (lf 16040960235)) (node (lf 3326223) (lf 8117504231320823922724) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 936852081955274794) (lf 286739)) (node (lf 828755251310133384) (lf 900815593186639896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948559) (lf 136352865026168) (lf 16174948559) (lf 16174948559)) (node (lf 132507057627309) (lf 990906279244038224) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10537246853) (lf 3211615) (lf 9445669823322025230406) (lf 10537246853)) (node (lf 1564851) (lf 9150341751067296202780) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 8486511182484352008250) (lf 16846119067) (lf 16846119067)) (node (lf 1728691) (lf 8707601867903835865096) (lf 1728691) (lf 1728691))) (node (node (lf 10404224882845128286226) (lf 954846693215076376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472877) (lf 9298185919634883772444) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025212113) (lf 9372081019704308629600) (lf 123710025212113) (lf 123710025212113)) (node (lf 68727329366077) (lf 8781388846397831544844) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2885984291) (lf 125357748478052) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575462789254) (lf 8412553059507934543912) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266394310) (lf 1071955127001006092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358969569) (lf 8560136011600552755226) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 872488965) (lf 3359031) (lf 1062963868517138474) (lf 872488965)) (node (lf 129753983254668) (lf 9297996766251510611992) (lf 129753983254668) (lf 129753983254668)) (node (lf 696403) (lf 138554572636284) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 1153035865829670992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1712265) (lf 3539307) (lf 8191345275000580702288) (lf 1712265)) (node (lf 4362543129) (lf 8486285986010308657180) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 9298167925027583557696) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549845) (lf 8560136001704948105224) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569883) (lf 1116978478823964700) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 8264952079822667284510) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 738665113665699848) (lf 15504023779) (lf 15504023779)) (node (lf 141304224653501) (lf 8707709956493916209164) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95119098552483) (lf 1135030260728823904) (lf 95119098552483) (lf 95119098552483)) (node (lf 876611) (lf 131954818482216) (lf 876611) (lf 876611)) (node (lf 128108608659625) (lf 990882084149420068) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482770504547611443392) (lf 8560280126788628873242) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 1153051255569743914) (lf 4764803079)) (node (lf 167130062766120) (lf 8486511163792654336024) (lf 167130062766120) (lf 167130062766120)) (node (lf 1108003719927611542) (lf 8486511175887282241582) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419363565) (lf 1153052358504087662) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981059645553180690) (lf 3424627) (lf 8781650099156684619868) (lf 10182981059645553180690)) (node (lf 33539064422427) (lf 8264979100320919928860) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690001951) (lf 1144037464077221984) (lf 53332690001951) (lf 53332690001951)) (node (lf 8121032761) (lf 9445669789237164769288) (lf 8121032761) (lf 8121032761))) (node (node (lf 990895282651873420) (lf 1134999473396146216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575997) (lf 810742502201393192) (lf 8657575997) (lf 8657575997)) (node (lf 15638241507) (lf 990866692798906376) (lf 15638241507) (lf 15638241507)) (node (lf 115457101795695841518534718) (lf 8191345237617185357836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113757855876) (lf 6641530511643681980440) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906513101) (lf 9298167911833444024360) (lf 15906513101) (lf 15906513101)) (node (lf 8855486620552901755048) (lf 135805524607018) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326217) (lf 7674692301558441803812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11342520455) (lf 3211601) (lf 8707854098070271393852) (lf 11342520455)) (node (lf 4094074917) (lf 6862900449926877265948) (lf 4094074917) (lf 4094074917)) (node (lf 1549304248956256280) (lf 1080969475765305396) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1007667) (lf 6936669400828223897608) (lf 1007667) (lf 1007667))) (node (node (lf 14429642887) (lf 3539325) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 1080980469271134236) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 1135039061720793172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599003) (lf 6936669403027247153164) (lf 16980599003) (lf 16980599003))) (node (node (lf 12953313437) (lf 1135002772938129454) (lf 12953313437) (lf 12953313437)) (node (lf 116561924391044) (lf 1080959579355201576) (lf 116561924391044) (lf 116561924391044)) (node (lf 1892455) (lf 135799081615372) (lf 1892455) (lf 1892455)) (node (lf 70927023841345) (lf 7305649328194964455450) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1384489) (lf 8486213926217247342616) (lf 1384489) (lf 1384489)) (node (lf 778319) (lf 1144009974407479342) (lf 778319) (lf 778319)) (node (lf 16846282987) (lf 1112518862949941308) (lf 16846282987) (lf 16846282987)) (node (lf 3277077) (lf 8781587017975575740452) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1062952873400696874) (lf 1106053)) (node (lf 1044936279962468488) (lf 7896017195049270280216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16174948553) (lf 1135023665873649748) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167084) (lf 999913478498795600) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7527046286980775231620) (lf 3391845) (lf 8781641079862801956934) (lf 7527046286980775231620)) (node (lf 1564823) (lf 864785696924631068) (lf 1564823) (lf 1564823)) (node (lf 53332555816989) (lf 9150611983537613340730) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121131109) (lf 891787497708011528) (lf 8121131109) (lf 8121131109))) (node (node (lf 120407060603027) (lf 1116976279800709144) (lf 120407060603027) (lf 120407060603027)) (node (lf 7084401006900703232156) (lf 1135039057962696732) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321425) (lf 1135039062794535012) (lf 15101321425) (lf 15101321425)) (node (lf 114852675792889672121417788) (lf 936825693676060684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11208532131) (lf 136352864755832) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 9371783751342576058408) (lf 13490512009) (lf 13490512009)) (node (lf 9076870067985174806694) (lf 936833390257528858) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751857) (lf 7674737332057157451802) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 1044956066809085994) (lf 2483134469)) (node (lf 385067) (lf 1008916277895102488) (lf 385067) (lf 385067)) (node (lf 16443482325) (lf 1080962878292787246) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735759) (lf 1044956071842349148) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 679955) (lf 3260781) (lf 9445723872015111913552) (lf 679955)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 1135039060378615872) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443416757) (lf 7674737322161552801800) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569869) (lf 810740296400142376) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 9297969747952281223198) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 135798813179912) (lf 15504007331) (lf 15504007331)) (node (lf 139104664395965) (lf 8117459182130410602508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99517413531813) (lf 1135032459752079460) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794253) (lf 8265096200508301541416) (lf 1794253) (lf 1794253)) (node (lf 136904835915977) (lf 1071955128611618852) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227907) (lf 9445777885523826507802) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 8560181066288524214332) (lf 10134560903)) (node (lf 20401618984) (lf 8486529178191163850776) (lf 20401618984) (lf 20401618984)) (node (lf 8120885333) (lf 9150611976940543574062) (lf 8120885333) (lf 8120885333)) (node (lf 141303419363537) (lf 630578717441228808) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 3375481) (lf 9445777921807710224476) (lf 1237015)) (node (lf 105016045559963) (lf 9297996768450533867548) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664186958) (lf 131956832010342) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445854497302812360888) (lf 8781641045777941495816) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375596059) (lf 105564660129856) (lf 6375596059) (lf 6375596059)) (node (lf 17248559295) (lf 1008900885806055464) (lf 17248559295) (lf 17248559295)) (node (lf 15369789605) (lf 1044933528968298504) (lf 15369789605) (lf 15369789605)) (node (lf 141304358887615) (lf 9445723834631716569100) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6912548903) (lf 8412417942723020161048) (lf 6912548903) (lf 6912548903)) (node (lf 15906611405) (lf 1080990365681238056) (lf 15906611405) (lf 15906611405)) (node (lf 7449976939) (lf 891816085010481203) (lf 7449976939) (lf 7449976939)) (node (lf 3260685) (lf 9445579732637779984420) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92919001325701) (lf 3342673) (lf 8781650081564498575420) (lf 92919001325701)) (node (lf 846777897163571364) (lf 8486213928416270598172) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8255152219) (lf 1080987067951611956) (lf 8255152219) (lf 8255152219)) (node (lf 2007267) (lf 8191047997842755108872) (lf 2007267) (lf 2007267))) (node (node (lf 3825410057) (lf 3441023) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311901) (lf 8486466129995403804700) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 9371954913417183887446) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816699) (lf 8191048000041778364428) (lf 17114816699) (lf 17114816699))) (node (node (lf 1843359) (lf 1026919680415924276) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 6862999535715749363752) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1112497969007476748) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889590881) (lf 9445471640749164757018) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 31338833158153) (lf 6641584554839210524696) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040730831) (lf 963869287847215156) (lf 16040730831) (lf 16040730831)) (node (lf 200118431989860) (lf 936857579513495603) (lf 200118431989860) (lf 200118431989860)) (node (lf 3195163) (lf 8707854084876131860516) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 999907975236206634) (lf 1138823)) (node (lf 1342130966965370923) (lf 7084387477402337886232) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14430150867) (lf 131956429127776) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 1112516665268830288) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 148437157003270) (lf 3408231) (lf 8781650087062056714310) (lf 148437157003270)) (node (lf 2023575) (lf 131952939335708) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 1008916280579457088) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566517) (lf 1044909887320309768) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618171440365453450) (lf 783712106397941788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298010295745849426076) (lf 8264898036627138740254) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17248821469) (lf 1144050660901109880) (lf 17248821469) (lf 17248821469)) (node (lf 141304224768221) (lf 1062926485121482764) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1351717) (lf 1117009265149542484) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1080969474959999016) (lf 15638077641) (lf 15638077641)) (node (lf 66527500754985) (lf 1062947928685772826) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224686273) (lf 9445624763136495632410) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1122437) (lf 3391803) (lf 1044957166320730154) (lf 1122437)) (node (lf 909359) (lf 8265096191712208519192) (lf 909359) (lf 909359)) (node (lf 5839151175) (lf 900825490267832366) (lf 5839151175) (lf 5839151175)) (node (lf 140203773452463) (lf 1112518865231642718) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 945853788618670227) (lf 3211631) (lf 9445732879214366670928) (lf 945853788618670227)) (node (lf 12416622745) (lf 8264952078723155656732) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344076) (lf 131955624050772) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 974935) (lf 8707754990291166740488) (lf 974935) (lf 974935))) (node (node (lf 14832345243) (lf 954855489308098600) (lf 14832345243) (lf 14832345243)) (node (lf 12819325087) (lf 131954818400286) (lf 12819325087) (lf 12819325087)) (node (lf 57731139264549) (lf 891787500996575240) (lf 57731139264549) (lf 57731139264549)) (node (lf 9445872513900345000124) (lf 8781541968785162420236) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905424130181) (lf 138554572365948) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925327) (lf 9371900844932887904296) (lf 1925327) (lf 1925327)) (node (lf 132506789388457) (lf 114354578415658) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326211) (lf 891802890870800420) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 8117504244514963456060) (lf 13356032135)) (node (lf 417811) (lf 9150620972045170425880) (lf 417811) (lf 417811)) (node (lf 8120885273) (lf 900822192135553076) (lf 8120885273) (lf 8120885273)) (node (lf 141303419314385) (lf 8117197971152999383048) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5838725143) (lf 3473785) (lf 9445777922907221852254) (lf 5838725143)) (node (lf 9224227824150620029082) (lf 9371810766343270563868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 139654084493438) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 8781650052977196253192) (lf 2056315) (lf 2056315))) (node (node (lf 10671579287) (lf 16107536451) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231151800) (lf 1144008874627416104) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1062947927477813256) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099734106334) (lf 9445732841830971326476) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342766215) (lf 9297861658262689251352) (lf 11342766215) (lf 11342766215)) (node (lf 5436465223) (lf 1144046258022760488) (lf 5436465223) (lf 5436465223)) (node (lf 7449960491) (lf 936852084572684348) (lf 7449960491) (lf 7449960491)) (node (lf 3211535) (lf 8560181053094384680996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261243017) (lf 3277145) (lf 8781713131959281877052) (lf 110512261243017)) (node (lf 1098981675319574692) (lf 6420223628153316507676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967087323) (lf 1135039059573309492) (lf 14967087323) (lf 14967087323)) (node (lf 2023651) (lf 9445426594857286320136) (lf 2023651) (lf 2023651))) (node (node (lf 10268893321) (lf 702645114081869848) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187757) (lf 8486511165991677591580) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329693) (lf 1135039061855010902) (lf 70925010329693) (lf 70925010329693)) (node (lf 2072701) (lf 9445426597056309575692) (lf 2072701) (lf 2072701))) (node (node (lf 1581213) (lf 1008911878976176192) (lf 1581213) (lf 1581213)) (node (lf 98531217821735768159698950) (lf 8412526037910170271784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 1112511163147206668) (lf 131407277777123) (lf 131407277777123)) (node (lf 14167680482238421467232) (lf 999883785980166170) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 7046766601) (lf 1080956279746527256) (lf 7046766601) (lf 7046766601)) (node (lf 1071978771065200838) (lf 131953878990906) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507057873069) (lf 990900775847247923) (lf 132507057873069) (lf 132507057873069)) (node (lf 3326235) (lf 8781650068370359042084) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p37283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d02927d0a924763cfa926c2cf043d492e23f84f2a4933aec7608ec3248b11fc3aa9244a48f11fc922c51109e5490e285840ca483144c1ec814908fe13cc26084c50eb648fe357873ca47b0f54021856306e148ee017922aa47314342065237910e230c439840ca46b1f4c45983ab0bf23afc79e9233805e0222918c40d245f095c916d1fd10e948ae1d59212a4531b1c36184f6a44f0edc1da92258d8e1b0c276522385221a342c85221805e01a23fdc8c30ff5487e3aa84f2a43b00fc04047218e421cac348521b80b60e5c1c652198486192a90bc1f5228d48560cf822ea427481c04452118e2204dc907c5f92202022a906d1f511110d5e1ab835d0541482e1dd920984ce09940155207a20217e2902c5071e9d47fe01791fea407160c900c395071947fe0ff9144a3fb224c41151fb90ee222c20283a9094943468fd91fd0a02141c86851fda3f642dc27d90bea3f7140c2868509215d47e60eb90eea3ef00d404691010bed47d644988b8a3e70f5404b44f5808a0dca278c4f5077a13c28f8c3bf078613ba8f7c6370c5e0f228bfc0e90899271e361834122fd1d8e3618762938b098415f827a85b7021413182da9313052c21c4987938a271c4c3876b1311271e3b98779138d468e8d189bca3db063c895517180ce26163ee88e30f8925fe4c2897f22e226b28f5c28b050e05a28f4c5130989479e04487d311ca1f1c033486b90d60eca8f2c08923c710148f0c7db109221da16dc33f05b524ce36086d8920724cc48151dfa32a25b28eec0890faa01a48edc8d50f9146868d0892e8dbb1b0416285c30db9469636086dc91e3469447851d98bf2475e3ef91d591ca22ca890c6c12241474e1659120926b240c2338934a39b17148e642d384b6041c16951d184b60b4a8e7c84b11e723cc478498592fe26128e6c6c105921b5a8e5c47d02ae04428e4c0b50221471e42a88b0a38b04448e1d1070fa1470607691bf883e113a8dec85911aa1f828ddc88d11c621b281ec23720792146428885311dd46e6041841700fa02c2415c8dd105520f6479883c86870d0c12141e183c2164a8d9c339236546de2a68690a2fb1b04164917ca36b1b048be514f84b60cb408386b9056e03648a746078d5a181c39d51b383ba090a8d8c3450c89260e4d489bd0efa260a8c6c6ad231946be16191ad86760d7a4e0c9a90ee227028a7c15d0506453c40151ab826a3bd28d0c9270eee24c2416c34123411f063e0882ca3531b0c375875e9267030c49951a784c20c2c15d86b104f5469647988d6a34726fc3bc8982a34302148cfc2630dee0b8a8cec0830462020c01380190c12072c115519b909e236e46e88daa3331ab439f427f84c209fa2dec5bd232f105c33451958c72091a8c2c08504c646128c9c6eb0e79464613082bb04f5463e30481caa31b181c39e518b905223624bfd18b135e1de44bf518b8eee1df44c351898d621cfa8c3c7c110a1461619b82da9147232445148cb8d821aac16086d68f871f0c4658670a30714bc2c95181909a20a64758828a2ff1bdc3b1482f8f8620bc141489d91e622728bec6a50dad45ee35a827ca1ef098c87b517984c61b0c37b869084f3098413c427d84c209f28bbc083004e00640e581c9062208c28bac23f1f9527164e189c50ede26128b9c6e505a3096c16850f78dee43da8b8c77b1385282e2ee85f884931bac3b04247848e0a541244a059416118450241ed832e07b23f7c8c30fdd1d16242811a84ef098413b47418e8a19d43a0516f950a2de41768b8aa2db098c37882e0a2d70ac41558b78a2d31b1c072841f0899459e36086a714814596356874322c71a142b6516184c60b6a8abc6c122ad457e3578742927f25144a58461127d4456141911510952f063608bc0a2bb1b140f285370b21456e33a86870871456639687b1097e455e16486a90db5309665a8d1d0ede347a601cc030ee63092456c2c7042d1ef63de88aca2ab0b0c10b9153852a0d7a8a8c2c50db943d602190f4a29f2374419514d8d820b2436e421984320a5c3b248a9916623944544a498d8e18bc1e4842509c61bd422682970ec50866361844d0d0e1d7a109c21305120862520c2c90db528fe51f8a41149211545294bc585961b725e0c2cb0db52ed65da8bc5179a11545de4bb5976a2f0422b8bb6976b116c2308bb4947f28f45228457147d28f622d84611479452e0f4852f0b21452635386d4932324f42cf8990a28f00dc8a2c0892287094c8a0c7d311ca207a89fc8e3102944f63eb913b9186221a89cc03303f601a240cc7bd103144de1e7802707ee179c1e448119126204289ac4870d2144ce32885e70c31205e4728816a26308fc051512f8146440e8818816a25b122c1e4512b806e43fc044512983e6449e0278068a24b177c891c2390439448635286d8a23f23ac466485591c6215288ec80b223723943e351198bba17da88bc2710506209c88ac8f3105d444e40a88e30fa1444602a80a2a21f028c1d5821ca21b1f44885c8e30fb9442607f82a0a20f238c3fa51058fee440e47287dea20322e444987d8a1ff06a487ec7d5101b235440650fb8a8617da34ec49b0d3a1c5287cc6c503c20a8287bc34105c506fe1a086f705bd06c60d881bf005543d61ea83709a3334642ce8bdaa1e707842c850f181ca1132877c5250aed43b60d781b90055) (ReplayFast.packedGroup 6 0x1f3a964c6cd19954b1e3ed884910ee101a3e9c7d311ca1f1c962c0f900cd447e38884a6839f013c91041c7850619c488f8830803b073c00e81c6a587108424852c189021a4293bd27707ce0fa485e420d841a0a8295fc8190ff920e61418853107149f6550817f180d221e3d6927d0f5d1fde47287f68f971f2c44352bd807a082c0e752bb87960dba95cc7c71bcb23943e94de39bc6379415052b78376084a95ac04506e14ace0178f86837f098c0df52b188fe1302957c46309513eb67d68f4f025e3bda7d6c12b026e3eb2956c6f50ec54aae38885f8a28300bc0ff80892282095a954c28702054a9e3a092a5846230ba951c53d03954a863668f5885bf098c19f82de97ff0b3c5ff529f8d0a17bc2c9864aa533098c16f527191ca1bfc93846d987d61b62945c56320c549069229240914323744505285826204d47a1482590922092933c0f30199445e20f86909f3b14f42d34f8783fe449a6ecc00500d123364668670917339cc1678e98902b3eac1679032900b225440247f5859e3c5a382c53d0bed1b6640a86d920b23e7438290530fea22e23e5c8c30f951fd6383905d0a421bfc1ee83f107de416c82a86570eaa1eb405781751d4e487c017808907861f648fe91c08e0b3e7436c9059102a1bfc1e6926720ba1c143fa8f25029247a4411c3ef20a91fd628e83cd1bae37641d583a707de415423f91e9097e048c09f842d01163e1c3ec87d10faa00d48fb80b51126238c46a88230f661fd43f69259019a034c04e809b02aa054c1548253002a068c0e99116a4cf14741e683dd07e20fbc82d90550cae1d5492291e902de1eb2932c4330949498e2529235910621ba459c8b311ca21ba8e0c7ad24ca191a7cec6d907ca41427ccc3d123811b6640a8f990db202b41f7928b07e24a1437f9267246a498c28a87550cae1eb41a59299026e1c4404587d91126208c7ce5299a5324a7612a881f11ca1f4c94dc13101154a6611b901ca52b01ac949c0cd24eb1f1c3f5c8e50fd51f2646a87c92519427e1e5839f25011b667cc80ad0db101b607c81ff006201b412b87c911aa208236cc6d91f32205493a8709213e146c1f790a0a4eb0fbc84e509fa4ea1c2409883cd07de427c93a83dd2142195c045841b0fa602bc1cf88e51d76426c3e3802f24c30124930509f87de0fc484f527587de3ce28e0d1c1097d497e21b8435250d470621b843525111b667cc83cd102a1bfc287847f098a052436c4a1f8d8e470236cc8150dfe3e6428783cd08fe12fc21684c50db2287a7ced27504a9287e79e812301161f4447187f50fb2224c411813f1f3a00d405a9259252a497a50ac6550835113e27686c701da113a36cc6ff0a1e0f3423f84bf098a10dc21a816d0a1e0f3437f847f098a04fc38483dd245213bc279844f05160a4c14b80e504f606fc50f86d906be4a4c50a80af01f23b0a50fc3dd0a1e11fc2798709143e0bac17a92930f1a319a94ac2eb05ea4a54069929791aa1fb294ac3a90faa1fe40458ef1249302d40894a1f87ba143c23f84ef24521bfc1e684bf083e113c07284c5099602bc0bf8a1501f20fc49244a15942a0bbc50f529385d60bd46318a1308ce31a2948c1ff251f03e4946c03100d90b7613182dca503197c20d4f99902a1bfc7cc83e521164a04384925b211e14441ec847f02921312945d0910e2242728f4c47f23d14a2694383c8a37f1b1c8df52878bde17b43484f99902a3e641f29280a50b1c243859094a503422c3889084a4cf3cf43888f369f3320541e892851f32496e1f790869f330f8479c909d0e12428428f9281090a499c7cc808b0fa2238c3fa83a9016a496c08952818dfe0ea426284bf024604fc216808b25023e62942c6ff075211fc28984c5097e048c09f842d07ca3cd47cb808b250300d405a87d10faa238c46a87f50fda044c17780d2a4ff005c01192798462072293bd269211a0fb4843526987c60f8484f481587ca205482c905124d222e60568f24902b205405688b8a237446c459526183fe01a240ac3ab07ca422c2fc88b111c620543ee88b901523adc02483ef210e020c1d5901b24f2493410f809f1f2e0b340a8813b0916047292fc09d04a9487e28c921ea4a31d74279524f8cee1a143a1523587563d048559211213122e61f2925f015e48d4472881f1172095411b92751e2a48ec74b48b987ca497c05788b907de498428b83f1249e0f741a5834f05d2494432b927f02ce058c118916117fd22e61f2925f015e48d4472881f11724a0493b52838eaa191a940c3e524be0fc4927834f24a2195c1188a9e91730f9492f80af02fe05b445c527f8cae1d54922927f0f5922e61f2925f07de498428b83f1249e48d4472881f07ba08c445c8255069e494432b8755248a30bc93fc4f30f5e1bbc93ec6a50e85497e79a813124bd49ee37882dca4f308dc80d527784aa22e61d592750bf222e444987d9011608dc78a5275846e408a939cb9505ce2e1a938c8b30bf149be161835ea49b0eac926526da27e22c2935c8c3110e10cc2545269806a48aa933cf3902563e62932c23506960952928d2511d85498e1d590a91e7e484484b5261a13a3ce491d8ebaa49f493c760525f8756422c9078f34a4bb21243ed525b859e407a92cc3a92391495e40a88e31039220e4728882a4ab1b1c22752538cf61d0a928d0ab2476)) (q (ReplayFast.packedGroup 6 0x23443aa83b70786470432990630a863f3c0228371072e02c2474c09b20be23a493b9302a617065c01548e98136417c4749302a5a70ec425348e9a0ca1f648fa88e925a617e2474d06525a623a2984c5570ad61a426efc48b11a1376e0bc921c91d3026c82f8ddb20ca1c1c8348ddf0fa2442c92e886b001a23a2983c6a70b5614bc2b65305a30e19c2922c7550f59172e2b785ca9bbf11c423988d120c1376e83290670136417c6ed8ddf248a4c0e099808aa48b08fc2eb87d90fa249148fa91fd118a442c2fc825304aa480c31380a3014a1c1c38081d7064e0ab43a680512603201c47b52ffa20e11e4089801110654bf62b9837ca5f70df431392f9918a217297bc04900cd4bd6017808c820b10ec278409b820a0eac04d906507de418445f87d923ea17e437f83d123d14bce22090eea5e30fec977c5830c894bb623e88d4a5d7012405052e987f60e2a2a8c55125cf15fc29d52e58092028a94fc11d1f1149ee46291fd04aa094c3148329055a1dbc370835310a21c52082c8bf020a49de0a887d1221649da082d279117e0414830809b20ca4914833852920c237840519111014a011c024905102ae3aa41fd8f890e8a45fc1cb838a820b041493cc7df123b379445fc03501110416832809b117e419c4299069099604146ed8ddf0a52028c052800100a6014404487d923fa0954193835105062014092815c917f11fc28985d7047e24742798747240622fc4638de50fce49c60448001014524761da891d23d249c43ef410581161f44885810502a249de29480a4820b419404587d91032026c0828f89090a0474166900f24d3177492cc237043d49460ca8830a48b1f4488587d9118a488e2eb823f2406028c05284d3001a20ca90fc4f314d31bdc1a082dc923b0ff41fc906720a223ae11f9110820b022c3e8910722160414830810d82ae472c00480a0820b026c289847f020a022c3e888eb20a20fe427981bf20ca021c80782310bba247454a8a69021a20ca901c5d7047e18a28fcc51308fe0ff427951c58b060e32877c05506f523f6120900e83a701243e8910b0145026e09f8f89016a00d40919065010e02343ec87d123fa441c87783a707561b6492c91f70a7a074c47e8fcf007a027404d82530f6607bc0c5927883a741940918035011a1f648fa90ef075617e48fb869b0fa2441c09f8f89016a0ea408986e503a5456602281c8a1df048c8328035011a1f4488587d91032403c524c5dd046e28f6051800b043923f629e854320c60e7447dc3d123e523ae88585292221218e0ca886291d3028c294c237201d074e75481230fa2441c09f8f8924b202d41d48113065a0e9c3ea929723b600d46ed8ddf02a601243d9852901f203340658065085e0a9c0e981c691cb0f5c8ac48e38c6e292246ec67d253d235601a91c491a70f7c20348d187fa487a467c3fd24a1233635e91f884331b0c10c48c988ce28f2461c6bd21dd15e635e85788af71af42bd457d8d7a15f22bbc6bd0aed1b4635c86d08e9b1aec3a6474f8d761d3a3a5c6bb0e950dfe1b0837e85ab096c16a437986c20de21bec36106f922f62cd8cda84e30964138437b86c20dea457c26324f5226693b83df24d122561fd920290a70ff4922484590a62112432c8dd10c9201e46e88069093237444c47bf90921efa40dc8491035204e42488128fff21243ff47f390921fca3f3c8490fcd1076472841c906f239441b47b591ca1ed2405c8e51015200644a8800832b23240ca48ab91d6233244bc8eb11d1224e4758896907f23ac41f488d912623f243fc8c311f521f6461887e8f6f23543db487b91aa22aa43cc8d510f9216646a885890c3238c430483391c620ca3d9c8e30f6521a647188bc90cf238c446467191a619c2432c8cf0ce1218e46886708bcb22bc2f2441d90f61072430c87908390ece43383b2907721941d9483790c60eca41ac869076520ce43083b2857320ec15c4283906e0a0a418c8350505201e41982828f7320c41414195900e065200ac7b900291ed63da80148f7f1efc00a47bb8f7600523dbc7b700291ece3d98014a2230fac88851f3807e0dc28e9c6c123a546be04191f28dbb1e8c36e41e18d8a07828bfc42722fd09263618248a3071b148c1516b8f2a46ba3a2c0850e890ad615a916a978b1b045e251498d8245228a8c6c122a129063608a40a2971b148a5411d810a047208cc0850231047e042811e82430214090475f8d861d7a171c26305c50b8613182e08ecf1b0c3b347618d861d8208dc0850235025e04180968db71b0436d46d78d821b5a36ac6c10da91d963618764817f099c05f427b84c209ea2c9c6c50b25165e36285968b1f1b142c750f38d8a43ca2c8c6c50b2116563628594833b09940ce50f18d8e43c2225c6c70895114e3638452889b1b1c22644518d8e1142341c6832445459e2e0916691832304448c8c31121471609280b5238a0232971c04507a210dc970c56b06e94b7e1fd83c8a583120c96047ed91aa1fb406652dd88820ecc1bd886311ca215a462c89311894b6e2a7855f0d214b661e883a506e14b5e2ee91f6a5ab1d2431452d38bba403a3eec05700b20a823edc05506c21f6c3e8884911c6217c3ee837b06fa028421d84410ae60544830906725a30ff423f851309dd4b3e01892c4a59b116403352cb81f221dc03387cf9092) (q (ReplayFast.packedGroup 6 0x3f3c8079397846e063c88740c1831e069406087b6a72b0f6c1138041012d4e4e049852907b60e9c0168033012e089c7e753838bce4b7a9bac6ab270514a604980b10a524dd49bd539182ae23529bdc3d30ab647ca9bac0b1074614a2831c44126f53c9e1f7815701490b7e37882de8a533c9c049852927023f3c1e980b123e614f483181f526ea44aa9c7c51f09894dee1f4857306f1419e2f585e90d21417e9bd9110a0a31ad413f47db86fa08d42b786448a5302c4793839720a21f6c82f8529222241863ef8f899bca4c0a47ec85911091f6e058839720a20fac8318f2701261f6c830803500aa23f40469067024a179c7c48085090a4e22830d05120c601541f5852911fa444483387e107fa2164830938d88820dea891c5df031e448a9c5c38d0b020f5c2ad836d086a10dc96086910bd64e261e983c8a70f1b343bf538587de4b929c0c3d327014bbe2f383fb0c9a4bba87fc3ef21fd4e0e1608932a70315a495a537f858209ea47ec3eb0ae623f49bec37d237a444295cc1f324664ae4910537b8fbe4de66f28088a68b4d149195377824a0232300c3d30aa615941b392c1098e18041e45375831e403a9b9c48d0d214776024802f03fe47729b8c3d70c2a4dbe39992c107914db619e88aea6d34da495951c9824a47229b5c04f0fa700bc09987d2a6d34ae491953679bca48ca87fc15701410e9e1d380a921fd223e44784d8a6c3443488853318e1a215a87fd00f1e4e0e9c0918093266241449b090ff20cd4d961eb93638e5a185287fc05b07a60e5c44a935f23e6418c7e7853d006e063c0fa90ff01194d869ae935f1f9d28f63ec87d11032442c51e535f87a60e5c2b491f2a6bb00dc0c7808d22264492998cf2702464cbe9a687df26233794045528b83e603e403543a7a62241447548049266204ec7c480b50126048c9458fcf201e07cc0248237031e4cbc1d383af26734ce40515311a01e3aa4998813b1f1202d4049931120ce179c1b080490062024c021934d0fbe1ed40c5818f1f9e089c2b481c9039a376415e827aa6230fac1b08ea900924cc4018813b1f1202d404983db00864c443ef87b50316063c7e782270ad207240e6837526b70af435b827aa6b347f41295357808a15a41ba5355a2164d329a9c7b10f5e1bac3b3535186821bdc3b351b78ab246da9a7c52f0b214d3611b9110a697228c4185331a01e3aa4793802f02464cc47e781f3011a1f648fe9349846e094a998c09307a63aa40178123008a15a41b89331072a418c0ff9347811a4d163ea9341a3b64a3a99ec41f08994cc6754802f0246414402787d38fa6023294fc3f126214a562f3864d0c314a2e020803107b615a41ba90f5085a0e5483181ff01f24a524e2c6b7138944260809108a0cb11cc9984ddd8faa476c8934dd987a6159430e86af06e91c366f2808c813b1abc39f409b90aa1f12049c09b1e4e1c340548ea90126010c8d783eb20a20eac832822d00860f54024900f046e02741b8853d0ac617dc83188bb03fe2094129409d872a418c0ff8253103e208440b91db1bb20872049d0650e1a026c79383eb20a202a475483ab0752024c7e7929f03e617dc45888bb220e209499e809d04a5024e04d8f2701523aa4018813b1f1202d4832870d07de41841f8906702da06040bf808f0122024c0248ddd20be0eac1d3900f046e4a2c99085f70bf241a429e86ff11a21d543d58375090e1aa421c528b916222ec3d988250316094c0f781ff25160722987c00b013d378632988d10eaa4c3a6eec70d07ba026c79380831bba37841ec814926820fc4833817707de418423f91e909820f2435785ef250e1cf420f93438eaa13b29a0c70d01363c9c1f883ef20ce490483040eb816a04a408840e781ce03ac015533fa216028299ec123027647247c4533b818e019299cd10304394b1640581a88e1b026c79380a91d520124386815101421f7c3f0881723b60124832900f0bba08dc10e800525894cde8ea93358e0e17f2999c18f04394c662c18388a53f14f42a190f5072a418a386c09b1e4e1c34832931901523aa4024929f201d4cc627d84a4a25b0ff4896532f80664cb63d987c500d14a7e98e931508e211e4166929ea633026c793931901523aa2995c36f26531acc2b65327807206b406993258a7a10b41ba532380b600aa990c7070bf14c7e8b4838aa633026c793813b1f121c3423c906500924c7a386c70d01363c9c832905f01520524754924120c2012498c931fa01e4c7611b931b0fbe028a98dc8170bba08dc41b801304394c66024847108fa3e2408e82cd262a403a98bc7c510aa0dea98ac237225e49a2920c3fd24814c4e43c8884a4f74c4c10e4849885a0dba386d06724f608fc83285d701363c9c0548ea926221f7c3f291d523fa23142fc85f704aa094c31386290e0e1c342928329055a0d4c0f981ff10914c4e40d886aa4f7026c793906501523aa411f93110fbe1f948ea85d70bf217dc34d927aa6230124898530f878619022a8c1990aa14c3644a8395002e0dca93bc84f06a547061a9883f109923a632584f10ade10ec1bf4849909e21242a5409b8136417c83288e907520fbc83091c102a2058c7c4812d01161f44885910702220024294809ea3834c0c1d583f120ce0fac82883ef20c20f7404387d923ea47f42fc85f70dfe1c1c29e90690a32) (ReplayFast.packedGroup 6 0x478c046550d80924b3a98cc3fb2631542e0729254aa1301241f2943100cd541e00b939aaa0b01248f3c02f23cd540e1e88374aa030df4a028406a9ff00a40e554fd8b8e084aa7dc3d129f300fc1ba54f7887653d61f590eea9e70f9420254f1824e02d48e547c98f921f52975c15725d553be098808ca9db0f441b654eb896a1abc39d54e987b2053404b53eda4aa4fb422654e7a6122a5e0228374952b2a54a738a9305ce2a5aa73ca9505d20bb45f954c780924cfc0344bfd816a00d4a63811297e3160c1218644952b2a545f882f317f95376131826129b9301e0a5831c97f7539c6038bfb05ce3002a73d4e717fa0bbc5f954e785d60bd45f840e382ae3e6a070c0e301c200aaa72c3e50145538e1f29171809245c405154e1809234b2a6fc14b0e62130aa6ec14b06b61cc418d54db83ea2f4aa6cc86d080d0436883910b07de0432a6bc1f504de06b2a6ac64f28a9534e8fe81f504a515362a692c0a9a33c9c67987df00061c32a67c04900aa396aa66c05528ad532e074802aa99316241c854c78ff61f5c04654c58d8a1b0c3254cc78d6e09f204fc049013d28de44b88f4946b28d46638a3708b628ea663c45f08ba332a51accc3146a119c66354c380aa0fac0534ad1961e2b041778ad0a9831404a5fc3e1081552f61f28406a97707fc0fa8e8ea78f1a649e347c18f8223baa5cc83d11cd52de1e183bd296b1b143618640a96700cca58c04900d152be02e838c96f709bc5bd54ad8092515aa55c3c5052652a60309208a803095436c91fd2801529e09380928b6f16dc36d54a5816a33caa51ca7b14da0bbc53754a1816a049c679cf2719cf44148e54a3f947e2324671cce308ba11646754ce399ce118c67948c988ca232422f8ce28b5b16b48c1549fa2223812a4ec7dd0101526e10580b0a9332ebc66985a119b5525e1fb8657083552561e88ff507963fac283949507a23fd41ea8f0b2606379443783cb1fd60ea4204549587a23fd41ea8f0b292710cca4654918bae0f8c4195411a8221022a47c15109dd5236099948ba60644f42525489894a521e89d88730811521623983e1106d132602a837c8987130c1db84c8a907141c202530f846e095440f881d102e442c98793caa90308dc7e34215858e0852903d20701191d1609f8744a8ff122c0b184ee81d711e4075547d88664192a3dc5dd04413e262028f8910dd51e6099808ca8ef013c1bd45c98b92290230bc6170772187aa3ac48b023951ce37686ef07910cce199874aa8e3166c461546f8472087aa36c39d00b614a2a35c3d1079151a61ec81490981519e8b3915706e551963d787ad0d4a29029fec0370a864ff2a31c6e923a15186370874aa8bf1dbca2ec32906a5516e318876499b30c9c1a94cd5a3de1d82668c3cb23e52eb66688bb1175a166c5d54cd199aa16842cf8cd099ab33642ce8cd4a3770f8420191bb09ad51664388406a8af0f942039415014551562f3861aa8a71bac3b154518cb6513e1e7841aa89b11fc1fe83c8a5b3011496c544b806e0222a24c3e3080d511e2a1912aa88b0d1c3b354438a16100aa20c833116217e2a1fc3bf23e213b41a387609f9f3f3c08d543d827e50ee24284c0a873191411a9110a86f0f0c26054358a224d0aa19d25d23f550c6a058404a85f476c967542d809e4b3a9a1c3fd26854cfe99f87c4a85744ec25154298d821732a12c035024a02d404687d10faa215494b9424a84f156c94a542586f64ec422e80cca8471cb428f84c507861852a10c0450ac60dd2a0fc4bf283b17ac2f48437283710d43485419831e1ed2965c0312595505e07c80cca82b1f9c43b541382a213caa08c83310d9204e40988baa81f21b4201540d80663aa4469940b8f9e21daa04c72d097d4b662b492d8a80f063c0d4540590b221c2a01d1d50bed500643a8406a7ff00bc9fec5f727f7440404451e191a6478404453f988f220da9fbc407123a21ba9fac253014a4fce885881c8a6714cc297802b071e0e341fc917ea7e308dc885913f22624fbe00593caa7db0fe41c653eb848e311a9f4d10b27a54f9e0108080a7cb0fac98a53e386de0e2c21a844ca7c3002c03453df872a48f29eec3a521e94f2688e81a88fff177443587ff10364f2408853db8912121c9da53d98bba17dc9ebd1f51069238641c88e083c7078c0ce53d58bba20ca9e9c05507d6028241dc85910754f462ee8836a6f70e8c9bd53cf87f64a229e6c23f01494f2e2ee821c867f047c19f811aa793003c10e513187e244c29e3c2ab0da14f161209110a7834f0406653c3898a130435786ed0d214f060048066a25f44bc89153bf912e1c4a9dec87d10b54eee02a92fd10be1f9c47553b9883e10e29dbc48f091a4ed62a985650d214ece31388c50fc9223e3fb888ea76311541bd53af8ac6072a9d6c44119894eae0f28537033908362eb85f6840b081410653a98d5a15b29d3c3ed1065222e3f9888aa74b109c92a531787ce110498b53a388fe12fa9d0c82704e14e7e0cb82a0a73b177c10e52fd87d24bf29cdc02303954e66943900ea727440c05251c580be0a82886c0a1221a0232896c5e7201f02148964fcf898e047c19fc33f115d3aa60fd91268a530fec8e243a789fe128a049c093074e14a49ca8fcf01523aa40f99393009201a43e387c5102e442c04983a70a5202a47548049272a)))) (q (q (ReplayFast.packedGroup 6 0x6dcae18976855b244c4da89291302266c4db87790d2a263c1e383bb0be618544d18969049a0ab24d1c247232a18844dc83290dc2518451b87129337020c4cd89a3045d266e4cd89a38c1a26ca4cdc9b304ea24a44c08913136a266c0db898f0562067c4bb95d910522134ade897b0646020c1a9877d134e1064a4d86689337020c4d9860d22ee08ba489c929130209d49ba89770106009c00c89b32bb6072c11789a30daa2f143548913018e266a4d1c9470c9a091c4d1492984ea0f1c1dd8083004e00644d895e3136a5754162915112661aa44948231045618542e281ca9253266c4bb830d019224a24d8c27526ea578c4da498f84ea0b944d8898102fe46140c38183125225ec4d3891305da25dc9ba898e93630b948c089772b4a26c44a3518185ce574a4d8c08305ca08c44d9860d136e0bac4bd95a3134709344b442758ed2268c13a897b12b620b641689b92b7a26dc0418231045e0b9417f8303033e26044bb8329054a1a7c8c0427584ea26044d1808312b60d6c11842ad855a251a2e4c6a90b9109d613a895a931f119c4da42ada372263a13ac32313461da404189b3046208bc1728275109e0d4c15282ad230d09d604189a3045e067c11882e50ed220ac46d8275136a0ac4aec8977062206dc4db89470d2a093436889690b3e091c31a89b084eb020c4d1822f033e08c41728797136e09d44a381b72b9d09d604189a3045e08c4013801903de072c126827512d2569c3298246abc3485413855cf92ee0a9434f82709347268c4d95187928e06dc4bb49a38ed2193c1238969230e26d4ae789a312f657844c095e3830e060c4d384671225578619585f32bbe26dc306895aabbf0ac434a82eb0dca0d4c428c8510e25268e4da8085105a46148b082e122da1eac14b8687030a1464489844d08be268aae7c64f048e25a432c865d0be61da4172872f2a7a26dc4c0869505620c941a9884d112e1c4c37286e112f620b44dc51878c9e091c4b480830cba02c432c85f30ed20f1c1dd87a30f421e343cb8981137226dc30e83250dc2573c17295df0d261aac389897711de0a948c38352abbf29041268946ab9f020c01380190456573cad38a410395573e4d3802700321aacae781caabbb02148b082e1050e19d436d55db8b8a4532aecc69904e1575e3588278abab1e6c1629120aba70bd44bd95bd136d574641e91d0ab9f263c03f891308ce118c4da9157133557360a595b4ab971a9436a55a3810a568aae4c6e523a1571e1a28764ab8b1dbc3a6c6e10e99570e34c918184e246041a9433d867a191aae0d15b29d556fe013801926ea45340e555bd810a0c1c8b655bba27e441c10fc21f04360ec40078112ab731c54adbc89711b14e4e1f893932245556e1f8955aa1fb43f40d555438a2606228e1c4792a86470c04555b58e621312ad9c6e90e9927064e089bca68f00bc9a355b1857a1ad40de827cab5f1ba4268874c92c7258c0bf891eab5b1aacad355ab80a2014c40355a9a2b6457aad3c2c10db51f6e1f587daab4b020c0db822aa3231adc8c849af934226bc2508998ab470cf48b055a18e72186aacfc2372a820294005810704352686acf849d093e2682acfc923093624c28d6c78522411e461628791235956763548bc0ab3707a412555998eb2059c2795597852e1132460c62b1182135a8e5c15723964414a61559588f20b3c0af92bf28dd564e05293f3a7e60952ac8c86f11a5563e9168254ab1b141c7c4558b84a60ab412a5589829a55a2ac3c137011556161f18055047e028cac1d10b10da234aac0c3e5009207fcaa3557f805e55f60448de510de5122abdd14b071955e639b8690aaef11fc1fa850f09e555d694f823f2ad555ceaa09571a2165362ab7d42f0fc14bae1f792eaaadb08dcaa0956ba7e6094aab4c0410446025a17dc34f05f551be2ef946eaacf502c2065565809e55244695563806655860f9954aaabf177c0c78627118e0872aadd55b0145557602a92fca5ff0b3c2ef92fea46b48d4253533fa67e019aaadc7e5118a18a2aacc02322ba0e32754c0331d51555e3a48d0caaab217c3f380a2918f206c463439b87e60e6caa9c05b07195546297858ea227448c8899302aa9f01ac93a80caaa9b00c4aa5c3e50092101caa4d40b00d1551e203940b2441449e027912701364bf23fed14301150bee38582fa875b0eb400883af02be0b3c3fe9545903208820afc2cf025e044a05cc0b902be046a13bc2bd04ed550e0968110a27b44f40455541846e028a2b3c5670aaa1a42a5fc4fd297d54fe12094e2aa7b0d6c333553b807e0dcaa9cc25b065a20e2a9bc2bf020554d60eb85798a4a15e2a99c30f0e8154c61f18408aa5f06049ca50ef87d643ba95ac3cb25694a562f383d7289a4ab41e4483591ee1d323fdc55d07b6089c94a47db80aa442c42a87db01450ece2ee82cf076620d43fd88190226003ca3d552d8bba102445985f6aa570e8c8f9548f87960e4c1b650ef90aa442c02a90ef014210eca475529809e0df2a93c5530aca549696084beaa4703b422655218aba185aa8fc3cb07260dba215c0bd085554761e785150cba106aa8dc21316a954663578438a81311fc2889408aa2f0e5495a51c580ba4712a8ac3d506dd50ee0a1943a952709bc549440b8a1a102aa89c12b021954460218374aa1f30842328c10a3c7) (ReplayFast.packedGroup 6 0x1ce4ab0c14b23d14b561f692d490a31dbc42852ff825e4bfaa6bc03929ad14ce33f8532922746a4489527187ca49c29c9c2412725470e09691c2aa8f1de4aef539188fa4e425fec12517f9508e1eb9422a7cb01549f2553f87c6510a6f0c3fd1bc125de155897682bf11e40af49af824626baa9ad1492b7d52ae28c9598875b004c1d652f387d64bca464c0f31191107614894aa86c70d8c20e419584ba0652430c36310c1547619495c489930fac264551b865e56caa8ac59d2a6954461fa951ca9930feca6445b78d5216daa6fc51f29bd518e19794629bbf058c6ef48cd8b3a2332a4dc3d92b11521e0219514998f0f54a8842bf857e331aa30c0e5237d15462f68550a2ff1b1c8bf543b87ae5682a19c48525bd50c6242813f098941a639c9068a85b11cc26c53ef8f6e1f828d8d1b10c8116be29785af21e54f1623f851309814f062b184f4a72f00dc9c6c0892717379484151af808646ba9bcc39723e533461d08cd0a677120c9da52cd87be54a2834c485028a131a799c13d05ae058408c4eb582c6122c09e811a8c3f3ccc834861f015e3ad2165c2cb12654a2643791fa9e673ccc841c86f29793cce841891d1e6547ee1f29482a107187c0548eb4949321b4885886f102e2922840d3ef2a814066966837a8f871f0c4738714942b0fdc50a497b844e18723f9d1fb0f9e1fcc9e0461f92f6024c30f9081146e406282ec03303e655927ebc6a90da926e611c940704a62034410497b815a25ea4d8c435095a4a224bdcf33005e02243ea91db12f641747eb8393009226c44dc9220a0fb14f41064fd780c602c24bdc04f0c3e4204799802f01124da43e88de520fa442c43788d320d241e47eb897b2262420a83cc39f0ac64ad2838c36108e60f9c41949a78a7a0db230fd38b0c3e41743e2910b134e420c9e29018934f187c82e89a701260f7c8ed887120f2520c83850798c3e417402787c510aa4cec4a39078a67711fc28983fd21dd269e4d3933b20f24de442f87cf2717187ca16905ca6f3187c82e936d809e251a99dd33b20e20fd4287847f0c3e417402792cf21de1f129abc39f28a14cee30f936b20b945dea1787d49f2b0f4c1cf855b06e126de02787d110aa251a252c4a507c2521a30fcf951e6626dc838861f0126141c1e9917724ee54447eb855b20fa07ec985c40d28164a3a8bbc9b720e2187c0498507085a45dc8fd87cf0fe600c407c93c0a2ef3e54799812322ed3e564db90710c3e37d60498df38a0e4c0c09984332865187e4db907107a60fcc1c993811fae37cc6fa841b09f2406430f930b0032020c042836f1e663e54216880988f204b4a45461f831e00cc1e9861f28aa14f42ad908320fa07eca038809227e4492985c3f328e61cfc04e86ad291d37d66f983930cb64e047eb81f300c6546a6f9c0ad07264e0411549b787a64c2c6fa8df3136e10dc833933b07e60e4c9c0935726da106c2569389010608aa9b6d33b07264e041e9930b1bea37cc4db843720ce0fcc9ab860921ea08aa9abc06326ae196c109907d03fe2d529abc41b096a186a99dc0f90062024c99d83fb210654fc80c533ba61626dc1e98df51be64cec83e83950ab60dc400b801927154cee0ff80931bea37cc21b906707a64d5c1e4928f28164cea9abc083010a4d5c79981251f294cee23f94c120f14c2e1e9927726163f5c83e803303f64ceca888f33251e4de43e3533ba4ee3f5c985907d03f600cc4db83d31bea37cc2b28553276a419c9608723098e12fc09184f92676024c9ab83c907ba0124a188068a6af020c9a38f32a6770fcca8f8019271126de1e9868b086a120493b8fd7261641f40fd89b720d20fcc1c9951f291e005c00c838d27060f24879860316a926de21a92771fae4c2c4db907ca6170e542ad94eca4ef0f4c9ab49b783f601241f29547136e3cca8dcc03f072e0dba8c5c1fb0066552a8c3c3d92875447688e81a4a303030c9465177a2ee02b48345177a03228dc840939501523f5c75a910f83e601240198ddd936a01a251bc23707ca101ca2b886f0016205c9e549b983fe41f24dbc03102924e547eb80ad2ac2024a4dac7c522161f1c40b9396936708dc88749b1879602b40578f331d6a00bc02480890fa2442c898908307ee195420d851720f20fbcaa09018934f02b479949a38092266eab791309323107c225498f88e64e9a4c0cddd011125ee0cf85f3010e08cc4bd83a1073e3ad410981f3082e2d6a4bdc98f20e204cc4c8898f20e200dc04687d90faa1f5c8fa881123b644ec4bd899b20fa07d44c0499b87ee0f2c32a841b09f21294216836f002e00fc44a8eb520ba07cc027933b035926462f9898f20e2021c0cf823307ee0f2c2a1907d0caa0e7c20d813303022a7a4c7c3f7006e0f2c0578eb503e648cc3ec88111302150c83e8655073e147420d4981a80e40624bdc3b10bed1926183936c8c8719241df864292ef57648c593c692d30f6c04b495b80be4c2a4a3c3e7271924a61e9856c92271d944e3833b06392146370885128bd20b63728714855b0cbcad7427592b6263c4948981122626d4158899b136e1de4156882d12f60c8c93b898f1252260448989b5133626dc3bc827501060ab4117882d12f60c8c4a38969048e067c34a82b11056236caec86d1136625dc2cc8635036e19a420b8990928f067c158824d128e)) (q (ReplayFast.packedGroup 6 0x5c762ad839506e15c6e0b18120ae3300fc0219717880202c2b8ac18f03e65c4e892823924ae094a3e4c0f90f915c4611b8d00ae1b21bc4368de5221649c29c6d45700024e3203bc23f2e1901ce03b807300555c3e1e9855b0c295c3611b8dd0ae170124aa052bd844a157495e57098ad208aaab8d57126995c1e1798b76ae0b34cc11b9456ae070f9452488d2ae03440cb0156ff9b9a4dec6e55565806207fcab256fd846e5332633c2f505d6319ab79c043044e5bcab7dc3b1095100ee041803aadf3020c0219208adef476c89c56f5831e06ae01c81aa807700ec99153e9a7d21f42b79c26504c215a40e656f184ca09849d756d987a60e54b6c56ef87ae4e0a8f1c03523c54c8e132826726455bb60a195bc95972b741778aca828b0514ade407580e201d490456eb8d3e20b24b4c22912d156f624295bcadd307ec9465559aab257f2b73c00d29215b16b628f08a5ff14f421683728227441c08992feadcb0e549a956e3819a003c9e544f5887213d29a9c5632dc121fe143935290e700dc8f04559a4ba022a2a6c5590a991e0e3c1887f10e5569ea4295a6adc301141e88370adbf013c07c91e6adbb0e949c0566b87ae59aa99dc48126755b6e967940b289153b621694ecadb3156c1b656d790b6224426b483b86c211cc41d936c895704d438884aaadab00149e552a3a5464f2ab69d0672d615b46458820ca393204c2fb488f88fa223c8e44d6f82664c0c6b787d6ad9f00fc90452bfa57e492255dc13115755b363668d04aaaf1b34aab4d038a1a340ab65c0372b655b261e884c4ad8f1a1c39e40e581ca11420d5c26f035543f6098826f21fa0232459c8b3041921ee2d1887b10e135be89d947c9a0335bc6b682a0901f1d2468047ef8fde203ab62c7491e215b0e1f183e11eb957660928f8a9c9704ccaec4e499c92392c15052a383164a8ab60c121023604f416e566b8e7259aa570cae115d2116c57156bf8e6259aaabcc7272af15af66018c20ad77336c66b859f175d5ae609881251cdd504e3a3941288df142423756b782a24cfab42c13f01712aee1378abaa8f751ec97955d9826241ba089c2cf02253b661fa850f2d090886aec8ed10a0a3b62089c3a90756044c007822099ef1104281874919ed5ad638584aaa563143c958482387d6208ab59c39d07155ac639c83d70c395abe22384eead5b0cec32356ab88aa53d22e8c6c50d821742b54c26104ca0712b53c15127a55a9605e8690a8f721543e8410f859e51ec007810ead4755bc97256198ce619f43619618ad4304dc0958fa094834d4ca328a410cea1d9ab4fc49107915a762c986850ec50c6637f8318ad37052cb4844038a0a100ab4cc3ef10655a5e383961eac27584c3ec5695a27612a21c7c05b071d5a4e6ad8d5705415a4628e83cd09895a3e4e3831aad1b04c4049533f80924cfab45c6c30c855a2623984a2862f09841318316ad0f0ec4251568588fe43bab41c85527615a063849212acff53bc049567d875617e2b3dc6c10d861ebab3bd677098559e637f87b0acef56743d856758e8e1eb2b39c85525e528f651e8088a10302243ec87d11032442c8405671876a13bab37c7e110b24bcab36c2890205146e1e6851b292d189635d86bd0c4959ae2428145098940660279018a5030f3428d9280a7470f3428793a28f9307cc3e4944aacd3449481755bb859e56ea925c5132495599e09f95f090c70d6c09e818886030cdc18088ae83b30974431419583b20652b32c1330e0e481ab31c30f03114bb685c92ed1f49570e1f395c2a24f07fc89353fba7f60832b30cdab1b5a0812139c27305412c2e2d08b0aac9b0f8cb26565f85d60952b2ec14b0985596e2da8662acb31bfc505565787da570ab2ac0f902520332b29c51308fe233ab28c2cf28dd593e1188be8ac9b175c313540f87c6503ab25d4c1280a251ab24c8b30805591e36386c309e1591638885fca4f708e42ef818f24f5590e388812f094d59063c58248ac7f282c72b563d90e25302b1dc22f0641135626a8cdeac7322cc2fe563786720d7ab1ac85526d958ce89292572c3958c62eb83e9106d58be3889440ac5b0cec3b2562b8df20b82b14c58d07214f869f081a4ac4f063cb12c26f0349588e0cc853aac431c44b0fc5d70bf1587611c825491bf228c46f561b9156227c46656198e861ea2b0bc7470c9558562288a3eac2747d42fe56119162001489f93caac1f098413281caac1b1fbc066560b8ae657b2b04c407245a094ab03c26f17e94c06980874aac0b081c10082a0ac07177499943b388f204bc1d955ed8bbe57b2b00c07b148d57fe1118092abfb45fc01555fb8bba501c2fdc8130bf551062eb9440abf357e42fe4585801e034a0f6c58503d957e612b95f7a3aa207aafac83f0f7157ce0a195f1890a0472af7d3c3079157b611c8626a8670f64a1955eb807a08baaf4c8691161579e13082650399579623c812d094d578e1db83c30c35577e1f183df1d81576627e850b1dc1574e3628390a73b063c9ce55cf87ae18541e184beab8b0f84ae1c47d10654e9e23985df274d4bf602792fcab7f11e42398fa2ab7b099c131811eab674b1c0445373891e4dcaad7c3b707861872ad3c86f297d11be366846eab4b1ac413d481b903621daad1c2730039568635a8278ab331b1c07682a0a8531b14a14558987ae) (q (ReplayFast.packedGroup 6 0x41f68d882428a6b19048d892ac8a5314a40568f2a8a5302bc29490550a6a41ac9b58eac8a5341f4839839907e60f2c89390770a52160c00b975f06dd449e83e907320f23f44a2587d1221602bc94f8eaca0fb02bc756802f010e0f2c29a906b20fa41dc893907501124da43ec905523ea0e4cbb092b50a7a4cd430f94978a42525abb0d0751d5a07fc2cc853520d63f4410982330a862d6c99a86570c3d449e89380af1d5a07fc01793810726260482a5127a0fa41dc32880af1d5a07fc2cc8fd10426512c3ea91db256641541c98baea0fb02bc756802f224e41541c9907d20ea4e047e89761242d41f60578ead005e449c82a83930bae02249fe87d91fa247d483e92b4a5fb08fc90b4f8d877e1852386c68b0cee10e229ac535015e3ab229ac5351f1a00c40568f2b0e1a1f7c94f90770a3a0f3497e90732ecb0e7c50a52fd8a6a3e340568f2b03fe04949a34ffb9ff64bf2bb1c39914294f361f893ccaec308e4809575f8712208ea57933c8a6b121404283cd1bd2379c28e813f098202e421a844d10460fcc1c9946b071214d49e14823904602bc0568ead1e5600bc07c91712ebb08dc809575b850e090abacccdb08be28e2babc6cd19b55d568de94f4aea71b34284877ea5f3557497c97518ae6175c1f48626868b18e41a2876081c7038c84d5361a6c2512aba7cc252e9e34863b98d20ae9f1dac65b4d218ef23482ba6c76b0ee232baab5c2930d1e11327f5c2c32c6d3f4eab580a282bf057c7e98feaaae714c49e1510582ae03ac88293d2a6cf4bac9b387deaac3013c9b68ffb90be1f3c9674f0ba6f20e5c02d85332e853a3609291e282bf057c7fd85011e163a34a4ac40d290321c4803d1db2a193c2e80380a91e1551be01a91e4a71f1404202940525e54016396938e894b13f423984a4a00714f46634fdf998e46bc30884c69f8f00fc8f9836f0d6614c42b6415f9f8e057c8018fdf149240147e9cfd32e994e361fe864b0c8a1d543344fd39fa63fac803d48127193f4e7e99006a10308dc8405005880e3faa7e9d0052465057e7e9815f200f02bc746415f82be40163e8910b1fbe0124ab04ff58bd60efc02d91b92e6a107c1c54fd39fd6057c6f2886f1fbe101a0afcfd31fea057c9818f0a82bf057c05480311d193f4e0af8fd300020014a4a80832ae63f1c802912510321f948984fd3806a3c2a0afd49502be3fd4a378f0b0106052405491e91d1a1cb439c90071fa655cc1a79005047e4fcc94f5479845253a2a37c15f1fea02340919495026247a439c8fd282bf057ca3c8f0a82bf057c7b9c147045246ba0afd46f01523a347e98f7300923f7c05a8fc72a8244140af546f81523a340248fdf292a058c09d9475059a44b47e390052a82440ca3747f388661fcaba6c0ad1e155d2e8859130ae93005c02f934f06e15d1e0b18744aac355047e352458a324912a6ac083290e497e92f9732a4771cbca6a4fdfae8e3c2ca4a83e51fd60fbc7fd83f1200a3f7cba2900707ba145c20d80af0ca23a34801923b0dfe1c1c3848ff52ac23f4aba3c3e5015a3faaba2c515292d3f7e1f58fdf07ca0e4c7f55743a6f24ca48dc574187c6520a0a0c1412ad150261eb94088a6f079429b8592ae7f1aa49dc573d8f4616ec36b573b8b764522b0dc6bd0a4a586ab9cc56919a13bbe79481291ddd5cde2f4853aacdb0a6cb365735a76a4de250fc47f2686287c429573387a25132b98d131282b5054206539b807a4e6c040572f8dd20b42270c4e109ba0f228acc56922b15cb61eb872d29a95cae096808cae5304ac0465727884e03a405f54d38d5224ca088c7f7022137760f98ddc811f0a4414294d3011e157410b571b828e4e52b8cd44910de56cc40b96ff800a4492386c1250e19567e245826304ce5c6a047c26504c2089c9ca808f039937760248ddcaae7179ca26554b83fe552aa69c26504c2010411381c4a93f049c5414e399b3e3742701d449282a4a7a6cfc3e516ab0124ab94943827e56f248fc5e707ae5132127c2371b4501d603a89052e3219ec347824f1c72247c6af80a91b124c0c3e8910b293e4c8c1cb83bb08720dba48fc075120a52b2127c075120a093ca568d5e849f01d448297190152093c6c49279293d241611b8dcc849f0a44147803b264636240428dcd0486367c11b8951024a08c40a5891e80eb5c6403a8401016224144a1829105265be4030971d049e462c6e5424f85220a4cb7c80612e3a0a14482819f041e0a3c121894300920f941318261046e07ccaa089b5169a2d8c5b087e5227208a48fe8deb05ce093a482c94300920f9420089052ae6368a4a5c291050a085cb9049439a6610044a196f90161250e11b8401120a34b41f28291051e0a14149804700c25504b8e87e529a65a4a482d6f3016101d6b8c80752e4e0f4c148828f1b46090c11b94cd1b4e4de499189510c1225aa03ad37b00ea02a46c1937b00ea0a44142819f04220f94b8c828f28961f643e8881922162414701932300b6021412196ff1b3a08dcacf891f072e376a482d34d1b9501d65aa8291050a4dec0cf8211072e1a3c14992550cf61b6c0fa807500f6252c4a1845f12092d561e991f3033e4dec1488285042207d45d7860916a95c9e9c0807d2e415c9604380b0ae3b0f4cb8e51e1806a4782b91d42523c55c8613282610ad2072ab8fc439198d) (ReplayFast.packedGroup 6 0xed41c64cd7871e0e2c1fd915c8f4f1b0436187a6917b22f466b51ab8262049c8d54d19962216745474bd797ae346468a577b975e167466b4aa1866e0b7254dca9d1542126c54d43338dd220f44798f9104720ccab2ac03108665952bbcc45f29e95016469940529e95dde3028740aeeb18e412257738bde0f22baec03723c95d3e1d49492ae9b145484f52af88f24abcaf2573d8a121c1caf2563183f658c2746d4251d194d0e1f594f51e5610ec1e193429d5b01541f58eacae6b1b548a486a50c295cbe1f28a49081130fe61f8c4b98821dd462557218de61d7ab78c4410a0611a2b75c651289d1efe12e825f0f7d50de1dc9436ad571a649e393bfa77e23629f0c033103e208440591db27c106b60198064834f06b400281a6a6ef5a7c9bb8e88ad3f07d40f98ed2acb7090497c51638cea458a657cc7905ce32ba688c68b0d0a124241dc3e7107514e60ce868b0d0a14e4b4f4bd79a222f4c2cd8bd69a2316842cf8d10870f45fc015838701de1142b29c61f1f6e0b3c825563182ae531aa03d40710264462ae1d3db0c064e22abec16502ce5812ab9c5e707fa4e22aacc6470c8207a42c9540fa922503a447c157111d23f647e947c916722cca98554fa50e5ccaaa3c50f0e370fd420d411f8846108408f47178702165414d91be8cd71c5c335871aaa13098415e82a0a8b30cb48b954338f1a0d121dfc3bd077e1bf24c5c99708be262a8cdd19b278d2d8e192832316c5499626590d09a4349946128d2119713c2e01f8f0aa65b0d84027932ca7c705249ca53c3885a128a894c03322514e961e99734a71700fc1cb805b01014d169a2937d83e64dde0ff815ea68b3abc0fa8e82a4cb1d1cba752038ee65d32802c3d72009252e022894aa0ff0bbcb754cd9855e3362101c3612b8507b610181eca0f70214a194ce38646551a464c8c919c541be1f89202a0d7144c83550598aaa5d7280bc2c52e79404e02296f09fab0114b904f91865e5cba710c1672ca50656296819481d303a49d24bf180ea38824d8c3fb17e123a61fe88e8896712cc4d848e5acf62392460c3ed11813cbe018954e9d630f0c9e14ded8de60f22679c7bd0f99260605a812919e523564c088d5015a024a4c0cded1d622354049898120f241ec0ff93451e5d26064c0853d1e5e37b47588fd503e6404c89549819e5e37b475889810f923f524c0cded1d6200bc46a809320f24ad483d839303fe260482c4ded91aa02bc0494de78a0e49926edc03f0ac6082c1b9801d138a487246ac8d520de376c29483e11bda379c75847f382461fca6f6c0a920ee3cba6edd37d1bda3ac402d83f9072e0e2c22288d520de3e441ea8dda9f2346e49bc8def8d6610e26f6c8d520de37a6018850701f254226f3cde92905376e6f98f2e91ab4e2c6f385290a2611fc9be83f907a237bc6f6907f1d6202a41cb91b926f23cbc1c68437086a14bc1f280350d22405c6ed84f302a2058c7c888d5076208dc51e4ddb87f20e5c1c683d126f21d6c37585af1bb647a283fd37d1bce14a4289847f01f200c41fc83d107ca4bdc99f87c70f8a476c0a88de5221621c483f8f2f26ee4bd42058f910246187cb3384c5295622ba83fd241253e41fa9c5d37d1bce14a4289847f07f20f446f78ded0042005c00f804700b65d1ca358eb11f220f9401880f9259e4cfc3e381511bca13bc9bb8383088a3cbc1b881492ae5379e2808de71e5e0f84a374de787c202a475880491bce4e3a9bed05907be41dc797937d20de02a4758804f27164e3e3e292cea71702a4758804f2216215489880a126da41fc0a892410a514df682c90771e5e0f7c283840510e2476c02a92cf01523ac283bd38b117d41d653484f0a0e7013c1ef92cf23b65162835c47f28d1415642a96aaa027063c80b4fd18a0214a2795c0550eaa0ff4756c6470c8208d42b7937c9beb46f42644de980920f944368de7a216550480b49b387ca4e3a3ffc23707de055c98d87ff0fbe003405349739bca4a224afc001000a26ca486c409085a498a294c90d20d65dcc79585291be924362948093121a4154bb991e11e55243675683d10a52024c1f2803f12be41dcbb98f2b1bd2379c02d83fb28da0e5c1c6838b27c646e42c49169083e0a2c21b92c104f61b6c9e7890d132e25cc23380c323c5257e294809307c65dcc7958ead12be0d84809937b074641d483980371fa24d4c835840710de37948ea963101161264b0f50738a52024cbb9957d1e55404e4af852901260f8c839857311a621d446295ed2025257ebb98f2b1d5a41544af83d326f64d7c9bc90731fa214f40fa80371372404a4afd7731e5641d4294809312be14f410688b11176442c92e9271847e49c24afcead12be415498f8397007e016c3109379076a0eecaac838a92bf5dcc79590750bae3ab482a839700b614a404983e30c423f44119944b006e1f646f2925d242647d4437820d2a6214f49bc953b076a0f441c6838b20d645a424a921d10d6596c4af531f872e016c1058563243a4de4a9d83b5263d5dce0548eacaee30e8c91e528b80664a2abb7c0432e395d760cc85892e6d3ab629480932eba3ab2a59c1f329655db611f9456aed700bcad953c980664f24a58575d80925d74a2b5769912a005cb8e47f38062141c07c87f2a7af175c9eb820caecf1a2c2b65761844e1862893d1d711d5))))) (q (q (q (ReplayFast.packedGroup 6 0x235c46c889720fe124c5428ba50f262e7434e843917352a16479883d06663e44a8d8251274e20724b0c09306b62c94049876904c609845a98b7917162e8c5d08731062a1e1c9e38e0f150a2e9446b81290dd20cbcae842ad828a25841568b258f461e5c5d142ad828a0874047866312c20b942cc86890cf6098c130816f22de2e8c5d0879d0e862e7425e8461173505be3b4826304c21e543cf87a517ca2e545c38be1179e0bb49e38a9111ae05bc47982ad1649258648287a30f4a098c130896116ee2df45c282f11502119c0bd89f692c30bbc17c8b8d17262a0c0bd846713f12416131826116f20bbc5c5421d811e389c0a286591c3a08746e0484984c60984939824f84c6098417582f516ed087604786590d0619ec148828f050a08e41228b4d16da18245b5859b0db62dc20a2c08f0d120a4414782850ec219942f980751c4e38bc1228dc1047205145a68dab044a0d7c4828092828b023c148828f0472448c1228b4d16ea44fc306881d16e61dbc128408f849e19442f98075028a08740478dab2f5a00cc6ee8dc0849f08740a2884905220a141278bf12f5a390c32b821703fe25846da910f1b9925867268291051e0a141328261008207146e68223048608dc1af88d5120b0d3c5b2424f843a05144248291050a085c4b0824f1aae387402483e516fe5e7c4828fd296ff57fc6e5853d16b344648eb9540849f258410e8849028a0a14148821704ca098412780412bfe071429e809104465be40238b591a8a34cc88c88b11ba65eaa5acd6f9008e07fc1308b7f0f8e2d648ea91191b752dfe018806896b31f1c3e691d523fa17f412b82f505ee2a02127c2850522085c346867b04c60984bcf856d2df2011c905824f1b56150c89c8b5916fe2e3c3e387cd012247548fe8a890bfa095c17686ff06960c6c049424fa95a462c127520bae0a35124b0c0ad0289241611b8dca843b02a40a2c849028a2414afb9711046e087470e89611bf201541f5934d1fa61f7c8c78de5102e2fc4b6a808892c321240a289052bee5c4410e8291051e090c4b0421d846e01d41f285dd21020014000821d2207440ca7249619c3a016c11b8263242e36ac01e9323241602144a889611b320b3c049822517e2500c29e9378ae2305146e0814520ee57de148828f050a0a4c6bc807507ca5e8c2034905828a0a441478285052624146bc8d232e2252b2482c1451092241403a97ad1c3a5e948ff4905828a21244828e1d2f4a47fc6a24905909257dc6ab802f07ca2412afbc849050a0a4410b95811b3a57da6e4c53d19a105160578144920b42046e541458cae194442481451b12390cbd6890523fd05161428291042e05146e48d232bef34cca01d119116222ec885913f24ba45064af80889ba708dc6994dc9850a19ec36b8dc91b0648cc3ec91f52232372a6e4c1ff1c6e374c6b6923322821f648fa85fd266a1de43bd8dc90a3a2f3271ecfd304a60eaca01881e9c6f08dc88c95f704a505160a28d9d8a7a0a44147828505265a4c2a197af1a590516bdb8d8324661f643e891f5028a17746e54145a21617e437f97b71c8e4c843848e371bd60f340a28d9d25d638f4287847f02961312bdbc53d0a865ebc6b4824f23fd5ed61f095b2af67207cbd8c8172665463e2f9807504ca09840f781f51b5600f48c781c4af5f0114b07571f8cf61a3cb8f57ad80ea35143288d5eaf3f4df4148828f050a0a4cb4981f51a5957fe020960e90931954bcf80b12bfe2122bd5d10b29c957fe326865517e257fcbd4c3e5080e5e9e5248d32aa9348e40f980332a9157fe326865517e20f9420388711492476ca598da32026171c91e524b87ca3f4a424d79f0caa35143298e2f0162099413097a5009221240518fd30fca07bc0f991fd1b560954020834f2bfe0712424c6552f4a5e7c6a286531c5e19340588bf107520fac6fc97a7111221243f28e0f2496027a424c7070a12128c1ea8043072a2122925c15107de385c1ee808307b211fc8f7924aaf4f0eac131826123ea47f42fc932104aa1bfc3848e0f0696024c0a6831aaf3f5e7c1059012af4b08dc6e057a394923402bcfc0a92f3d5e86888834f27e55e7ea36864d0caa2fc4bcf8df91b565c046e0579fa0ee2fc4148828f050a0a4c6ba8d011ad25c0611b970126994d866bc8df926c236aa076c4eb068e03b43b1868708a55e7644a8017072a4c641dc85ef06de0dc420f92daaf370cc406c882eab27341c3b58d089927324c0838b44925324a41b751ab86761d8a611caef1602126c58b4c178dea44d2340c6810871304601e91aa953708dcac944a19536128460b8c228943128424f8c10982f127460b5799878a00aabcbc485090202fa8d5c20123553ebe7d781331dfe1b3477c5795825204947ab57938a1213ec7af579187a60dd2169c32d05a520b6178882c9a335e4468c8b0caf235e44544859b15155e462cf85a1161117362ae85cc96371ddc3b68b1aaf1f16642c98bac91e323c4a8d48bd917a334abc6c3db0c295e2e1dd83c509815e261f79080af0f04d4049578585e25dfa7d7cfaf0d9a3ec2bc1c3b5076e13ca7d6cfad0a512c7630f85290a0a024a583c77116392c165818b050ed62c1ab14c05f07f658a2bc0c8a10aed5dfe3bb861eabb3248c4978457124946ae0cb81c89ddf46ac77781332bb13bbe8d58eeeaefb) (ReplayFast.packedGroup 6 0xb563b5876d18a50ad66c892331acd09961328261039a2fb45f7802d0ed602246c842ad85220a14057820e84a3126c70241458b6a1a0a075c07d042d00ee0a2808f1c4e03ac0f7823f07e23f4c12980010092015440f8d451bf2379401d80891af109160248fd2828b0a440758285011e01d42f986630b7e171c0a2820f0cf61a3c9a984f4828b19ec34788fb087254ea075c08f01d601d42f98663028a091403a83e5080e29246e84245a89221bc6f28817048902961f185d7116221a431288bb104a442c11f906f2262029412a958b06525b9c26995ab0dce20d2122c291051e0a141499013015222fc6b491231a0105ee1f185d70c4a442c11f906f2262029412a958b0dc20ca4b7384d32b5620d20b7c03d2c1d051604780eb028a35941f180752f4e51220a2ce031c710426292889f1126152a075c0eb021235140ff81f3028a3872090c34f04a9042604780eb0212389c9bd8121028b404c6d5412197e2175c1f8823f033e00e40549361007635e451e8dc08213198c8c78e1c81d7051404786890cf6098409080750be6198c2cc80eb02120b94122819f04a208cc0a48743109205bc48287a30f4a05ec1378b8516fa119c4fb416f90922c940b78ba284a3098c1308b51169e0b9c1778b53164a05ba122c2ad024601d42eb8245056a09448098d6884a30b942f986890cf605243a1884904a2207c8ea92ab0bee36c4127c53d2bfd091603a808b0fb247d48fe85f9049e095a084c24502120ab415ac2392026368a156d0131b6d042612282ad06b6051c08480750be6098c130819f05aa0ad46c742d58472067c0a380750be6098c1308d6d056b08bc01a831924250ab66f882391b750916156824520263692122c2ad0ed20a44147835b048a098c1308b65169a2d8c5b082a5062a0d4c5b9884f0d3e20ac13842ad80ea17cc148828f033e0ab40a38245045e2d32156d1471be235c41f196f9008e3f4a084c21d00e903ae2cc8075011e0424075821d8bba175c6e8410984c60984275916f0f4605bc08482ef05e22a02084c26304c22ddc17c8a8281d716643b4826304c204240758b8b16ee2a0c3ca87a30f3e1e945cb8b93172a2e343708699278e127cadc40eb8212166403a8769011e0ad424c8333043a0ab4195832d065e094440f91d50fee205c2fc80eb17421e545f140eb8dca4f1c4bb88d92666225c16a80eb20fd0cce3b486ff0f3e1e1c3cb85f912762e945d088b128c64f1cae288f0855b042404782b50932166403a85f30ed2098c130821d092a0aac9e3897711ae2364414833316a62e8c18d82ac86671da4047835b0f2a37c41998be5055a2d7a199cf910666448c92b8250892b1da40478ba1129a12545f0835b0f2a239c3728df117c623cc19991d10e9a0944b2b881c843b1da43d1878d0f422e945ce8497043a239a24cc5990ed2210442288db11de4f1c24b849597421e7c24a44978ed21e8c3d08b25173a141c83f44958ed22e845478be10f4a41fc24f8bcc856b1da41308b7915020d6c3ca87a30f3e1e946f88b89170a2e1c5be84970dd20cbc34a849f05a252e438a41098ed2023c1318261069604245bb8323092a2e1c18d86e51be2125c168883f11ea21341a982b5170a1e343d08b8916fa1404a8e449785220a3c1308239048a2d8224ac3230ed21e743c3879716fa2e245c282b106a6212c10ec8f30a02546a084c34b0b3201d43b482a5043a0c8c1a9884f1096213441588db107a23cc44b93c702121bfc3c387970bf225345f188b128c65714a8d410980ea1da40478291051e0a14149826304c20c6c6f883e3092a378c83f95bd129e2a446ca8109288112562f984950dca0ab48e8812914f912564a78a9117c251043d08497179d0ab634f8271033e08b210ec34b0b32023c148828f050a0a4c131826116a22a0c10e8b95063612546f88de307c60ab224ac34b04c6166410e8b95054a01d42f987690a3e2e3424a878d172e1404a8e91cf28b9125628f826304c20c6c3b48689051e2e4c3d589770ece067c8f483d904650ab61318939093e1264a08421d854a1da43c387970d3904860a28769011e098c1308e27043a2fc433185d70b320ab41a58121092a13ac04994dd0636383c3c387970bf222c42d882a50c461a765cb8b9323365172311c2a506460d4c427884b11b623cc9e3894d17c6263ca8d45b184c6098449b8b77170a2e244c782b128ba473ca8d44eb84c6098427582e92e0d13ae131826115020b9c541449597e21a2433d812309d6024c424874302921252275c123028e12569078d7882430ab41a5814504c6098437f824f01260c6c090867b0d1e53740a389891c1e35e42198d6f176e146470b4121855a023c10e866317e21254090449b80aa0fac11f8fd282431a24147808f028a13e41a586ff0f561d9c1318261049e024c18d867b0d1e262412780930696098c13086ff063613e43d5812304ce2ed427184eb0242366405a94dd028e383c6bc849b006a4c0c5de87d508ce1fb224ac08f1c4e05143c685b10d3a0d2c13182610dfe093c049831b0bae53740a38e0f1af2125424d930312822ee45df87d10c4620ca34ec34b04c6098437f824f01260c6c33d868f13110ab6047821d0cc60514156869d0b861e8c5cc469d8b322584049808f1c4e1da433d868f04c609841ad8b79171624ec5d086e5278e)) (q (ReplayFast.packedGroup 6 0x5a44b2e8e77077a0f141e184830c0219743288e7f1fae1d7c73e85032aad18061e6944f0c0218525c4c3cd169a049409180af1a4e5ae46948e7b0e72196cb4883c30a9a18525c3c6cd2de12dfebc48f7a96f31bfc8f44b75846e451a5b8d2c12bdd2db636386c5071111b6366850308d92dae9ac87cc96cb1bfcb0f4b638cb60fcc1cc944e96bf476cb1e458187a2120424192db06da10dc1de83c32582160429d802307192d4e6868d0f0ef232c25a6c0f92a092c969608435250e51aa542d3db2ae529f623f8511143e12fa4d3c2bb0586072a1d3c4730e0e0e9a4c7d7b304a509e613c82bd05762d4a4c4d473247d25de14a8287042d025e1ec809689cb1394a914971865a47440ae8805108518ae3a492d50c560ec42b784d708760e3a4b0c3cb06d9253e171831a929b179c1e786512e69250634d86e30a4e19c249dc47f2b9924e6245811a920b10b44d348f58bae4ff2478c4fd1f1123be3a3864691b3016c1ce8080912f502ca58486b83e655d2426d41d26c92126bce92f09037206ca244845884a138c248483d807e0f4447d874506de108c96d4835ab064f4a3f9c6e505a51f4e1fa841107911e968ad8cc6877f12243a983bf09e50446975815708fa02d408887de835b49d40d647a387ea121c1e447a18fe64e523cec1ff2ae91e4e62395c719bd1d9e1e791328e9b1f44a254705981a4adc5d746e980be16341c646e78ca2191a370c2392abd1b5e239906505ee128a355c6af0d3b108421c44d189a21032347c04929622614898465f88e64cd438384ff0c4b50ac45b4623847e22c445d91f5014a21a4412887520de09543ba95308b670e8c9a945b18262478a27ac5dd255512c625b84b1097a3e62259c437096513aea8f80170715126e1e5839f06e11266b7f8088892f0ff43279282892b0b1436b43a186764ab2165c6a905950e6e24484ec86670c4c8c443298d564dfa160c6ab058209f2077c0ef29950c6620f93ec83bf077c87642d5a72a0f642b49277283a12f44bd428f885a400a132c5d707e221aa128c26f18fd093e23c9492843b15bcb2641d382fe32da0b7c0b52ca9051602487d281571a3c33d8438813f1f1c967408f879a551a03bc1d32465018696a95e92d2d00ee148828f011e092c01d867b050a0a4c04f824f0b3201dc03080ab05aa3922055c061011e00ec04f824f043a0e6c03b859905220a3c125867b050a4eec702865d0dae0e840a24061811e00ec030809f049e08741cd807702de02ac13288b1117621a4ba5925d2ea200040448d7482df0a44147824b04a205bc29e80ab1b1e500c6e842518be61664346867b0ada36dc0fa854316d5087610e809f049e1664148828f011e092c01d867b050a0a4c18c81ff009206e4724865d0dae01dc1284319843a027c127859905220a3c047824b007619ec1428d651abe08fc16ac65d0dae094620b8144843b093c2cc8061011e08741288d651b3a348c15ac5d70bee22c445d910b24ba44c4000808884a307fc02481b91b1e01dc8ff421d849e023c0308291051e092c10e95ff008214f403b96a92df2088c02382511aca34cc69c83f127e24c54458881d2cbe17f2128c1ff1c7908762cc808f2f3e08742a18db729c206e210ec08f0be6166433d868d0ada5e7c03b8b6a813f00ec04786830b52334401d808f0d06196c32f85a90b66027c6b28d671abe08fc15a90f51a45027e1478689011e00ec341865f0ec2196c0308291050a0a4c18c8e491c9e09446c792330fa2442c3ec91f500ee0874972809f26420fbc0a882d484a31a0c2d485b321e9093e030803b011e0a44147828505260944127865f0cba3914b498e43047e0fc494f80491fa61f7c3f2979f1bca47548fe82552466360caff80410a7a372cb5485fd262a088c1758dea849f00ec20b824e8633012411f81b9063209540f98328856b175c83c82b486534a7c3ef87e51bca47544629233065202b46b443298652175c83783331b221c14aff43338ede587a194ce4d1b120d3c02088d504465aa2127c28f0d12023c3b082510522092c01d82850526093c72296931c8e08fc94f87e523fa095420c8c4a856b34b401b921328961f648fe88c5055b09543b7906e849f00ec32d828f011e0184148824b00ee093c6b28d671abe34cc131826127e222c440e969704aa35341a5834f1a72052cb2c831a849f196c1478689011e1d8418c825504a60d2c0f982ad253e1f7c6f291d5083230fc7268db9041a093c15a42ad84aa0d2c1478689011e1d841568e4e8633012414786890ec20a441428293103e20748ea910b253e027c0518e491c9e05441d583ef26420b5672095771c750ab620c8c3e84cb37241064251815e00ea0a2cc4517d23124304859b18850186030808f050a0a4410b8211051e092c0a281bb011e099c03b895100de06c20a2c03b00c20a141488cd1042d018604781ef00761a2433d8291051e0a1414985bf0b8a197c32d8761055a082c0308e491c9e35940a2835f0e7a37c41a78709083232f49018cba828b05141288d8e828b010411195e680c3023c01d81450b8e01841f9838d008e07bc0dc425180ee450c91941b9847e0fc47e9406183de00ec32d808f0b7e171432f82ad0416094420c85d705220a3c125829300c21a243b0807703de094c40f8de523aa17e4056826503720ad416a89712411) (q (ReplayFast.packedGroup 6 0x2da24f6c6f30dea23324f3c651015a08c22d0c33b0f2a45ac184919d05061bd437985a1119b18dc4fd83c88b430cec3ca83090f2245ac0bf8187030605d41af919d14d20a2414186850dea1bcc2cb8c8f0dd658b426587d30496279c46685a10c3e340c04949e79666286c5c045a1919a187c2d08a4f0eee29822d0c46716862f246278c9915fd165e318945b0b2e0fe41e487d30a97183c332428386761e54184916b02fe060c0ba8a69030e1e441a58763068a1d8426594750c6227ec1418c8f0b4214f4304918d23d2152c4f38a5f18f5279e4f389ed05e20bbc56149ed8c3e235438387771f162d0c0838afe93cf2c4c5a48c5919322982466c2ed05de2c4a2a5cbc917022f644fe89ec85070cec3ca830922d605fc8ce818302ea29a41a2876113f61d8c1af82a3030e1e44141854b0c1246342de8c8b18be201451389d11053295c517480588ce321a2b0cb3b1672119c4f3454b8a9615845958a6f0186279a2b0c1d70d7a18842b08c9718d228b461e88cd04b2036440245618ac2318c2338a128ac3075c35e862104b2158406c8467191a30e4466880586624d2a2b0c1d70d7a18845148a0d119a0cc48f788a509c620e406f8a248a9727e45c6846717250a0e19d8795061245ac0bf919d030605d453483450ec227ec310876328ea132c1af82a3030e1e441a5882913ee1584306860923de138c0eb854b065a096c35e8a19149a0364141880502ba041c57a845d15f915861a5879506760c243c8916b02fe061c0c1835f05460d143b08763099646740ba8a6928ea188441489f713f600ec118822d015a490433495330aa247bc0cf81d7065a096c35e84cb0d86138c60b854b0d26158450c8a4d01b220bc413827101862b42526ca5d13ae293452d8a578eee0be430f4a1994320cb412d86bd01b20a0c402815d020e280655e845d157d152e0eb86bd119a2294a9c80d901be152c50b49fb812a183c118454b919a227c44985250b3a068c351854a93ef27dc4fd8a010b36295c4e58467150d295e17681070c3e3e3c12b864d0caa207c8fe88d50126475443a840d080e1ddcb3e49f7950227dc5c28a5716c127ee4fe89fb14032a3c0618a0093f727b454389fb16d2295e0ed914e93fb0bb41778a91231a2a224f6c61f0eee095c40f91d50bfa2354306860917a920a64148b23163e119c4f04829905227f44f689f1018629e24f6c9ed14e6030c4f549ed93da29d48c68a7b29465dfa4f6c2ed0c3e1ddc23389ed231a27ca4fecb35165e2cc4536918d2f0a2cda414c8cd113e20a44fe89e5166a119c59749fd8d46068c13882ed14e629e423389c88b431d84318876328ea132c1a28c8f0b422d1c4f78467168516862d08bc917b2119c4fe45a1943616846898a5718aa326458445a18b42297e58880c314bd16862d08c35149e276417681070c3e3e3c2868655012530d661a846715fd30d68a781d508ce313a50dcc3518f62b0c50d8c9983aa453a647ca2b1932119c647430985760c241af4cbb8c8207a43234cb187a615a430c4c53806e53ba625c537005531262f3864d0c81311694f823f07e24eca621c34f2c65001611b90810bba00140009338987f2dd482647ff88fa1ffa612c50b2c924cd25f7c2250c2d2f962eb921297c30894b694bbf890651cc2634bbd87ca47925c5c5012eb9100e1f0840297133414683877919552de65a681250c0211b4b5c8b89024639cc01a8b792b125ed473b4b799ce639ecad983e124560f445bc8e768e6f147cada446d8c0241dc09281310126366c6cc8b89024611b47d5851f172a1cda5bfd0050cb22e2a39bd4df06b61cc428f8737200a120c5bf8bbd0f561aa4ad686db06360a1c1714bbda00a120cac494df06b61cc428f944526a2062418d8c07044a0afa5bfc64f17791cde1ad87310a3e3e9c39b8bbf0f561d547d1803516fd2efea6f835b0a3e1aa45e086db031247ac1e8893a977b147c3d89677248a1aa45dbc18923d61b6a39bc35b0e62147c33187b10f5a59dcad6818906360d1c8cf446d8c0241dc09281310126366c6cc8b89006a048c3b4846d08fe144cac48fa701121f648fa8bb71f4a19a436683d1007e47a42608b9b0dfe1cdc21a89bd2c3e553c7d44bb78a26366c6cc8b9488db180483b8125171200d47d1846d1f4a0f449bd952b1f4e14f45db93fb1f512edea368f9707ce42047bd446d8c0241dc0928fa30a061da4098809317121664366803f173611b439c86691a0a30b425a831119da032463e446d971241dc092860102463e8c1e88bb708da3e5c5d28bb9830e13125dbcb890b3241dc0928601024604c40498fa30d9a2edc2368f96976f1da401f8b9b07a20e5c02d8ba5098a2edc0c28080976f4de43b495b106420c6c0dd89c7130e309478593830ccd11b622092f310b621f436696f1018a11b25d2c3d1237210d421b937900b60e5c01f83bd078a120c5b693230a661a425d1c6310f552e861f0850523c92e6e8a48fd72a052e663988b9786b649125cac3d1007e0e8ca95836f0a9e157c21a92c12af213125c5c54d28452e2609281330c0241dc7d04601969a04940998601015e39d2300c601024a2d3409180af079a00d45c591e91cee0fbc5c44b8fa216175c419800d22612e2e37f922b171342047364601815e2e24092851d169a048c69396b91cf234a473d87392b12) (ReplayFast.packedGroup 6 0x254317863104b60aa42298549016219443e989631236158449545498c5e18e4318825b015e4e342f9860f23de24c44b1891b12561b942a488e70e3214243894453855218e431886210b320acc2338b11156629e435e81db13fa229423188c315e21acc58642b38caa025435485bb0b8654ec05842758c5e18e4318862114da273c55189211586076c3e991ef0d7a183c9c6859903be27f423388a5158e230c2dd8ac083bf0adc1598ac72bb62a020cbc33b0f2a0c2406e82e5061a0c3c125817509d2025431c86310c420a0c0c38183032e46ac36f81df04ea47bc20886690b32114c53689cf15462b0c2bd82b705662b1c8e68a808af71af40ed89fd114a230c5608467202e2b1a229c7950cd218c40c180dd061a114c4ec84671622170c572445381ba0c3418785970f2a19a48d586870c7218840ba824b03060b9490a845289871af412d89df139a27244ee94590656076c15595f488a7166412d84c3139a272419581db08a60aac15389dd239a272a229c6bd04e2209c44e882f0af6035c06f837708a6274a261c599055209c4413889d08ce130c0ed8549118629e480b8a7489872acc2e18aa684eb05d4125825b06761e540c180dd061e0c341728309069623fc4908963123624ac11782a90b2e067c2a493a083bf18c43ca85f30c12183c32691ef092a2484498892b125e468413a859b2d55065e0ba84e9012a18dc3178631030e1b0c01d875b09de065c20f869103be18243079737004e47ba0efc1df045d0256041809523dd077e01d93092c45065e0ba818709d218dc277875b0c5e18e4318828306761e5418480dd05fe0c34187811d06b2060c361803b2e4e130c33785c723de02543518691088e0a841178045032e077c9d746a38aa208ba337d38d0fa6171e47f84631245130e26186310f2a1824307864d23de125413a892b134224bc8d0859b21ad13a619d879501ba0c340c1962d0ec21bcc27488ff0fa6199433382290b7b4dec05845978d461a7c34c8b0f202e2c62274c33b0f2a1d8437986752c5a0a0c06e830d061e0d640c384e908c60a8c49144e98fa6199430783c909d20b16233845d12662bea141c33b0f2a0c2406e830d061e092c0ba8359030e060c14189d514e62afc8ca82a9018e0b1457645618a92152e41395e0858b2ab449394d316061ae4151876119aa1884318860f15fe076c4fe88a515c651c42de8afc85475b248ad4283858a092c14181070f2a037417282ff061a0c3c0ba811d030e060c52a86e50fe6210c400856116f2025409c82a30a9515864888795067647bc66a962d0de6132c1e4897109d2037c522454b812a183c77d42c58f2a0cec18480dd05ca0c34187824b030e05d417f811d050603640838b79018631e44ba86e50fe625c442184cb100246acb1681390de618dc8f79389012a3bec151c7071dfd0a0e19d8795061205d40c3818313d6030c59741d583aa2a2a125c17501ba0c3417f833b0f2a0c2414182a3058a092c63445498d7a1582162c2a306761e5406e82ff0612061c16286a90a92318c2318c608a93037418682ff018e030c56642c58f2a0b1449942a381ba0bfc0c18283145a1b74510428386761e540c180dd061e0c3417f82e506120a0c1a287610c4218c40c38597142627445178a0d1456289c155877703b628842a589f90546167c2a4459785ca0adc2cb854b1009165e35c859716ee2cac55b8c6b1866319463180d90d2a0754198859f05461ddc33785a191c21b422cbc6b904b2030c56b8ad314de2b3c5418aa51432167c3bb979b11ae4f1a2b0c1db2f35152633693c711be15da141c0dd05fe0cec3ca830905060aac15b8a128507061c14142a388ce0a8c515428381ba0bfc186830f0ac20cec3ca830905061524643854b80fa171ca7e8225232d1526172854b0a921b7c2338a13145e1a643bb849f08c21c5451188ed11b64f1c2cd8a2106ce28a22b0c97908ce2422141c0dd061e0c3417f833b0f2a0c2414188290a971bcc37a86850a92119c5158a2f0c62516c2cb8777093e1f4c0f48665141a562481e42838dbe0374187830d05fe0b9419d879506120a0c151854988ce2742151c46713f2284c517859f0d321ddc24f95b90da10a0e06e830d05fe0cec3ca83091051037619d879506120d7c3c8916b02fe061c0c1817505120a8c53482830dd6168406e85490ac2152c414cc63159e030c513454b8d7a152c55b8ad713a22a0c12c86990eee075c2cf86d111ae5e6cbba8aa48a97119c4148a128a9331a4516824b81862b5206ec5a105061bcc37a833b0f2a0c248b5817f233a060c0ba8a6906be0a8c0c3879101ba092c466962c84971bd437586f30dbe132c3ad87d30d7a047433286670be618243078599098a092c5478a79161a2b1c4ee81d70346149435189fd11361522125c54b04962d146498a5301b225c22a5c2f105da3202125ca1b020e2cd406189f081bb168419d879522d60c248ce835f05120a0c37a86f30dd61b7c0bf818302ea061c4f6962d01ba10442a540dd899629a408e84c50792103c274824b13ee27ec512861f01ba27ac3bb89f281bb024c08389711f26286c06e9730944b0bc41768a1c9437187c049850b1f1527ee4e9845b13a927de4fb846713f528660eb81db14fd27f606c953893f7117c57949f793ee453c233845f168127de0eb81db08ce)))) (q (q (ReplayFast.packedGroup 6 0x39e409f81632cce4e648f484f10dee0d0412487312612420c757815f1bca314a10ac435086e0f44ace96e106e223ec00d966d2e8e08542b0854b169a3b2473c8ebd16f20f7c02a97228af70a4c14281028ac30f441b88019175a5e3c36285950d1a553a2a5c3d106e2006487a88fb1b0636147318f471e76553c02796db1ec5152604284852ddd149633c96c687370e6c0b291be89ff11e40948de689d304f4261c16328e912762f383f70dcd125628596b488ab060c51f44539976460c32044118f361252207cc2d18621dc460f43e9950a0f4c1b84345a2ba4d3c0e5432d862a09d2195d77b19a50c3602d81eb0b250c261f7847326390b1e1d1883c858b06e411f800122890ace35392db0db50aa61ca9318854f4754441850b0e0e5a1c99042719056236c368854304e10a0e1f492fa8503149445088650502230a13bc6eb0d4a1e1439e4275897a0272111c223235d092e052961e83db1bc43a141df940a118c2338c1483ab1aec35c8be283a31e1c124419787460e5c2c941398cd61f04138410ba90e1c3499441078bba263a06dc51f0cd1035e2118421067d01ce16380e100e6040a064c1b704ed026623f84c4812b4b1c0454015867603741ac80950f2a0e84271817509960c3418783b723d2122c0c3824b03060b94184813901b602a400a809901ae041c4f589f3093e07b4bca877713e20324a6989e8820f041c0f6810b148a127c525410b820e07b406f82b30dca29545bc85091dfd035e50b89e501be114a04cc0c301322de406b810703da3bfc2858ef281af11745964099965e31e408380d90a9100563ca80950dea0d141d084e3030e060c06e830d03a20cec3ca80950dea1d8431883a109c6061c0c180dd061a005457f89d908ba2bda00ac24b065603741868795012a0e84271833b0dea1d84318849d06b2061c0ba825b03060c3c172830903b6035c0ef89d513be273c48089d30d3e037c0cb882f0f72209c41f827128b211540c7803901325724085960d0029065e19d8795030603741868309139e0aac0ea819683bf280406381df15e62bb422f94d31605077e22e8467058a2bac3548afa81b704e401d86c3067603741ac8095077a1e541d084e30dea1d8431882830c4205d41a2830d061e0edc8f4848b08e20f0c0c3824b03060b94184834b016208a4111938d04ea103c06d823703a1075615582a713ba17144e541d1955a273422e8aaa81b7127412d80db065a075455189cd156a2abc15480d928b2210440381d1041e28620eac0db093a16640ea89df139e27644e9945903b6037c42084c3114216ec46189d683ab16640ea8ac303be104224ec6bd0d7e2bda0eac2a901b20cb42cc825b08222c4c57f846728b22c4442085c503aa201a208c0d9065a096c0ed89fd0f72229441f85770cda0b4206dc25b14e2272453b8a6d14d629ec35f80db0552076c19595f522e5103e083840f082204a4814441182524c3c859440f820e20d41f28a9b02524072141d1c5072109d613a82831ce23dbc7bc81f305a701241f2956c85070a0c736905d1ed90a0e14197031ee90a0e1ef82831cf6013c0f9956c85070f7c1b093d12b2109d67b88fa71f2e5c047bd413986761e5404a86f50ec20e8427181870306105c32a8138832f45444ee4139a2a228d206bca7314e211744e44095a32a1e5406e833b06120c341878175012a065c0c180d70162104420782752d2204e448142759bda335204ac229015a02543324139832e092c08380d705060cec3ca80dd05ca0bfc186830f02ea04741ac8187030607b424e849f04ea04e416986df05660364a698a4285a71d8c3b0862f0c6e13bc058973f135e1f4a09cc79502ea037418682ff023a0a0c0cb824b020e07b424f833b03060c3c184813914ce030c64041398506065c0ba80dd061a0bfc08e824b020e07b424f80d7030e0cec3ca8183061e0b941848467143a0b4c09c86750ec2195405842d3820e3eba13ac4ff05a6180477f40d7832e0a0c3ca80dd05fe0c34187824b02ea04740c38183015e02a406b953d0cd218c430784c523de454449a810703da127c16989bb12de076c13a42d389fe13f47d54275820e07b424f89c3229e24620f6cb791de9035e05480dd015e065c141824b02ea061c0c180d682731664155869908ce04e44f9849f0eee20b4adb86d08273166423386c30076041c06481390fe60b4c52186df0ec61d8431b864d0d46445c27741399082210c46d8801278e2de4284813881af0cec3ca830905ca0c3c1ac80d7061a0d64187833b0f2a4dec361803b0fba199431b86a304ea0a840f6822e84eb09d43ad90d10546597213ac6c30ec65abc34840d78b321b0c33c86930cea1d8c3b084cb0c4218c431b864d28da13bcaf5925501ae09d4274854b08ce114e4f284531439152e6408453166913a601d95db0b86527213ac0c309d2152c195827503b60aac1538561020e0acc0ae866d2f02200a2b0c9f12bb627822a5c9e308a628422a4c6e512e113a653089ef08a71b94159c10712e109d6195825b0d7a076c417854a832f0a0c19d879506120374172830d061e092c0ba818704b6060c1a584e90c6218e43178637012a065c33c86930cea1d8c277827508a623fc4ef89cd13b21f4c8f7832b0d7a076c058860f271a1664159946d13ba4954155877701ae1682229c6390d26) (q (ReplayFast.packedGroup 6 0x442c9a68ea093d304bc4f44a2d945a3fda537c9b31d3929b675289b31bc23a72535d1d5266a4c941534a678e225a1c9554a61946e3a6a0e0c3fd0381122624483c894bf3a8c4fb8ed68357013c1ef8a5f1f9606ac7fc4a5fa252476c438910f23f640ea52ed1fb10da442c52e46dda6f608c436e4a5da69a3c72199d15b0665296e9a68f2094af3d647ad937b1cc129567b38e6726f63d8a521ca432699294e2f393628c073f2448f8fc48bff180c9ee85ff198d293e0c78c428bff156c2ff941d149b0a3414e820f2851292eab3928a948b1034437881722463c7a521c2372f621f7a4f5c2430c8506ae4f59540801f003c0d54a318d7a1afc1bc4a2f87fa52dc9124a2da21e40e2512c817144928ae11c93ca8bc7178c41b4a2980364f9a2bfc57f2e6d27460af8ed326ee41b481b80332252063c4e887c6944f44d41e44a25a2463a6a426c36710990a0e02a828291d3054411a88e89447141cbae4a21ac0649b487d4a1f80fa303a50ec0552ad9286e5188cb308be119465491bf19490a0e12085df050517ee2ee85fa943314dc3254a1799ce43fa509c23713b128461ec8143017a3f3a506c4370abe331a502c8d30a8658e2500d071116127f6b0d84c893f71ae426049f9acde4d324ecc2cf08fa055c79387df0fee205c4ec8114875f141cb97401380260ebc8e481a893ef27ac9a649f390de27c644184fe93df2fd403e8b4e93db21bc436881722164494005913093d7442c43691fa93d3141c93191fa93c3179c4f049e58e16142c91a94f293c7234c437886d110612a482a84a693c3193c3b049df981a024457349dd8c4658824ecc00f0435263e2a181f5131d275e09a84a493ab1bec17043b3875a0eca4e9c7eb10164c9a4e8c80b2c49206e40d91228cb319649b245fb8bf65bd24e7c71f067e10d401492870d224b6c97341db8066013c1b0886d04be21b40ed88550d7a4b32295c6c52d1507de093811083b700cc02783df06c221bc4368871221621548ed911127a64b34a3b806903b60cc406f81f7100e20e440188a50aee14ac41b948508f205724e6c3a529a90cee19d878b28a5272e24084350855272623f943493870d3c12b49bb826e447a4d0c2412206448a4c7c5fd034e0bd412b497b8cf212424bcd243069e48ba4bac199039925c6ab08f4492df558472e425f84ba097c3d9427d8d6e09f24b1c3112bad24ee04685290faa09bc4068585a52e161249ad32b23e524ce59e8b21049a2ca2498c085091e4f3a495c6b3222d248e7c483a9291912de216953a857b328c64f845b193907ae25b84b5064103562eb8c44819f035400180ce837b0af40de95a083cb07940f5802a92434ab46f6876281b72ea406d8bae90f7150c43d88d292370f7ca804903a932460cb5d4901806a2de404648ed89f6110426b48e786c211cc96e48e18266398a46fcee503ea3a4246dcba30f610e261f983cb07260e2cba4838886070c0c4e248d7983a306c2ce8b56919b247442b489da3b644a244dc35b0f61219605a8f2e9087175c31185f690830f7c87794d8907f04ec08d483d82ae4cfa417d10f205520b623c931c8da30a3414c835e8d2b5cbc80642b18d2a0ac49df86d0905705e40404323851a5692168c32323820b42414c6c10d861ea2372c28b0536085a168c6e506460bac168482794d21ea2406c03921f9044e0978112900b0f0ca1f41d185e6074239bc14b0e6d2006288893a85ab5bcc16a47f387b625ea3e9c05b19ad1f061fa974c8f73158ca8b479b87ee5baa3cac3cd25611e461e9942688231a9420844e5884a1392374c3fb0dd11e1e19d964081832034060476187d63caa38cc3b91fe9044e89f81128e2b00d4b404713806a599237bc20b2cc11b9e1dc8eb08dbb0e8c6ed46bb87a23f7a35cc511143d1ab6360961885fb0cdc15d82fd06bd1a8e145835e8b87170c7eb427d857a09f2349c3392d591a360c180808cdf0ce4121466dae1a1032124c347049119ae14491528c7308dc82f462f87d60012307d34b0aed180601791708b8f1b1414c829d0d8648622e2ca371e45168600781a48b2f07cc9964595a99a162e11b8f228ac307fc34741c189125dca0d9c1b3038200aa298c05b2d6511ae1208f1886835c0478c42c7a77a11aa159c03f076e121c8f98def06dd099e77981291e85085656581d185ce0bd456b4101830a099c07f8101007e0acc1da83f907fa47cc1b7856101d214f421b8423017e04fc0b1966723d2591c27886f722f21bfc8d68341058e1d8498493b50a5e07443b480792d76057c05480af042a36047a38f6304963d8210ac2152c26512a10ac0af00c6428c10a90c08567099c01280ff007e0acc8f9836f0ac210dc211847f28d602fc9128531027e2dc2159c3b70566059cbc184ef06825c9c0bc947485670f4c91383b704ce0084080803f015e44242ca817902e2060c27780e92e4e109c1c686e90b0e51d42c586630dee45e43b082b306e6567435787b085670acc35687b08b2b05c4bc14561807e47cc1b786b30a97108c21c446d87723f1a10ac215086a10dcace94610a2611fc2a5856107fa13bca3f816b08da2b822b0c4352b3a1584236959d0a2605e45704561810e0f442898943027e058cb3391e92c8e13c437b834104921cc498493b50466302c604845b181d152e1ef83d10a2615ec6ad80551d1a) (ReplayFast.packedGroup 6 0x6ac0c680d108020ddc05484850286010ca3c91af272a5bb41ec80830bfe0f2412f83fe81bf03440d5818d02864e54242900501520f6489685f300aa020c1ef89b32ae23a7430195492089036e28889fa81a302a406885470356063406d840101a201541bb88d310de246c8ea856f0286010404b859927ba06ec06f40db8a5a03442cc840106ee06ac9ee818d028612141d29487265219fc05c91bf086e084cb7683d9010652ec06d8705174e13e433191ef0cd213144e68bb30e62133413f88d516f63ff2296c0d10b32084c02a81ab031a10041bb88d310de246c8ea856f01bf16640a1848507b24f7429e83a50bfa521c37f84c50a3e3f5c33496ba81a306ac0c6814306ee0344a4d825f01be01542968ea11dba183c9a6452daac252b411b904081bf0ddc0d5818d0286526c12f819f01bd097eba3851302c651d4074907481ef1c7c26240df80aa06ac0c68143090a0f7c1b08a3728ae101c11e823b10de21b4438910b10aa476c05084c929ea054406f811b016629bc35e803125ee097c3da80f70a5a4942068c1ab031a050c8d789d1112601542cb81ab031a050c1ec837700622684ba3851323d241ac0b19475016603a4278842d060e1e1c46a954301e64bdca7187c7047e1fac804826f01a1268602a89b31ffa43844d09040912727441bb808303560f640c6889313663ff476e910f2081274e98b912893a3274451b805507be5db4203887123b64b3c75149d1835606340a1848500860f6404183770c42224c02a83df06c228dca2b8407047a08ec437887510da21dc3f5880b23fa442c42a80a1099253d40a880df023602cc0f889b31f89224eba3944d0a26058c07491f0835702a40d547bfa69a076e11b93f283571efc4e981db035604ec9ca8ed5272a367c81c47bf815228dc0ed8a8a8a8f55942a341db8152076a350c47309fa48d4a5f41db831a04ec0d5939503b637a453841db8356088c51b81db04bb37a474a41ab835628dc12e956501521a840548a768d43010c1ea8a3700aa246c2ba94050d7e234c43a91fd10de202c8ea9457106a0cc406f886d06c229ac74081f50a86263c12b8039034e0a941a9825f2229097683981ab00aa28dcbb6825d01523a8a12ec0a9035628dc74d80a900860f541ef840710da442c9e9815110aa13242b7886f146e29ac5368e9e83b70f7c203886f23aa278a0d5c1db04ba0154bb681aa84bb076c054825c8b2f5db4774425d80aa5db452f41db83b655940ed80a904ba52ec4fb8ea084bb02a402183d512d2234ca66886f046e1fac4058e811d363a540fa8a8083b709740ed8de9145909760c6813b235e02a40ed8ed51d4208b412e934d0166442c75a886d297e3b720edc18d027602a4021896901ae27440ed815e81af179c326804307aa156cb8783750d5e035c21c41a593fa0692201d25f20d509b62b986e0831b41cc4e9818d0152100c054859683e31af401c87b30f7e06442bb88a5107209b40f881a704ae14f41578375085a03422cbc3df080e21b442a910b00aa28dcbb693d329ea43fc53c8ea2880728dc736418d93a606342018da1015239ec03a80832ac252b47d9823f20d6497c7dc440393a605248d7818d015210041bb9395080616649ee86090b2e07fc52545979cd639b40fa89f68807274c0548149272a063404184030b2e367c7b6459793a6020c887912910d61f147c28855123e4bcc7bf44039cd639e473680551342100a0c6c9d3031a165cab280a90a8d165e2cc80a9029246bc200837727ba4adc02183d928f2184430491e90b2e07fc53a4597adfa02d474a8e9d024e285a0c6c9d3029202a40c693950a8e05249ca949b11aa049c05a8a170b2e08dc9a682cf0fbe1fdc40b821e8b2f05249ca80750106373c82094ad20d608fc92f904c8a8f5bf4750418d8152063405a825d02aa367c7e4425d86c23a3c7508039031e4d3402a93ee831b01d450e8d9f01060554ab094ad0c0645d20aac031016a0f7c89481f30b2e21ac3e387c5298e09740c8818d0fd6202c42a815502a6132435e8577113e2294449883904da03dc0d380d10d42151a50ed6fd016a010ca3c814901523a0474f8d371d2a28345bf812704de09fc7528a170a1a3a742898abe93a702a44e949f787be28724e9c9d3146e27dc545d0731d351eee3dd83b12a89274e4fb89d31cea367c7be49d393ee5bf4021903912d20f540218e9b016a404409389d31f86089c9c0840106ee0e943c88e032075274e0f989d322512a2601c836100aa290c1d887f88447051c1114a81807204d413785a104de4c9a4b4c14712d11ad635a8cc693a709bc4e987c693c704d438892ab0762278a4fbc0a913e227dc6f48e6c93e327c49444a7b807250624f9c9f3080d1fe609380b5031e0b3c3db87f92491179641c85e4942f015450b460fa37a251a134c86b07be00cca5981f327921f1c3e294c704ba06440c6880b221621540d3911128ee4b34134823d0d7e037c3074a7982a23a7421d92d0880717cc03a8d291cfa4d345bf891f221639fc73b886d080529de7e1940d1d3529d61d28bae94970e9438241db80aa292c0ed8a75221e26847724a75a09221ac74f4a4b80aa0f7c2858405149621b49aa8e9e83b7076c887934d1dce442c4f0886d297e3b6a0edc6211d3e412c0ed89e1297e40fa539c9e103821cfa538d1fb10da))) (q (ReplayFast.packedGroup 6 0x3b223c6c1cb0a6e2f5a355ccc70d565e323c0c135215d1d6e9be81f51d0d1d3ea39873e8e030a1414882172d511afe14a918323611af62f3822519611a66098932e8a2315a4288467f8786115a24ccde5102e1262338c563041649fc36e45b18a1a16c230dcb79265d178e099932e816f234c4378de5117e02da2caca371e41144639c8bee88f70f5c83443df844a5ac2141c75b11b9097e23d85e282bb0f5c3278a5281a300c4a6340b7816e26cc0ae828301a20f7c51b840710da442c42a825f27a512de97180452a06588ca0d42598ce2095c1a68838816f057402a828301a201d405b964b1eb60ff423f851306c643bc12c8f68816f02dc0ae425990da48e205bc05505060344b2584b710da48e405b8d9313c235fa05bc0b727020a0c06885950c9e096225bc28301a2442c42a93d3269a097ea7a815108764b4478d41f98a1a26a20aed073096e07e40688a371e320f7c51b828302ba0e8c153825e896f07e406884b71cbe4dec7a944b781a247ec436910b269a12dc72b41f981a21444141861b00aa034414183df146e101ca2b887510da08d4446910b10aa4f4ca7a84c902a210ec2b7867f0a0e26cc78d842f0e8e1d540fc8f228c370344b7e861b1e3d19fe0688a5c8c370f4c06883df2dfa50142208f1b225a27cc77645eb89fa5a222baca371e3115ce01887e123b63e1a288d6fd1e31122623c964285b304f416c811c850756141414405886a49da141c0d105050d4600d94fe866317ac24442798bd2588a05bc0d1016e4784b7e8f0082ab109422540b782aa503405b41c78d9e1b2c0e340b78ae602dc1e9815504f20f7c283840510da215426485750ade53d421f84430d7e10ec8859111046a4f4c198815110ea22343de886f23c203441b081f52dfa144489689e1085e1d1c7768d6b1e464fe436685a70f021dfc4a0835110711446b7e89b323c214422b9c15504f20f7c283840510da215488591e101a219fa141d6fd1e4109e605b91e102aa1664068840106ee09e472f83a50506399c4d98e61123e278400c8e6917361b344cb4283a3c2055406885730506395a13cc0b723c2034413c815503ea27dc78c425987ae1cb4529851f04b109e630d803f0bce0154b2591e102aa03440fa89f70d323c6c48f95891e2608ac791826f069e376413c89528d33278478d467faaba296a30dd1e102aa03449dd81f513ee3c8212cc5650aa60d9ca9240b7816e0962217c3fd09ee0f0c3254259a3c20344b7e8f1e83f31c1c9c340b782aa02dc469886d10aa13242b89405087e1afc02a9457106a0cc443a87bd0a8607e48fe886f101647541ef81f5184a263c2d38a0504ae069c365870106a60964982436390a627240a8843b2eaa4f4a0fcc1f90d9e169a05bc155016e47840aa80d103ea27dc78f40b783ea234c2a18a0510f621bc43a86bd0ae2475440591fd0f7a263c2fb81a70b4e0ec42ed82590d321b343e1843f085e02dc1b1460f87a61cb428f95e30f4e507c30d46038a3e59aa2ffc485067e12d400d83748b97147c1e8813f090a50f42628737139d15de9c88e6a8a8f121439b42d184de04c406742bd8a7a172a140c0b5142d09a62bb88c30bb217da0f8c2eb05a105568f0815483571c44b7d921082ab0af42a381ab2b0a05520aec0d11cad055606883df03e229547b3804f22520a043e284410886442c42a8f5d2a52562479880a327a60554134823b047a057446188a1100507c60688f6307a20f7c1b0905d080e399c437887510da21dc01f952b23aa1fac40591fd2216215429e84c929ea01544d980a30bfa110c7ae823b047a1bfc0f891e9016a04fc77e42bd8a8e06ac06882bd2b0a3d5215ec0d107be141c202886d10e2442c8ed9129057a23ac52a42bd87be141c202886d2216034415e88eb1ec50af61ef8507080a21c48ed912910da442c47582bc8b2f1adc21c42bd8a0e03441ef8e6707460a9c0688f6b1cce0f7c202886d10aa442c02a89b301464f4ca7a8f5d02a210ec28c84f11992302c3c68015146a0af403c824d175115fe8ea88830e224aac09a96fa8a8f06ac06895851e1d0a061ef9129013651da0d5c2810356151c0af83df28961f446f2910b10de4f4c9a68151136640fc429840b2095151e0d5815f050203441e885471ec226cc7ac912d2b123be47968a891e39151e06897011e3906ae8f081ab0502018c02a80d107a24dec01f83a32a560dbc2af84350a8e01d46c6964b0afe295a2a3c3d12a5626cc2a3457faa9e08bc4ac45478a8e11fc1fe85131081151e1ef80550a7a2d64288c0d11e350a0614085110a8e057ca2587d122164d3481b45478a220a040d5937b0a8e4e5c7fb454790e60f7c296c0051f85125e2f384968a2337cc140450b92e6512a266c0370a162ef21a0c22f18190a060d580d105023d44783937b06823d4a140c1ab01a20a0452e91fb10da442c9a684b781a24dec78f445780aa442c42a80a311d24f4a153c50b081221bc61282a7086314f425b428181a228dc78e83df080e21b442a84c90d7a53d443a888d10de475402a9457047a06ac310850725e610fc12f8707054e3094990843108ae176c140877f11ee1d3a12fc3df080e21b442a850729ea13242b7805528ae08d451b80d107463c8c329864319921e3c0c297588357100406880b0831b00a42bf40df8b3207fc46f40d181be) (q (ReplayFast.packedGroup 6 0x13661eb912d016e13647f4902b0efe4dec85c44d9890a0fac05b80a9027e40147828f4d0882140c78b818f269a290c11b87df0fc60ec440b889109b2086c0a882cd2ccd15ce2f383d7024a15cc34c8083289a02dc3c8887d9d8e20bc7f44791824a15cc34c80b70f223dcc0494791816e0a0c02a80b70f2243fc3f08859142621f23c8c0b70f223dea43ed36d1d311a6605b8f051cba443c78b4573824a02a402a83eb016e3c149bd8f4703ea55b478b428385063dc21efc22928750a0e5098fc0824b02dcb9286d7050604942b98485128604fc802829f07bd1546216855087bf02dc2f392770ad210b41ef80930aa21a64815455180aa02dc4a3885b10be21f43f3934d205a2e1c819429f890a067c1eb85e70c9a15442ae8615053e0f7c30dc7330e465a9419f4573850602dc30d902b27223dea092d7250dae0a0c9bd88c3024a121409f90050ae6229e0af803711a515ce05b92f310b6217c42a887d0fce15cc9a680931f8240cc23d88a7085a5bc2469c0b70c7240b2461c0b71fd242e43bf902a824b5c9436b828326f60f5c04381250a3e1cb4b96815d0c9e1e9c11594dd102b4cec39b45738fa24a6a0d0c0550ae5049602a80b706c220547f490b91f4642fc01b81f50d9a02d4092803f011a1f643e887d510221ef43d99297264e06842d34815ace61f44480435f9ee243fc7f44283ae4a1b5c1eb8087016e0ddc2f383fd289a3884ac4847f0a260064013922506be08ac2d992770ad24e04971807d1faa072c13d828b051246fc12192d10506054425b93d30ade37d21afce210bce0f5c807958922c2024ca2685132e5a255440a834f12ae05d40bf835f25a25e2c14591be914f02dc3bf86cd20652236a9a899690e704b495746f781de11422e6cb7925e90a7e362829f05321b046d686f70b991c2e0b388ce8daf077432680b701ae1b5c9bd8ec50e163f9c35e90290d32024a385c3eb009e00d405b8361205203060f99541136a03043f046d781ae223405b8133265e4dac74c40d783ba02dc06b8f430ff63f9c0548ec50d93443c81440d783ba223445386d701ae1c2c364805507d602dc1b095410fbe29ec05a8791a21e39ca385c3db0106077432685e707fa21cc1e446d783ba1fec041864d0bce1b5c385957281af077409d87910452035a060c0c100c9229e32685e7016e39744538ef3016a44147a283fd2caa1f6c3f448a7816e39741e9912d12e122369bd81dc8e171b5c243870a90e7156c66384210e151d3e05a80f92caa49d4946470b8ab65c3ca8c8cc68daf02dc74395611fd115ceb3790fe868723f4979427587a6179c6ec86190c3a193c3a741dd84ea02dc0ee90b1016e40a402185e71ee61dfc7f3856924ee089c65887f322b63764327873e84eb02dc0ee8343205202dc1e9805507d6550499787e110b2251c857912d16f1077605b82750dae07742b98377270202a41d246d7816e178c816457382be40b405b910f01523b22217c4fb0dad09d6217804304ea0f4c05b80a90eb615cc4b480930efe02dc74c88a10f8e3aa22b9c05507d602dc7e08e870ae65502217c34307a602dc2f18d6f086640ac4f0912d20663dec284880884eb179c93b842f044e32c43278fd70bce089c658864f008a37642b487f3272a020c93b83d300aa0fac111813b04ea29cca39863b0c661b2411b8fd308522faa364c0b71ef64414815442f816e0d0c3648093026e4cbc04587d90fa22234885885522224f4ca7a84c9046a054421d856f25e640ac4f0842f20661d1c38597528d934e041bb83a5068649dc2b483d3044a48ec7eb8c11016e1c340cb85e320661b3450f8c29185616745ae45a59016535a2cfc6cd19b601f45ed45398a12524a214c59f0b3a315a0f1c1e32f3110762488539085200aa0eec8730686077473183cf0ca20fdc2f380551d5a1f6c3a387c52516057c35e856924ee185435786eb0e7e27847ac86c925e507761a186510bce0fdc1e78ead0fb61d1c3e288f9083a185437585a513c21e1475687470d9213242b7864503ba2f5a364c3eb10b6217c44887e7269a3c6478d847311d9169637f865109c2234cba98e691d523c42270c6bd013a49da20ec3430ca20fdc2f387db114e3ab41bb85690426230c20e89e109c214843cd44e18aca14f432885e707ee0f3c1b3841509c21b2436d85a5051215bc43b44e1976a24fc22584250791107632883f70bce1afc270894d083913861e783f70bce1e6c49e84e0883b19442f383f7296a0f3c1b38369082a24fc49085e7150a10741e448e9862a598a0eec1dd10ed234e7838ea91cbd230e9be887b83ea3952270c4e1124121ce0578343868602dc7a38e5d03fe00c44394343816e3d1c05b8343012621ec78b48a18fd6202c5404893807e376413f89ee90f701541f595410fc2216405b87bf25e60d3c43d4343816e0d0c7828f170eff07d402a83eb2ad90d0e11280b707a648ec7a685e7007e37647a1805507d64e042b492770c3a304421c870d1e2e1bfc210841f032e142436695410fca1f8444688590efe4bcc3a38f4507fa13dc1a1864a90e752c443987c490f73d344f08f4483b7076caa04877a0fa1912439d10b269a3c5a420c4970eaa32ec3e1483581222a1a3dac48d0f6a331ca8c978c900751cc4bd873e8f870d0c12184f1052e46fa3dac085276e0f223add37d0eb6) (ReplayFast.packedGroup 6 0x8dcaa082550016086c17482eb0d41079e4a085f300ea079c034c06903a1079e02581a302bd078e11b8fc4834700c4aa5404b92823dcc02585f300ea25041ed808305b6035c2f395631d72350475381a307fa44b41e48e7108e204bc5428cc713ca1b5c76141a381ae0b6c4a085e71d76068c75e864d0ab65c3c66386ff085a06720d1c1f5297e21d48fe93491d2d06763bf94be83372a0c0488b50809725040cd804b05b60f6c89681d101064e0c23883fb0be601d42f385c713aa2a140ce969f1d5639d474d818f046e0b3c9a4925704350676663842d042606740d181f503ce25e432789e91cfd068e4f48e78833b067491691fa80bb193c02e419b85b625040d181d10426012c04183db27060fec4ea81e3033607d40f3864f0442200c2918b8d16ae2f3c178883483cf2d6c5c88091151a0bb417482f117062e7c5ee82bb12c5078e2948e6f268a3a541f281570f7d074604183db27060fec2f392ef0c9a079a0d1c04b1282020c1ed93830be601d416d848d00d214ec4aa864f0442084c0d1840d10ea47f40ce81352d3e4d2474d419da68a4d2474a406981060f6c9c1848d091e0fec2f3864d0b0652d429a91b700d25e320cdcedb1cf2284c74f40698e52066c9b9404b9282020c1ed93830f6a012c1fd85f300ea179c2e380432ede2a141f48cc704ea168438681e32c5206749be96290c9e183404183db27062754243803307f6179c15b81d5048601a4278864b01ce0e1406ec0bf2f3101a61fd863109ce0e4402380690f9a476c8fe8871081a095c04880dd031203cc283850d0c3e3ec40e8812710c9078e1fd83830702138cb9381e30c950ade01984f904b7225c20641d582ce1d74278405fa6fa2eba02ec3fb0bce52d404183db2706121c0e084970eaa190465d858904861a4419c87290f521a9cbc6404b85b62504bb7805f0c9e4df41ed87b501064e0c109804b00ba148cbb7825b0922113433a915b03a9096e33c84250842075636a8bb4809b23f45ce404b85b625041ed87b50086017c327976f0426020c9c1841d0cea1e9430491af0302434436a83fb1006188420e86df0dea1bec206887123b61a740fd91392dd22e345e88bcf179a0754025804d056e096c197876b26011a769be8b8d17a22f3c5e6876b2ca5017e16d894107b61ed402185e701064e0c1fd86ab0aca5dbc109884500be21dc1c2869d290d21161fd841d0dea51cc3208cbb0c8e4eac1218387050e0ce497486db06ce1ea429181f31769079e2c1884503ce21da20ec3fb083921161fd858318920e4437a884492af024454647b585b61ed432682130c9e250404183db2706123424589550c12068c663937d21a2148c21c840d0d6e21c45be91db2301255609d91ae8347182466390d10a4610e435b8091150e2bf40d18abe92a70d3c91847b5928217cc03a853b87f6179ca5a808307b61ed49c1419b87f6162429d819b10ed250616d80b0927b0d1ca29491b859a13a22a4c5491ce636646cd93b502ba3eac4e1826f27c123f65e7876f17a123e6280930a91ef4a3ca0592388a9b179c32694b507ae0f2494a854d02b923b61e9861491a70ec426b48c38876135a449c3e52906502ca59487d825a3dea423c3e127ed21061a5967485070a0c7f448159e8e1b347a647f9885a14f426c47f5801244323dfc23727e91eee11b970c85b702a416d441d883a1244212962888f742e47d2815725d90776137813103b90b6e1e9937b0f7611ec1cb805b07f646e490d8ba525d21ba45b68549086a5bbc3f7958904560b6c9d2803b12b90b6e39185e70456515431886fd05b645848fc959688f71eec9bd80d708f63f643df8f3488f741dc23d4791a982428223dc5f300ea4dec6bb8f3b1e0607d43fa847b1e821e4491c47f5a6f63cec78181f50bce3c94137822b11251eee1e987bb072e016c8dc937925d215949dc47efa2d24e2c108828b08991eee06b87bb1fb23cd406b937b0f7f42240fa8b7520351eee06b937b0f763f6c79b909303ea2dd480e47bb81ae1eec3df83d3225a1fbc7b783e5025a02523f7c50b0f7f4dec79d8f0303ea0f943c894828f771eec06b850b1fba53044378de510da442c40b808912be3efa3ddc0d726f63cec79c8f0303ea52fc3c8c87523fa4d2478a45a18bce52d41e99389150a168217dc237059e0bea3bfc86f110617aa17dc12f05f656ec42346d787fa179c327851910811a6623981352911186e17a8cdc8b43121cbc895190c2916168148d6f205515461e9827f0d6e1594a7c44d984de314c40685850fa911f601c826f29ae1fbc069447b87a620540ae421f844a568a0c6c3b5077a0cfc30a41258c9a179c09f8485024a063419f41dd8b42034a092c3d7027e121430d8614822b00e40c782cf0ff202d43dd40d789b2035c9ca87fb0292077206bc11501ae021448f86d681af049405b8ef3022a049405b80d71e2e4d3411b87df0fee205c10f95890125087e09387f5043d045609280b7022a3d1214fc12f1de5045609280b712de049406b80b71af2136408a8ef3090a04fc802829f1e9a11f4049855108f511f609280b7069e1efc78b411580aa0f9c05b847d016a055c87f8a170fbe049c3fb8093022a1ce411282cd180e0d2c0ed8f1689b3136436b457387ae09fc35b8733098d13661eb8125016e15cc89684d910fa27e405b95611d31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17493b83d70bce185406b898705ea0604256946b0c6618ec15b834f067a1aac05c81311e763c5479a9231046e10a450d46ab82623ce478a8a131de1170e14f83d70096179c2b4861c868f25fc17a86c3258247ba14fc6bb0152035c02e804b0dae089425286bb0bce0f4c93b93810c2a01f403d85c30a464344349829f02fe05d400a82fb068e46441c1c3510d550d1e8ad8aa0856f024c792900d0f760e0a14fc0d700ba012c36b82250d2610b425285e70c2a0bd44bf86c3138e18dc31891ef1242588c37a8421068e1a440c486b702460adc14f42f1996e2b641788c848ed72de436fcf3702523bc236bc4a50bce0f4c30e466f8bce07348d98a188c8719bc32146bb80ba0e9434e46ab82323bba350cf390a0a3cd234ed38100951a4e84790991e82428430f81370ceb0f8404a405daed2012c9af805c8c9b05fc5dc4619846e40aa2d2c61112b916864ce89bd08ca24522c5c12b096115ce041858a8a9b1a4c141405d894a0174025822701610176025805d0bce15cc1eb905907f6186430e803b0a9a4dba2b9c29907f6179c14e8243298912461f7888e87bf543c503433787f6016c17186e92212020216dd5931a090176025935f00960cdc11290590bce017425283d30c32187401d87350e4a124416d8445090e58a496f821707bd12462f3804b044a187439287350c3200ec82c828d0d22121c2b942db85b61a4210fc2c3043d01761e9805d00960cdc11285e7094a187439284910ae7179c96f854d810602c202ec04b066e089482c85e7010a4e0c16d848d091e252c9b9856700b91246248842124ed14ee29d8b008a933bcc4c08f428a772c543be8ad889cf5e54258cb791dfd0cde0258569066e020c0258041044e0fec13a44a58ad2012a24bc15d0f5e55ac3ab9108883b3f4404943e9a50a024a068c0d10c3d0bf608d811d05fa0d42177c25b190a31bc1778cb680d31ba403443df8032009c0e44391a6be02c21c1c40d01250cf656f8add0ed62b6a19cc16100d10cde058935f00950cbe56c8a8d049a2ac2175ca69067a458210ac215156e2b241758ab8863f26644d6846512210bee5828b1b160e2c6217acb532406342c3b78cac85c71b1cae942db87f6171a15dca09185a117c60c42b7856e32bc64a42b7856e0bd41778c82856f318c1758c6c853f024c29483e1094a025479442839976090c323425b98ce31fc1738c9a845308a4049412f8c3e096c0978f5684b704dc0958fb084535a8414f8f4283a34dcc08d415d8eaa14643d7414d9a1234143b98caa825f04bc77f4125951a2c2c58a4111925e249422f88fe81a304c409a8f5680d356648e292e88097012c06b80692036012c16d80d700d23adc8878fd880d3250404185e707f601a4068864d0b0631248d881250a9903464a0806901060f6c9c184830bce41ec0688229029a1ce4b58811105c60444143833722f60c82088c31f063a0aec8bd40d18096024c16d8111128201a42f3907b1ce61d6c109808307b64e0c4ea88b901a104460258093128201a42f3907b0106247c14180690bce250483d804b0126057403485e71282020c1ed938320f6275402580930096250403482db0eb6084c04183db27061204241891f02922a0c0888548833708dc060415d824e0572088c2cf022240aa0aed10f1ef503465a88091293d01a64a080d103a219341fd85e70b0646c404183db2706122c0348125852226c2068c9411ee6012c16d80d11d8a3a1c4a083db0126010c3ad88a1103e4d2474c40d192823dcc02580d11fce024c16d875b0426250404183db270604947b8812f1ee2024c7e089d5059e066a092c04b01a2250404183db2706122c7f483ef00920b6c3ad956d1f81034602582db0eb6250402180330096024c1ed94b10f8e202c06888a1205103460199626818301241f794b1130a028a025c9410106035c2f3804b123e0574060864d07be04947ee8fcd01a23dbc5098fbe824b179c0258941018219341ef815d0106247c16d80d72ac63a9c75d80d11ce2284c74b40d18bce012c4a080c10c9a0f7c2f9807505b6156cb878a4d024903060ae80d71282020c025891f01823f741f082db1d0a4df412d8f6f02ae034212dc149090a40147f280310a0a096a060c94100960adc0ae894105b6035c0608ea71d7a07d474b934927ba207c29e85a481830b6c06b8941009605741098083123e030417d81fb27ba05248d7860914e90bee82b909b1f36284c81040c181ae05744a0804b07ca0b6c1098485028603040fd93dd12aa1aec3048367175d03060a184850066084c82b804903e640842b9826f126e03020aec9410096057415bc229008653a20aec94101060f6c9c185e7009617cc03a83fb0b8e1204241891f00864ed4a81815d086e12c425984af25825e342c497370046532487884e5089a238c0c4828b2c6e192a025c9411ee6012a02ec7350c39012e06b804b00ba0b6c742822187ca0124203886d221655047df41e78df60b7202ec94107b6079c89681d11282079c2f9807500960b6c1108e891d060f6c8968e6b00ba3a0417d8e9284430b6c11093772a990886025894103ce020c1ed9383090e0704896847107f617cc03a85e70b8e01749be93b5198e10b4110897913d23dda110c2d31f79079e16d81e700963a247458e83297e21b4885887523fa21bc40b83e11d02) (ReplayFast.packedGroup 6 0x38c00a86a508521574105801d044a5ddc30983290e7e072c377802707920e461c883fe8853572c0714391a3a623621a8c13d02390c166508cdb0ee6337a17ed0d10a460532071c0e32a42089c2de40e381c64f8c07183d7060a00542b49277062610d4971861520ce5c843688d211b2638cc7288dd507ca5c6217dc3d70786120c24085670c290bc64f6944885d7096c17840e385d6038c1758351060a0054b168187016205d40bf91510ad20f4c9c0861500fa0f0c21482fd05f50bae1c8822705d510a63498411816e432c9dd90c48817328430d8c70872300541c897210ad223b21c8c0b106a20c1400a83131a4215a41e993810c2a01f42f486930b1e02dc5eb90c486a30e44a97822721a2307a199c18705b50c8ebcc802b230a1bf217dc2fb04523eb428282da83cf079c8b0808507910c4e7eb927686170ed47c64305844a0bae2b48616809743442918cc8802b012c00a42c3ac560baa15bc3bd0a690acebb886dc85631664481429f8902284214ed37d11bd0a663bc82b084f311fc1594169855605a213ac6c7125509c64a68014843f155413c420987da18aa0b4c69704e104e634f8138825f00549c6411f872a1602088c3970e31035e14e80d68097012c3fd85bc81cf5c3420540dd87ca496a06bc299048614aa05dc0e702d100769ba91210412007202ec1330dbd005602585e70176193c2b49277085a17cc06b805d01ba0054396804502221e2c37f854d07fa047c10f812e823f047c025421f8822469c3c641118096047c088420180fa4e020c6c2f318e10446088804b0176193c25285f301ae017406e80150e5e1cb437f86bb031a49dc9c0842d025e00f45eb878d0e1a56941448196831b02ec327815d0223012c25286bb007a17cc06b805d01ba005405d87850c9e1ca4ad686db03960a24143853713d503ae3088c0c8177012c08880bb01c705fc9ca40bb80964e042b48045022217cc06b805d01ba005407180bb0e72247c8d380eb053d02ee2f3804b07fa0f4c2e38569008a04442f980d700ba037400a83050c1a09d41008c1101760ada071c04b270215a402292770be6035c02e80dd002a044420885e701c61c8c39c84bd2356469c075801d0c1a06342a640eb8cd60b0c075418d87ba1e340c69089012a3cea071c0d700ba012c9c0856924ee04442f980dd002a0c1430682011822148c868821f013a1a14377859300fa05fc0ba82fd01c5087e30693810ad2087c18580eb003908062b48045234e00740e682c304021b944bb939e860b138435e86850dd619ac2c98642856f18347f5916b11ba462433740bb807a1cd4392830b06aa25d405d429f804e072a088c04b02220f4c896927727023f5c02284a50be6035c02e80dd002a0a7c96c8739123e12d48b682b70c1a01f413a42b793063e7c813861f059e25f214fc04b02220f4c1fe80d700ba4e0402284a50be6037400a829f0c1a09d403e86ba853f179c270828d8d0a1bacaac427587fa179c00e81c90d62171c01381990662289a10bc6770d0a1cfa100c28d053a085a088c04b0222047e02e938100fa5b72088c4a50be6035c02e80dd002a012c2f381110c1a007493b91590a6e080408f8333272908063918739064612da08fc04b0be6035c02e80dd002a04443069159004e1294022801d1196047c13a86930c6e148c86896bc823f035c02e804b0be6037400a81110c1a45640139277094a007446586b10c160c4c182852321a210e4210811f23de2a746108c0309cd038e46b80e3164d044625285f301ae017406e80150096179c35e8111068e044493b8fd70d5e011410084af097a12d429d898327120634ad2828728a6053458e81310d41063608883510f1a0634355905684031cfc29190d10dd60532097d0932112067484d411187b65d8206ec0751bf100562f3829f07fa044400a864f0eaa153200ac111053e017402585e70d7600f41e984a50c2a1874112866b01ba49dc1fe8175030e005403887c309e613c432583c501d2312a06ec05d0096179c25283d30d760a7c088861d044a0ff43358615225a00f409781af24de46cc8b582970c96164c34581870e1601bc06e412f8bce01741e9804b094a1aec14f81110c3a08941fe85c70cd600f4346801f0046015c1e489a70542121c0c3925503a9044614f83fd00ba179c088864f0eaa114c47641118d76044403e869c817702ec3484111809612942f383d30c3a089493b8fd70d760a7c01e80d700ba1fcc100802703962714088851323d225fc091908f05ea3d02088c04b0bce1874112912d01ae01743f98111211e3d0409782f48223261c4bf84df03023bbc08842018bce0f4c30e8225225a49dc01e87f307fa247c1e4848713aa03c410085972a0d08060d98c4b1dde053c10a8d1920ad03c62cb83508177081c10096052afa1f748848447017603c214fc29f0c9e179c25288ec853f1aec054804b0b86089414f83d70d76017406b85e7068e0adc93b85692702464401e864d00e201f41de83c509060d442e38c4b096d0d1e8478f41204e08dcb868790856f035c025805d0b86089415b8b1d0d4204c417a8503210d0cf60868f9685eb0f9404a42b7853e0f5c2f380d7009601742e185690c2a089435d803d24ee4e0421b8b9b086a01ec22582f50d8618dc3189623068e2c940c0808502221aac15b42f58096)) (q (ReplayFast.packedGroup 6 0x18347af82b521c9183639b82331819142e79c93971fb90876089821d0a1643341ea80b7213a1ee47fe80a911263b722deca371d39142e10e81130b7a142a305d6451026069a2e5cd5110863b7a2dec39521ea14f4a4385c30b7a38d442190ce8b7b43d429e91fb0a0e21bc8ea91190b79170e1ca858307f6208c154450b816e0f9484880b723f6292480f439da2b609d210ec0b1022608747ad90cd060b02dc84e946d21c20f8c98f8a231ff9087608985c3263e51b41ce83e5043a3c247f98fff0a0e0c1210ec50b047e172c902944b056a0b143ec853d03de231410e85ce8b970f9410f84091afa05ee43a817b10d9142e7ae850b219d170e08980b71e72075e1f281d68b7b22cc821458f816e28dc80f4335847e59320bdc24b23fa23140bd41d7800a407a028c5d7047e0fc415a82c5226241bc47593cd2b16189c0eb951500a20cd49a5435d848e3142089c113217e42ec1ae858f01523b1c02485bd0b86266c85e45c38a5205248d78a0d1c36385c85d85cb1f4640ac11682cf2dca4f94843458f9e8a147c2e18fe90b1e42f42eb860b10d63b1a305c3d11c36385c01f83a32a560dbc29e854f0abe10d48fb92c10d22048c07b45c3adca16cc84396df1d8d163e7a285c31d8e48cc3ea889d0b1e421a2e1c03707a2386c70b803f074654ac1b7853d0a9e157c21692c10b961cdc5bc893a86bb044c85d835d01523b1c2de85c31fd242ec85780a91d8e0f543dc9087009e158c54b842d0a521c441f590af0f0200c407c92cf267e1f1c0a888830fd612a406684712b7e1816059883e8b8702a44178ec6891312249d884a88b7b088c7f4902b03e65c04aba90870b1e42f22cbc0d30723222c254435d87220d7485e4391a1763d1408983910b1f386c70b858307f65e741ca86e910ed0e4684381bd8c5e40aa089c113217642e485f81bd217a0e44054879d1d8d0e4685e85d707a23d142c785290a3e04c401a9207011a1bfc3ec943110320e447d1458fa1723d1485e88f51fd2386c70b85818e624b8c02283d106b61cdca6f851f0906120496087b126120664ad69157039506f685c81bd01523b1c815855583fe12b611b8253268220820dec1bd1e8a14a485d88bf0fb240ac1c0c81923fa177412882372cbe49620ded0bb1e8a044c85c90bf037a09de2568fe8837b3d1485c81bd1d8e18648ff41bd8e623d141ad851f0aaa40aa089c1bd04ee42ec857852907023d14b1088b10c4240ac11c81131f46091c3c0813b15610e062eb921084ef42ec13b90bb2172088c7f48543041a22c489f9123205509963f3826486bb42ec13bcf4507e2001481541bd837a42f485790bb217242fc1ae924f0a5209dc7f4916503ea150c5e99645184e084c458823310aa0f5466390f52e86172403f90871a2a5de452c4277a17614a485782771e8a40ac27a88bb104a02a476381ff269109de02290bb0a521bfc09b85811d8e48cc0ff802f26d247fc3ec87d50fae481c843823523ea476c89d85d507f619143239645035609dc3c4853d085a0dcc1c088c92519160609b80452422022c2ea87d90fa21f5c8fa913b2c8a06ac29e842d2a760dd41cb83b50fb6421a29ac74322be4b821aec6ff21720d747f485430bfa22c489f8fe9205613862ee823726650d7637f82231e8a40ac128c5dd141608dcb089212837b42f485790bb217242fc27085290e220d747f481f50a862f7468b81bd04a10d7685d90bf09c214a4857871106ba13e429a902b09ea22dc89d84891f4604ec3c08b168a6b42ec29487111e8a04dc0c08b1686bb42ec85c85290e2230bc70b90bf0a6a02a476381ff17ba06ec4bb86e51a2e331c87a85c90f6234741ae859b21f2346a29ad0bb0a521c4495244e1a17642e4270853509f242ec857902b0abb088c7a2974f000914d685d90b90a6a0d6c1118f4520561554763823723fd15560228e170aaa18bc84345558f5a1d5c3d8839728ce0cda29ad0bb217213867f481f50a861382256c54303ea00dc25644e19c6e40aa256d407205512961e995272b9d121e7f1826f20b50476378811c888f3cfcb658fe28853159430a4411830e34821efd7210ebe1bd41e4420990ea21b4462886704110e46b28902a868f3c548918f02868b469469042018bbe080489143298a1a087a182c40910da442c4378de524e1087e01b8bbc8403231c31440e387a6005469091a301621d94b90875f052a0a1c30a86870dea4d3c108938907fe0e5c9c590f1071d0076071801d272a0524b8d82270401077e0ef83de840349dc65886ed01390076058937b003a02c400a935f08220d1a037c9db162a1194577401d81c6080439c83d7016200548d4801d043e01f403783050602061c0bf817524de57c44e08297081e43b4bcb80bf0846130210fc0b126f6080407187330e721c8c058803d002a0ca433586d1234e0d1410f84050d210e0e5808c9105da31da194c01501c646a4100801d05fa12d493b42fd829a0bf43be87751a3d0bf60a68cb90ee232d200ec0e30e7202c4194801d041645f200ec6c1016200f4071801505fa157400e81cb0c0a009c0cc839126e10bf639986d484030bf40ba817f030e038c18080b1085208048d395d521a2111c1c18b00888f00548d48611081d10a600a80e323520bf40c3822506b2469c05892bd236a103a17ec01501c646a417e80b1007a) (q (ReplayFast.packedGroup 6 0x62c02cc21d00b217dc11781c596b630640fa85488317459c15d40efa11202062208a4719fa119467240798cf25d9a011c0dd022601e40f080232a7623ec4c880812b3a52641a84081a73656b42b640238226037403c81e1007e15ac01180e5178202040c58439084603bc7a38f352d760ac422089a503c9062e2b58bc10aae10d434986c5230605e40c1818502e20a440f48691258224cc15181570e3e1bc4b338faa81df10e42fb84232d760ac40f481e512d608dc2c2408181ca00fc1b783d1057a3cd402cc62b08823392011c56b0aae00fc040830d0046016407786930d8256b48a486db038a0a140c5836b06560af416b432ba5821cdc118418b807e155c186836f076a0ee41e8818a83c300fca3381e10376303216bd3ad1e6903be4c8845106de0eec0774079807e037408980792a7623ec16b869d06565674a4c85f686572644040805906561c342c9456da9321a32195c1130656163a16bc0dd007e519c089807903c354ec4c888fb0d1a22f438681e080f3037408982d70d1619dc297844b00f215b45e096bb0b1f163c844456d81ba01e434e82d70d16112c297853d007e044c0408693008e45242b683d10a3e1a5c1b7469d9e8e3c140fa8bae8d2f0f4401a80890fb21f448fa910b0bfa43fc37f943108f60de47cb456d8a5e1c342b64693ad761a369d690888adb00fc29e846d06de0ed410e8cbf0c5600d415a80890fa2442ca1c82be80f301e406e803f28ce0b5c345844b05750b5e06e916308da00fc08989350ada4ea41da83d10cf21a9c22582d70d261a34aa886bf08a6060c0c287b10ec51a4e186868dad760d462fb8f4685af01e415d416182c20b5c1a845ab80aa16aa186c30d03c248722d5c5ab1e851a16117895c831714f40dd808110ee011c44c84d90b5604cc96b818b2061136626c8f428cdf03e44ff464f84261d6c5e54645861240b230bc54329b503165dd89ff16b603144ab45f79ade42c21bcc3e7088233141b3807d19f22f0c2ce88cd06f106d622586790d1615b40728451051603bc36d81b50ba330b42328a088ab3304c67281b52bf9062e2eb820d116222ec2ac90711e690376089818b0c2e0f5406e839521ea521c2e185f7029210d432285d12aea38ac71380f7219517463dc839503de07cc2e88ff11b5603da322cecf1a92351407bc51f023e03dc96d45f7872a43d429e83d50f7217dc322847307de0124184864f206117de7438ecd0bae17dc458913f22463a62327cb8f2da119167f3886b216903760c581130c86558406e901b009255bcaa046439d6e27e474c463b88e613ec38884a28c2f062c058460d886e264413f8bf68b9f147c1e880370a7a153c2af92c10e6e024c119827f04de0dfc4068c5317f2002cb4187d08b8326dc91945ab86123c5a0c5c0a9031515262208fd889b30014814437f82621362162d7011e2d062e1d1811303164d4c2b1931f0416173ca9d85d30ade26441628f351e9a3d0c1b083e70882015423984fb19f20dfc67888570f3220dc2fa8cfe858b0e8c9a982bd87de00142c2418b807e0e8c089818b28da16ac1628f051e9a3d2c1f785d7047e0af42e08531076a0ef4a95836f0c1a157c0b8817908721524211811a8b8335ec6bc917f22d243c48dc86790d160f440b8817903a2152215ec23f007e0e8c46c81ef04a606e440f881d00160004405886903520af431345ab874616e49c585c122d214c41c783b50b5654aa2e0c03f23720dcc1da9307243516e602d83a322ce16e4bbe952a858b062ca3683a3058a14c41c783b52a5614f42d7938b030a060c01a80890fb247d410685fd2cf2432a162c18b28da00fc1d18113058a45a401a91b906e60f4429e80890fb247d410682be858b062ca36803f022623640f783ef000a0b1481842bf9ade42d20c5c1130c2e062c6bc8f351e9a110436982bf0d8200fc1d180e5132211441b982970b82527210ec21d2109062e089818b057e110431bc0dd000a406a0c5c3a32ad6062a30bc3a30226185c79a8441007e33144c8836f197e0f44315c4331e8518a628f8cf08c2f0e8c08986172ad64eb46fc46178746044c0c5862907a223ec2a7855f0b1e185a314c3a3022618a40c2818300f200d42e980890a7a1f648fa85fd0dfe1ec46b790b68c530e8c089818b057708bc15d418b807e1b1c072899108a245fc1b7837305160a5c02b83bb07a214f4a4e802b03de062c8958d6f1fcd185e8478dfd258218322c7c441057f08bc60c427d857e09f404042d3845e30b210ecd6f1e69044e30b8113043a163c86e8edd03fe0b4c820458f8c2e044c10e858f034616f230ec70521e9186e88595412081185e05481130c2e3d6c30cd0410f7652f230bc3e5080e28dc437891d1e35172e4c983879e160ed490d838b27560e1a2c7ca37207d142e984805b0d664ba4498830180b645a4b9381b127150bb60fa9446843b08741e88113016e0bb48718bf11c7e427428f8613023e0e54b728301029251a487a84c5086a1c7c96d43019ffa00e42948f5b026202c4a9587f923710bb6089821d0a1602a4506858f072a5b9487a94870a7a170c2e589df05da400443590e485db5b941ca851f0c2614a413f8c7105f20bb41798cdd19120c04650450b8226087428580b08c270f44a6e873706b659ec08f450b816e0f441d185b32a5614f42858ba528da) (ReplayFast.packedGroup 6 0x26c7658fed221e40ba04dc113004601b4765809b2ac2422a04dcecb07aa1ee486081ff048a08dc817406d804602ec7f690c917e2388c089806d21660f44062908b01363b2c01f844103160e8ca95836f0d66153c9608737012608cc137860c831701b485980c521163d247f6803725e6215c6f281c52cfd026e0118113219202ec03690b3018a422c7a48fed03e64db404d81ce818b0f447a48fed006e031401f8ba500b60e5c8dc873704fa024c1198131011a2a4c3e8813f2a263e9a062c51f1e923fb401b8ecb03e603141ca8613012604c4137808d0fb21f544089297034e077429e94ec818b3b2c7a483d12182147c062813116f25afc46a40dd876a46e2064c13300e502ee0118f492192044c05d90b30192422c06e85b32ac23b2a06ed08b006a0aec049813126624bca064c3d11e921ee415d8093026240bc1188237153e276409f8fa6818b07fc9a340bb804601b40894073a65e40ba036cd6f1e91008e0cb802301ba044c0f08223012601b40a491af00e64f7429e81c30376031432181ff2ac24222039c3d502924b8c1118093010601140398ecf1a92351474c851f046e27647398485230e50c405c84350e3e11349e79309048e062c6288c4d0696133c987407380e643142aa903280e70524111809300e640b41f78049262a076c07c82e7059e0ba47d28ac513b6121405c953680e705248d78223012607fc06481ff008a0f540a491af25c6088c0498083198e10d4195851f031601cc05d8a8d05ee2e7a0c5c51f2cf6250c2429431067e4f3c0148211039656b443f827a817701cc5468bdd22da2e441748b9e80e725dc37281af017602fc039818880db07840cb82230046044c036818b1d323adc762825b0bba28020c5c19703c20374089818b0446024c0ff8031056249843e391d50afe0a3cb22406d832e078411180930046044c0368ec504b622dc89d82bc85af11cc2ee8309001a5a6215ec13528f9096e0498ec509ea3a62036c19703c2088c049802301ba044c03690b7218a1d0438881ff17ba30bc4bb81b722aa31fc65b82f304b62c5c09d916085630ac481440c98a7a070c0dd80c597062a3417982f92bf101b615e818b03fe18740368367030206148d781bb018901b6111809307aa01143d2853506561ab40368cc70446032435b86a9104e096a064ccc70e1a5c7c3d284390846088c041818102ee46bc0e882e105d656b406481b3070a2f5a15ec22301260af4858813509f603e4580817914a10af61a8856b0aae07fc111809307aa020c186868706561a2415e821105ae2d6a186c1ff0446024c1ea80450a6a0cac44387b114d256b48b3830c86a3088c1ea804521ea331c3d2853503fe024c19588870f6229a4ad685c906190cae1a5806c861b2e0c5c882e7173d0af606b82bd0d210b5e12381bb16de024411f8a8d026a42d215ec3fb250e1d44a39854d0f590aeea6e835b0a3e59ec2c0421192ee29020f0c023016107161ad81e50e62052cad6963a832f0374011875b0426044c5ad8197038a08b40f08baf04223f04158c237048b0fbc12242118c2e0d9ca6f910f206507867438e99020f08dc08341c59d920fbc024956d2059065e01180dd0226065c3ad8213038a078427d864f0407061433741e18d923f9a0e2ce871d3206d62a18e36832f3b240c5d0b10092191208ec1370369008e06e81130046065c1cb805b023a54ec9bc83b507760e2c8bf9169271643b4606411d872e016c01f85570ad607141e88ba5237210d40c5838f25d20e2c36286830b5e16441e0869127160a6c4ad818502f205c405f811d0545062e02d917f22d2062c9c541c58ad6155c1cb805b007e07141c792e9071616441da83c12372152c4ad41c58ad6155c1cb805b007e1b1c8bf818b271645a40c28bc103060dbc1da83bb2436256c2c88cc9092e49920cbc39700b600fc2e540238152008a02cd0851f2e0ecc80d402381ba044c011805900ae065c0e294fb03c23064220908f0a3e307c22d845d185a567450441e181ba01640e281e1211e37e46fe821083c3044c06e802300b2015c0cb81c5088233e40f082031af23d34108c5810461080e2208cf903c253ec108809306f200d4098808d15f21f4409f84bd1f4a33fc2fa820284230de48628e1d0b010716089821d02260f9c0e28f171e86177402a88e683c31b1436081e11c3d07163178584836b44f44dd419786ce065c1b3856b0aae0d9429e81b5088202040799600836b423c6fc8f351bfa147c960943d036a12fa040c4410102291c672914908c618a20dac6ff2c2624020cbc1971832304c22c807b1411065e03d81c3032e110410e4197948e33940638c7480af00fc4c8844b08a245fc07286790d160a2c14d80570db6065c0da8375076a0eec1dc8877113207145eb8f47000a40b20e2d0ed0ba2304a0dac44b0cf2114414586db01ca26442d08991087606d42ac418b836206ec4ae405980460374089868500b2062c03e822f038907a60af803728f602220e2cc19038a110484441e58a3e1cc444d41e199fa166c67d418b807e2644225845122fe53ec33c828b0536015c62586db04222f5c1a8405980460374089836700f2112c0c5807f03ca01620c5c0790896044c0c581e103cb0794862908929be11041198c1883cb071411994df211e3fc422081f51785078608980790896)))) (q (q (ReplayFast.packedGroup 6 0xafc1e9937b070a42fc70b8e1b2172147c39682bb094a50c4049842d283a2de47d19365016a14f42b4847d1fd10e1601182bf070a0f4c9bd83ed070e4de49af8ba50a7a00d41dc83bd1fe208fc0fa8fd304a6002c962881e877b2e941e9937b0a3e1cb4802864d02f223949c543b9a18a147c3969005047e50c409194d11f490e1e15f838700460e141e983b9211e08fc28f872d28622de4a688f9687734eec1c2438780464dec70e90c51c3e147c39682bb0c1e1294a0e970926c90e161e9937b002a432c8618e2b1c4e147c39682bb094a50c4049842d283a2de47d49365016a14f42b4847d1fdd0afe011937b002a0de415f90bd210e4eec85c42bf804600549bd8379057e35bc1a8437987a600fc9bd839723724de402d85650872107c03683c107150dd614d87ee86d74eec7d242fb8e5a0bec80240f7847e0fc42ef8499147a1f7c07b436583ea055c9fa4351a10a4eec858432ba9423bfa193c23f27d50c7642f87e729850c3679a82eba7763d1a173d3e901150b961ca85c3290d0aeea6f81e50d520d6c39888290296147c1e88b95286256745db4197832e0eec15d42bd876a0ef439b42bba6f20e5c01f8197126a0f04297921a855f10cc34c429996f219d2149c9ab281d09ee8fe88c522160142132c03d01ae097eb02833684b702dc78a410d824e043210dc22f21ee0c720e3c293052252a20c6d415253d05a611f835c822708dc82640f7800244c206cd72f1d35014e13288ea8047044c011816900a6036405480f681773cf470390ab1fc24b0405d40f7816e211c79e40d980a605a401180b71d7e03166cf902280a7014c054805302d22fc40118113018a03641ca90f507aa521c21a8149031a358c07b8eea831b170c1ca85011992103428f886d2216063206cc053018a05a401180d90225067683d85ed07aa0fec242808329364b8c9e78b25053d03660a483e10a021034437887510da205c8fe910b292a3bac28f80d91602526c46a8ea1046e550412a800b05d2086a062c05302d2008c08980c5072a48f4a4385c3038e1404a5f886f10da21c44418817221621e40ce842d0bd6170c1ca8599031a265466495a702ee061c3718b3f194210bc14c8cdb08d21e3c26a41c79daa3fdc43590d8833b3a3c77491231d41063694f90ea81b3084c12d8bca818b008c0b4811300a61404206887523fa0634062821304b62f2c0c28177030e27fc5908b9f04a603648698ee31126057a06cc327055e03644a48501081a21c48ed88750f7a071c216836717a64a3c6ae8d611daa3a3cad3819d046e08fc11d853f0dc617920e3ccc704be2eea062c501081a21b488583e1018a3b8c024827a818b031411188d50a02103443891db10ea1ef41f081c7085a4a4415e41c784462354663853d038e06040c391af15de329c0e182f318e503161118501057610b446a850107c2031415ec6991da90aee206887123b621d43de8cc719d2097e29e81c7838e10cc76a41c783fe169c232928c831b43d46648181030e46bc5738ca10c3a096c11181c3031a235205dc737006e0dfc46a405380a602c40b4802302260e5c83b8f690a3e02ea0adcf0d148a3d9a029c0b100a651b498f802302d2044c0ad8f531e1a3d9c27e8a4482b74c7ca3683e102b62e2c7fb415b87c213f4a5f975d10de402424c8fc880a702c41cb803f004605a408983e10576362c6c38f611ea613f423994bf10de21b48858cc9132a06140bb95a7271628e459f8f1f28ce056c0ac825f0bc2550466d800900a611940e3845f10c10aee1f08d6f0a021024437886d1bca205c885914120710ac611f8c46851f21b4885886f102e37948a0904c84f75504823425d9f123fda12dd37d29763b8a0e5c6730d0105a60e580a902d109168dc9379072e035c28541cb8046044c0e583e1016e140410194810811080eb978e9683bb243466341cfae5e40820e5c1690046044c0e5839521ea521c29e85c307c21404204952d116621c48038ea28397072c0e780230226084c28082032e5e0774752851f1795080e9be82031795072e0e781690046044c1f081cb072a43d4a43853d0b860914280952c848b140412288b31d46224c7e542459b8e210c81d41cb839e008c08981cb03c31404b9741cb842605a4011811303ba14045e58523042607742808bcb07c21024437886d030206140bb8187235e27fc5908b9f045a0abc19382e506a6212c47988670a022f2c4a483e1039611cca4294910bb61d2c26b8bdf08be1e3c5ed41dda6fa3a7c0fa8e80839f05a41ea87b90106008c089822303ba052497185012e5e0f84204887123b6073ca868ea51a6234cc69b851f1602049c7368485287a50c421a86ff279e092c75141dd82d2008c08985012e5e0f84204886f23aa220c11183d50f7207740f04211842259120eec1cb03ba08461478a6683c3097480841dd839659140e7ce95034640520e5d03703463a6a0e2d52d1e2906be7a0851f1e6d06a60fa8543035105a60898023016205a442380b70a0206ba0ddc43314cd06beb978f1482d305a41cb834082d30e5c2808cc9181a4c7c11882e5072e00fc0c28177030e4e2c51c8b3f1942519c0db81bb19b2336c6388cd302d2213a0cbc39700b600fc1c3418b800a4072062c1ff11f102ee2808cc881371bfc420406d80b6108c20f87d30055008e03680a90046) (q (ReplayFast.packedGroup 6 0x59c374910904f21c2a02cc13900b23d247a6851901360a0c7a582e7069a09ac23f83f90246024c0938ef302c6487caf8434d8a320fa413381019d6a058c431807b02010b9e11f85d7024614646bd8d791e6a015497c8f4705ce0d347798127172a024a1a6c51902c65d1c07484f10e8e556a173c3e904ce13a416693e51e2d0a0e04d82831732377ca538ef28507377c133409b81360a0c7a5823f07f20e5c90d82792956566c62342b980b600fc1cb921b11f6566c2d7882b15610a0e04d8d7b1af251b4141835b02ba49143958bc102cd0a0e04d8ddf07f235ec6bc82b910a6388414142b981263d247a1862b029e1c4457795a9162d059ea36875500b614641cb938b25d21ba4a32844906ad026e7a48f3500aa146404d8f4b0bae08fc475955b0fbe1f943a391d523fa059a04dcf3507d601546ef8ef301360d8c79a416784aa0d2c24b409b9e8611e498e8f1680b304e402c90c9013604c40498b79117e13a43ec82cd20662064934409b827201648648e2f1c5a38c4719808b0fb21f448fe88c52216014486583fd01360ae402d803f072e486c9748589088a09e40b390b70a26052c1e8892d0dce4b7a0b3c43305ce05840b388cf1f5613e440442e79c5e0cdc0f7934920650ae602c82aa81370164864808b0fb2024c1c0903280b3016404d8469218d07f609890c7006a02343ec87d11032442c898800b2cd102ce93c88ea813704e402c80b307f2146404d81fd16f20ae43ec88be83fb0d6c0fe851901161f648fa88c507da09ac85a409b812604c405981fd0a32022c3ec91f523fa2314173823f2c3e41bc04d825485cf022c3ea929707f242d41738fa9006a02d41cb921b07a223ec8dc85af085a499c9c542e787f2058c09f95f114d2491a0fec13303fa024c1ad83f90a32022c3ec91f5118a0ae41f6808b0fae44ec3ea929703fa024c1ad85191f5211e401a8433016a12a406686ff01e61ec401f839727160b0e2dc94668573206446284e90916058c16684f324d21d1c837903083fb04dc04587d72276054e21981aa81670b0c059809303fa054a135c3d11001054e5bc815283fb146475a848b02c603a415782bd09dd054e1ad851901160aec24c82e7216a054423f82bd29be052caa1946109dd03ee23f81632e8e50c40749670816704c404587d90fa21f546f291f523fa20448858855252e0aec1b0862f00aa0fac17388eb222242d411d823d016638ac7138fa902a60f4401a80b50f6e03ec2d9952b032b173c7f740fb9c523894861898f0992065441886cf04d60d340fe80fb057102ce28c848b02c600d4ba3813f016603a41e884f1013213043c5842d24ce550a15dc7d122161f6446291fd05750b0e08e81330a32022c1ad840b085d0aee8468df71bf6014208ec093026e0aec045410f826e022c3eb913b0fa2215490881ab07624ec408e4059827214641fe8a2f00b2043c5f890b310a638841148283a8da00fc1cb921b07a201a419b8589040e24d2114c85302a2422c9e987df05864c42087c05902721d5428c810f28da08a409c8ddf05061f64480428380b204e4087809300b61d541fe803f072e486c9748589099e38841e888fb05060dbc1e385ef2d9e09d2267c3812051043e087835b248a1cc4157410f8586024c087808a8587377c5bc410f8fa2441c3ec88191bbe12948428f9710a60544087901a80e7129404587d90702406a02cc1390eaa146402c946d00e608a61ad815d248a5194395822880e704e46ef83fd012601cc7d3823105862ffc817422997824e2a039c0930e22124c09c8ddf0452016404587d7227608c40398873072e280c0bc8a9880e709447bd40599bbe01648458fa7025a01ca02ccddf00b20d6c92286ff099e3e5c23c812d011649ac3eb44cf9bbe18bc43e84a480b3124c6ef80930452133c7cb808b0fb2206402c901b046e4932267c4931bbe08a4252c7550a320fac173808b02a21f4433f88d0893308fc2eb805511d6556c3ef874723aa125e5b287ac85ef08fc3ef87e523aa47f4b0f82f704a911a607b902e85770aec217d0c7211a18bc818440b8fb223148fa83edac3e1bfc3d6874720dd0f8615d808a8783449cb1042bb8fa2442c3ec91f52c4223ac84542afa16642141f584d8855743248478f4d0c5e40ca09cc0a9027106be28382ae8273008c00a85f326f600fc1e98139055601d40d7839723724d7c02d827d06f22e941de84351ed6364c7b28b9b1e224e9411f8cdb0e4631c43c986cb0d9e3374326826f10a232820d7c023055604e41e085f300ea0f4c03181af14ae3d7c6bf851f0e5a0aec25294310a5210b4a0e8ef7024e4d9405a853d0ad211f478441af892617cc03a80b71e8235dc0d7872d0a0212944268cc887830aac09c83e10272008c00a82ab070e02dc79b9741078221b21f0c0b71e710f06bb6800d274e3c521c3c0b71e7d0aae09c80231e9a0aac15fc3bd06f10aae7a280151e960fb49bd8f471e6a418c42e88c52c163c5a09cc023057e0e1c2f983d3007e4dec00a83c1072e46e49af805b04fa0ef45cd813921be439497e90008273124c1f085012eba33246388cdb030e12d4155840b027233721e0c01511324fda1c3c2bf0046005405b838706f22264ac69090870f02dc00a83e106f21404204886f070e12641dccd6f20390e1e6b79096870b02dc7df42bf8046) (ReplayFast.packedGroup 6 0x10b403740c38ed2341c0888523030a29941539375018631fa153cd1d0822137c22f8cfe841701643b492a681f701643b480fb04161bfc15383a300f6572c1048a63185a0c4418a8c7d01862c52153c0590ed201e410586ff03a60824ae58cda8417016407d80790ed2031c3838e0f1c260abc26c805b072e0f741f783f103a6554c1c590af216a1634224826505420a1c3ae8344818f1da466e83a300f608245328d1d26ea3f5c63f80c719dd08263b4881504a21b3481641d38416158c9e085d326ea0b2c9cd40fb8ed21d040498709069e03ea03fcf350b563d1203cc0a900b201e40e9807f04120f449bc853d0d0a3c2ca3683e50a1a54b44598f208413074c03c82a700fe074c03c8059016e14340e283a3081a3cec43a87bd05a5071628680b711f614f41f281c480ff074c03c805900fe3c1c38382a7072e0f94a218875118a0ab4a368f0f04120cd41fc856f2aa50ab63b4815f0d9a336cae58cdc854f02dc781407f83a601e402c82a700fe0f94286840910de21d48ea91fd118a1ef41698f5128da3d5411f82ad2c3d0b4e0fa86cd0a86169a03fc39700fd0a9e0e9807900b20a9c1d180b71e6e3cec9218543266e21ba153c1d300f201640f4c0b700fe3cda0e9c07900b21a1419481d307a207a49bc8f0b0a7a51b445f87d923ea083488c8fca83d300fc3b4850d03d20e8c206815f173621bc3668de51a0a022403e818700022f6c65a824d28ad07a605b8da91b4e0f4401f88fb06de14f401a88b317423f8c92f8fdc83a7016403c832903a60f9429641d383a60e5c23e805883a7016403c8329016e37cc7ed407f87ca0a9a03cc059007e1da40e98341072e0e8c1ac8b9b03d23c147a3881509e210c4616836700fe08cc0a5807883d30d0403d8341074600fc02c876903a60e5c1ac8b9b0d0a11940a5807903d2057c36682d280f31da45cd83d12a0601e49e280ef889603bc3668a6319da116467e40ef81de42e20f4c037074600fc3b48b9b072e0d9c27890891c3a387c1e881e9217247a492f86ff17ca430a278c6cd0a863452232c09304661c245048c2d185e119c2328c1f096a304a1acc7691fce42c4366807d086107ae0a5803f0d822e6c9ba94d3050a0d645ca822f03d511a62818cc883a701640e980590e0e124c3b4847d0c56142466e8cbf2b8233220e9c3a303a611a226ac543266912665778b012b822c5a23ec293260610b43ec953b23ea14f499a44698ed23c147a3881503ea150c2d388a9266910c60fa861722922f6a205c50908150b0e01f82c288171c1c01b944b24261f643eb83b123ea44ec251843126690f1e11f866c877b550478f43ab985a13e43be8777081e30143c38c2e84135b0c7848f0f0a0a08fc1048408857f02dc15f435f8a1a1b343c19238857f28dc78a42b1830e32da149c1330e0e4c0c38987d707625a52125c35f00aa3f620e9c5090e260ec4a4940fb87d203ea09cd3d51162282a088cb170302341a07dc1d3162d0166054805880bb08dc11f903a80b3016409c805d002a03ec05b937b07a604447a08f6b07f20e5c90d9379047e452c6234111a6f60f4c05b85f300ea0f9412580f7047e409c02d83f924364de417193db229604444b59388849742b49af96cb201503ee02e82bf0272016402e8015016e0f4c9bd8519078e05a42838f372b1211fc3968f2501f619340df416982d23cfa04dd2fd2041017602c813900ba2fc405b90771e7a36347b483f9072e486c04d82791ece52ac1d5405d80b204e41e3805d0b8a0fe41cb827929560ef41fc921b2b360e5c158859480bb02dc6b98f4107ca146402e8f3f047e0a4c79b83d110023c94421824b0a7a1bfca9580fb037e0d2ca0042938a3202dc28384332a620a4c43784790afe3bc40808f2480bb02dc6ef8ef100ba3cdc1e888011c423c94118916117fe3c5202ec0b70926141c219805d08f252221e3d07700b10ef602d83f905c60e5c04d89932d9d08162c3820522124e2a028ce0100a10eaeacd82b086ab00243f642a186b20d54150436b9e6e062e1f2818a800704b48e180030fe90bbe09b921107560252175ca371e250146028909685730f9400240598152016409c82b91e9a0bac091836b08fe4012175c13905723d3428c8d7b1af20164175958907ae50243968093085a50c477980b526f650747a393650a7a15a423e8f0485d70ae402c82eb06f23cd2175c0151e964dec17541bf8f5a1ec40df95ad05dd0ae602c813905720ef4ac4968c877b0ae402c813906d604cc85b436b87d2048c28c872f06b61eb43d887530eb24dec08084688573016400a813906d60f5c1de90cb047e4dec86293bb211e0fe490d937905720a549a743bdab12024c28983d728121cb43d39431077a4dec00a82e7006a5ca405a8035085a1f643e887d51032442c94b80d304de102cb2883c6881700547138fef283a15a49b2436b80b20054205836b00b2005409c937b02020de4173801526f60de424bc49706a30d4485a4497802a125c83083ec892f11e484683eb00aa12262199425291911a6ad6894e8817432c07b903286d7024c02c837906d64a6c3e8910b07db03dc1e3436b86f20daa1e3c8eb20350e0697e8fd886d700541b1d08d069b4cbc81842e79f2e0dac7d441018a320402141c71106c211e49fc883310ae220424441678dfe2e5a04dc519072e))) (q (ReplayFast.packedGroup 6 0x4dec07b901b277640b2088d37b0ed20c4c00a90c30d9a091c818823718b502fe02580a926f602fc1f881111e6a3c147a3826d1e2d04469bd80bf0222056e1c09088822323ac3ef8de501f700d4a25808d02663f9a05fc0151e96430c7f781f516ea40c203ec23f07ca039a037c86f102e0d1a02bcfe3099a425a025c057007e01643b4806f01520e5c03e804b017e5b945cd80fb07ca044205fc3d101521a14785946d017e3d9c11f850d02b6144c1ae415ba8da3d9c1cb87691eb605363a48792817f51b4286821f201203dc7e4404b80b201f403780a900ae0e5c3b480bf03a6030c02580fbaeae3d82025c05900ae01bc1cb807d17e202a43b480bf03a6030c0a680fb00950536bab90d281870e5c06140fb815214341f2840910ea47f443788831bca0e5c05f958711aa03ec193828e81f71da41cb81d300b60fe41c5844905c61ba413282a1050e1d748d282fd1a42061426d86ff27160584af281ef26923e0a025c05900de1da41cb804a817f143407d946d017e056a07dc39701f63c347b081f52eae0b0c5d740fb8a1a02fe1f2821f04b901f6037805717e200fc02c87691c4601f405f83d1174a5b9497191b921822e6c21a86cd137a4f3c863823f0193091c62d40bf80b2015c0548f49216614248179493006a08dc1d483b1147901f602c805700de02a47a48e23072e016c5f8803f0ed23fb4342807d07a22e9447d91b91e16157c299843504fa01c4348957902960a8c32681eb23d25a3c208407d80ae3fb403780a91e92512c3ec881900fa51b4863823f273a40ba03ec06f0152015c7a48fed0d0a01648598509072e016c8608f0b08da065c90b92fd076a08d4863838b0c8e137c664406f80ae00fc02c876900de02fc05480c90b662e6c05b8f3d2146143436692392eae3414b86807d030e2f6c1268cb4819302a402c806f00ae02dc79e80c786523f8205fc0a900b201bc02b80b71e7a42541f2944310de21b4ad988172216257c811407191aa08cc13f834f026209bc549817f17e501be02b908b00b201bc03885b3218200fc3b48b9b0d9a336c03d807d14c62f6c02a83eb2776431c05f8d050a26061c85d8cb525e60934aaa40bf937a388c5f8850308c642ec92f8cec80e3015c845806f00e2052c7f683d11c462fc401f8059017e0e8c5ca836f0a2626449d690ba817f00fc3b490c1173601e60fa859e80e3015c0548f4900b22354119834f180a23540bf8131153d01be0548057216603247a44057815203ec37f806f007e01643b480790b662e6c97183d100ae0e5c5d29379237219342ab84351a42468c3619323279e1a44379946b07f21d9410c82950b220e3a02bc057016e016407d87090dfe01bc01f876900f216cc5cd83d1029a052c8f48081018e05dc0c384112346271c603831b2cce070c0db81cf11f653e45eb8071086a312c05f829705365a720a6c0b70a1a1a5207dc05700b201bc03c83d101f6053402d839726f246e42ab8435036612d410481f92d9d0826393957904ea1b141c741b387a246e421a85b326f22e940a5803f0ed22e6c4df91e90c9a4c8c1228d21138e244c0e1831a829b02dc1f2850d081221bc8ea8a0b123a3c5207dc05900de00fc3b480790b662e6c97183d101f60e5c5d293792372155c21a92a50e7a12d433e86890de21bac17e89c10cd605d49e794732cce16441fc8301071d03ee02b805900de01e42d986d901f60446286946e81f702dc7928f3b069e0d7a077c23f25f1015e02c806f007e1da403c85b317360f4402b86ff0e12024c0a591e90102031c0bb81870822468c4e38c070636599c0e181b711f653e40388435036602fc14b89210eca18f45eb8f47029a4de484440c78ed213145c483a105b5020637f876909f21ddc3bd876d098a32d41d08d1e80af0164037803f0ed201e42d98b9b25c60f4402b9379237214f42ab8435010217f445d925d018e22fc6bc8d7b2af102061e893790a7a2e943b48093069e57e40f7938b02f206140c184c523260bf202bc20b00b201e403785b3007e1da45cd80fb01de0f440888513030a082425a836f2a0614f41538f4500ae0202153c5fd1176497445f42098ed2347440a86cd0299044601f87690b662e6c6838d0504122052077d2e30ed2024c1a781110a4a1cf437882a70a26061425a80ee854f32ac8d3817f070504461588d0681f70164037803f0ed201e42d98b9b022203ec105cf3504a2406a07dc14b09f200fc3b485b317360f4428180fb041235e46bd88151e8e3d149dd89bd278a497c7a542098b6608240a5803f0ed216cc5cd83d1185a0c3c18882fd029a336c03d807d11d21e3449e836727890536317902c81f734743be80fa8223024c1a784f925c61da407d873d0dd608c420740fb9a3a32dc233818314c901be03c805901f601bc38386ff0ed2044405b836b00b60e5c286814d01872f14061414d99921da4291841107f2137c1c540c385864e2a037c20b00b21da403c811101f601bc1cb80c32b961434156818503060a9c0a6953b0dd615ac39d42ada7160e5c02d82a7237254ec1da83bb0ad606c41c5873b22fe5c9c37884e8854f1abc8ad873a81871434061406f81f602dc10580590ed201e4088850d0186073cae586cd00de01ec66d41118746074a037c50d016e030c0e786cd185a1da418383152d9a148c274876b0932) (q (ReplayFast.packedGroup 6 0x486c1da937880a3024c02583970152016c01f801d007651b437483fb25d201e417181d900a23d248598d6f217611246ef8279295600f40a783372a1208cc5498fec80a351b40288f471e8618ac0408f05007a3d1423984fb1e2e1774073403d872e016c97483fb089209e4a55803c80a307641cb803f01161f643eb91f5227606ac267404b803a01cc9bd80570cca012c3b483a326f600fc01d80b700a202a41e885b311f60dbc29e855f0a9e10b405d80a5056a01c482d40a5816e3cfc6b980a5041901c615a81c31fc501463b4937b0db202a405b807100a2416c6eb905302f6520a038c0b721523cf484a823f0a0e19b2028c0b700a23cfc6b98f3702f65d02028c0b705de032484b80510002022c17b91308097024c039937b00ae1b641d18071015216cc47d82330abe09fc0878035018e012c04440c7a6f60e8c2d988fb01520074332810f007607f429e82b51c560652038c0a900ae01cc9bd80c700e201ca063d085023a3cd2038c05726f6024c0388f4b1e860f047a44071812601c485990c7026e0f82038c093023a384470690b511d601bc17b808a80af015c00e80730ca64dec1d180b700e202a42d980c720ee3c92063c03f07a20dbc21688fb0a7a02a405b80c71e7a07147a040c7816e05ac0638709054d05ae0e18fe480e30074329907707464dec05481e880af024c03983a326f600fc00e805701520f442d988fb06de08cc29e855f085a09fc038810fac0e3c12038c0930ca6043c02c80711fd9043e01a80890fb247d42fe870906fe3fc202bc07300ae007432980a926f63d0c33881d280af024c0ec801d00e6194c1d1937b00ae423c845847d2109015e04587d72276021c36c8055055e021c049810f00b21424219805680e701cc0b580a9016e0f9483b8f3f04b627b4203416b803a01cc33183d300f2024c0b580a90e5a147ca1881b7006a2de4173808d0fb220640dd908d2ca2406a0ddc03516f202343e8910b11d60d320b5c07302d602a40dbcf471e6a067e9dd8f4a82d70d44049813701161f4488583ed06c501ce00e8079002a1b6403981b7037602a41e880b71aee3c9479e8f3b02d6101c79c886f0fee202c0cf8f0303f253c477841bb802a01cc0db80a9016e3cdc7928f3d23f6141c437888323aa06ea0dbc073002a007403c8093036e02a41e88f471e6a35ec7a4816b1e8a4bcc42b880b033e3c140fc8ef3024e0a020b5c51f08fe214c53e86b9098205ac3cb823103bd07e6971851f07a200ec0428485287a50c421a871f250e4c24a358633096d06de0398015036e02a47a441b7812601cc0ec81b701523cd20ecc0a9250906de00e80730126005436c807901523d0c1a18f450a32377c3aa8ef308f21c4402a82830baa115c45888812c8a12a4253853d085a4ec4a7c885f2f06054e3f396a680e741dc00e807900e6054a0cfc54329ad01ce049801500e608a484590bb00aa00d40989331128d01ce04980150db206dc098808b0fa2067c28f83d1000a01cc0fc86ff0e1e1c0ca18847b03b20cf484341d9806a2154885836100aa44444a3837b06fa08ec5188fa3087e15c405a81d90f6507e600287d923ea17f42fc85270bb6406c3e8885522161f648fe911125e628c426494f5047a08ec70a90b90b3a10fc221854104b106de0498131006a02243e8885522161f6440891fd23ea147c1e8801500e606dc0fc85fd0dfe50c423d898f049507e697990890a863f620f5c7110fb21f5c8fa913b2df64aaa0a9c015010e0abc049801d00f204dc04587d10fae215489d8153002a422c25292f3217506ae09b964525fe06aa0f4c0b71e8207a479e41d381261d047a48f4d07d208cc388834f24f9073e03788be838700d41bf41b79fd242e44c790ba80f701ec0c44169802a04861eb872d0a3e00ec11295892a7a1cdc603935109061204ad787ab0d82159a01ec05b07f60b8c01e825e8223091c1178be881d740b47e092fd2061032e13781310195039e38886252555038e1f294bf08e62e3c43640c9811201463e8910b0fb223148fe8dff00a24252061c06f011102fe05b82bf1e79020613781f50a86182a03ec015047e08dc81840798cd20054333406f8fb209ec3e84059802a194c864404b8576422a00ec01d00960f4c9bc801500b21da49bd839726be02a41bc8ba5018601bcac4851304560eac60f406f81d60f4c3b4864d01c5015e04983e92d69007602585f300f201d400a80590ed20f9405b80a900ae007403785110a26020403e850d02d1020605b8f3f0b62416a037d277085a4dec3b48313016e02a4286806f047e0f1c79d86cd019101be05b8f3f1246425a02bc04b002a01643b4937b00f202dc05483e5007e015c5cd8447047e02040378f3b1e063c940fa850d12a501be1f280b70152111c11f80e680af02dc9bd8057017e044479b806f2a7d044611f921701ee0e1205fc0b721263cec266815e80af02dc02b8f3e80f3012c02c937b017e02a403c85110222024c11f834f253a0c3203cc04b26f602fc01f80590ed22e6c054801500f208fc04081210125020600a876907a6562439c814b048e0ffc62e80e312d60f7c040833282430164025801526f61da405f803f173601e411f8121103e2074405910b11d644c48448fd9001600040fa962480f3430c03c8fee817f012c9bd8059017e02a4088830d0367) (ReplayFast.packedGroup 6 0xc03e805b00f20404036803b0cc600f4034406d816e3cdc4f88ef080b701f400180250152007401d809500b60e5c1bc81970cc601b4974843b013615d47a9409b87ca026c4f98ef6813713f4a5f886d10ce50b40ab8efb146e055c7764095804a02a403e8003012a0054b61801d00f200ec1c380b71e723cdca5f89f310de3bc440b80dd068d0256054807d017e000a03ec01d00f2009403e8663000602a405b80952b1204840288899088e03dc04d8fbe812b007403e866306f2000c05b801d00f200940548095020203aa04ac003016e007403e866300f20094054803b1132029c06e876b0129029e05b80a70a025b2c7ee40a7816e3e24bae8fda80fb007403c8025014e01f403dc35b00760f440a58731057a537c39b826b0786120c21a851f07a250c42e3807a80fb000c0538015003a01e4012803b018e00f4036807d0532186203ecdf3017501b61cb805b25d245fc01f806d00f9031e00180b7003a01e405480c71bbe03ae3b582f4818f000c00a80b707ca031c84a88f12139031e00180b7108e075a053c0250152007403c801500e6029c034c05b07f60b8c034407386b601ca053c003016e37cc9cb8fda80af08d42b7812e80070074054805700063cd47a380a70cc63d2c1e9935f26f23c1429e81f5007226e478b40a78006009405480571e6a007403c80511af600ec00a8f4900d200f478b8f45014e3bcc13387fe80d30fec90d85890c620e5c02d92e906b600fc01d81972e86146422283b72f061c84385806911b60b2419b405187a22e9439b400380ae0074001866300a24d7c0d9908c80a3007403c80250006198c1e9805700a256243018737174a423484382e716f208fca684051803a000c331805706f2056c846400380ae007403c8025002a000c1e8873704d62e94038400380a2005402b8025003a01e41ad803f0076000c28c8ddf0eaa00f484590851f2e406c128812d046e1bfc04587fd0f561f640f795ad23ea206495191188007009400a801d00ae014403c835b007e01c402d839707f64ba490d8631000642ec857902b04a217742ae86ff093e13e48fb87ab0a7a5cfc1b9400380ae005400e802500a200ec053858507de001485980031f4d029e054803f043a016c1cb92e900da45fc03ecf33066d01ce1e8814b0e62147ca1880ea80a301f400a8057004a007403c835b007e00ec02885190eaa0ff403980a700b60e5c974921b05c6162422293ab2e861c841dd97830f5600ac0b882c31451029e8458fd92036063c176407387fa005402b803f211201cc1cb921b0b120eec49a407387fa007403c87550a32005402b802506b600fc01d90891c3e016c1cb92e91e16486c22283b70b121c2c3908073066d01f600a80570996065c038c6372115015e05480571e8e067c01280a900ae007403c807107a21cc428f943104d63bcc78b8f450882055c11b831d29e901c602b80a907d6015400a8f49003a01e47a180711e8a14646ef87551de611e478b931b046e1f7c42b80a729ea054408240718152015c00a85ab1e91015e03e8025003a015c33180712b1242e49dd90bc80e3007402b8663018e0ddc24b82e680af01f400e8079004a005403883d11002015a03ec01d01fe198c063837700fa0b9c5bc80b5239503fe06384cb004a007403c835b015200ec00a807107a2052c39882bd29be1cdc28f84350786120c2e380eb00f74c24b7084b700f6236c8f585b681d7086c11787ab05820c82063c01d00f2009401d80a5018e0374038866281bb029409e835b0e5e49dc2b4822503963044ad7832102c202e413940c7804a007403c80a500e203ac453823701ee485c7f740a587a2151a038c01d00f202940388ddf16f21292028c01500a102960438377002a0abc26580818bc61612038c01500af06f485d4051a17609dc85c400382ae000a025d37b28da015a012c04b00a20e5c02d801d07a22e9447d802500e246e402b8079086a4d7c802855302f24874879921b071e0c641fc837480a3012c028837900af0e5c01f801d0076198c3328057271603fc04086c50b5208149bc8373076a0edc29894ab22d102061cb805b24360e3c18c80dc80a3014402580a9003a00ec00a946d07f601e490d86310c6a020446a82eb057237cc80840818152020401e8231014a031c7a98f5b0866275a063c575072e031c0368eef029e2a62036c20728da0e5c02d92e922fe0fec17186e9007e021419c81b126f20dcc1db806d22b6113414b96c0818f0e5c02d92e9007e4e2c19b8185030605e40b8916921e20d24250867903d902961f28397007e029430c8e4b0a02478a052c0a501770ae4423903481030fec90d858900b60b8c1cb92e90dd251b4054803f032e08ccba185191bbe09e42249783029e52ac1ab83372a120b0c54a82df11b50146025809301020142052c13701161f643eb91f5227606aa040c39700b600741e88ba511f646e421b8435004a01c403c86630a3e4d7c39690050c12154c2a8864d02f22fec90e917900e70b0c3d5407187a246e421a839711f6016c02b85a927160e3c07f93ec804b0f448dc8435086e2e9402d803f003a00eca3683fb00f2486c171851f0c5a162431893cf0d220094013871f0dfa0c8caee87aa80a3012c1bc809300960e5c054805b003a014433182b30466015c9c5817903b22a6202bc5b50b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x380c84b87a1016e017420080151c06425c4498fe2812b100400a80b700ba025484b8df31e7d025602e80b7012a3cdc283818c812b0f8c05b97191be64072036c0b72afe3c54b8a8f0280bb01d404a805d1ac601b4b8b80c729362354750812f1dba1404509840d1cf627b40ce8ee8818f017404a806d00ea04bc76e8501018e3ba407d811c825f5c5c04a805d00da358c03a80c702ee3ba2038d1411d4101b602e80952e2e04bc76a813d1dba01b41f28071035e235209ec05d012a5c5c0978ed507ca04f4774850723f601c4437843313e623544418e7b026a377c24a8eea827b017404a8ed52e8227b4750412f80ba02540638ee92e2e3b5403a80250a0e0476771840d297621d48fe93491d41031e04a805d05e23a8205fc5832f3a194c08e802280bb025403a805d2e2e100400a93e3048e5dbc05f829d1d4608dc06340bfa7c604bc05f8e8b027a530205fc23f07ca058405f8201272627b426840bf88020054123976f017e3a7a0b0c12f08020054123976f1db602fe0fa80c680bb100400a80952e2e02fc9ca813b00ba05ac0648ed71d3627b4206405d88024e5409d804112d2089c1ed8083002a0fe4198824705c205ac7558e751d3601740b0416b82d627c473e416ba89221bc44189ed02d502fe04a971708020054bb780be8227044c76b40bf817e0a7475183e5046e582205fc3e3047e0bc474080bf1d3d05065ba8ea280e30f540a080711cf505ae27f8e6c82273a249bb8e9b021f063cb8940bf83ea582204ac16b2e2e043c04a96e507ca044c5aa83e529362354b7280751b9e411c0ce81ff006223dc7c180bf03ee4102089c3e516aa411c3ce904c812b5c5c087816b00ea02549be82130092044c92582371b9e3f240bb94b316be4102089c401048e198c5b79575022505de0418402812b5c5c087816b00ea03ec07f89a300920252087c16b07ca05dc5aa8621080237a4087417780920f945aa976d2099031e9f1976f042610040218969002a2dbc333872d020a052428f8b7314fe031c5b48b6105f210720b5c401002a5c5cbb781a3295a08fc11b904882d313940c44161859e2f9a04ac09521c104761fe811c82b708e493d820109a64e4a09ec9ed1d0104de2b788c0824339647298121294904be2008015020b0f5c04183f908fe0f242f483310292144c8028805244a0412036c06d1da9032628380c882435ae40938e5280fb011c03e411d8eaa194c320410b87b205248f4906b0a2611fc04183fd244a262408586b8821f40e400a903a82170f64041944d0bda0fec0a4906b0a2647a43738989088a2722082c4450dcd04060c7911d251d03fe021971d01060fe423f946b072a43d4a43854f0be2052428986ed054503ee1e8889505520e5400b801f0d8e0dbc92f85c281d7052c9e240dd816e3afa064c5011da1031e13f84370d6902fe82780f92d6e214a05dc3550fa902ce9b680a788820b1a04dc1632ccd025696594c0811345dc2e64081a06e090486a407fa2fe1134246811a80fb10ec03dd10b10ce028c26b82352c2d01ce6b78eba80e348dc27f406d89fa3b72034c3952db2156cb9f85d280b30b7437c81e680970e9408590f4807f45946634025872a43d42a7948707aa020c15485c3038209d200ec7690ca6008a001c01d004a000c025803d26f600ec1e883a311f6157c2a785bb00a2199401d83d1074623ec2a7803f06de10d402d855f0b7601440a5937b015201641f280b700d251bc79e972f04b501a605b84f90a1a382c5ca405b829611fc8f4851307fa4894abc4059a6f602a402c80711e6901662d9937b0152016478282c51e91016602d83a3007e0f441b7843511f6153c2af814b26f600ec02c8e232176140c9608b950d2211042488fa702ee0b6202dc3a311f614f401a80890fb247d488c87d122164f4c6e28151074600fc1e8836f086a23ec2a7855f00764b0434882d91ef6055c815405186b61cc439b851f0f561b0c960403d807a000c025937b0152014412d80b71e6e0ebc79e40518006009401e805100964dec0548f491e6a3d0c78b836107d6177402d8f4d0e0e4c8409c88b108f244fc779891b24b1016e01e80250152000c0258f3500a20fac02a8f171e864dec7a48101105a3bca01ec003009600f49bd8df3016e062c84a403d8006012c1d1937b003a016c8459085007a4f04216901b01ee0a4c8468653211d00f6001937b0096422c1d1801d1fb200f4329840b211d016e001804b26f6007402d8653016610ba02dc0a900064dec02d804b055e0e8c9e0842d0556178c149902e80b7000c9bd804b01f61f4488588eb085e000c9bd80fb0fb247d401a86390152012c157801d0006194c9bd902f0006012c1d1937b015200fc02d853d06e610b414982aa80b74cd415540518006012c9bd80a900a2016c12d80b71e72078479e405b803a000c9bd804b00a20f9402d8653016e01a401a80c880d3014405b800300964dec03481d7060901a6423805080b74344a3740518006012c9bd80a900a201fc7a440518152000c9bd804b055e0204038403da1163f6415d944a80070094054801d00f2000c03e803d07a21cc428f943104d6014402d801502d25b0c05b8f391e763bc47818447047e0d9202dc03d003a01e401280a90cc601ec039403d80fa000c00e8079004a02a402d810100da0de400e80250152) (ReplayFast.packedGroup 6 0x144767419780a2351a0cac0511fd1064e0288e86831b01447e0418b80a23f9a0bdc0511e0905ae0288fee82cb01446d5416180a23d1a089c0511af50426028810f1cba01241f88108821f02bc0014041821e010408980ad0287397c02483f1259e1f14885846b0145043e02080ad021d04f632e82fa821f0104089810f0243268c731410f821e0e4c3ce81212702395403e8e56824308fc08783f30a3a0f341c9841b007618841c486c70cc2399409e8e6102864b8c02292b50aae4b04a8f8737086a0484b42844c828708fc31082131caa07d42a181b916ce2eac023957a827b09ac123964e821f04bc0878e62825f4eec091c79d1cb5044e0578040821f3cec07c803125ee1f14ab0810e809f013c7fd410f9db23d62020c0510082000c4d18ec48083014408780a90082268c764404180a20524310811300824e54a4d80970cc6024c123823f07e2048c02496a2824701440a480a91d963a649f88ab1103a049cb0e8e7306960d3c17482f3004630ec61b906b02c60c0caa140bb80a202ea089c05101521d6caba8051015202ee743807d1d31002e0dc8253001602ec40f410f80a23d1c02880030f3a3972084d2cf0f8a442c08480a2821b1c341ce410984823c5a080c24909d9038e366806a81ab3c3406a8e5480d707ec2a1806b19e6169a064c50f079a0fd423f957709da05948df925501d614949d140a187b2121405040bb901606a205bc433095502ae1378479016a165a050c14309890146028840100050266a1881be80fb07d4087406f800a3a5a02ecd531aa2073a028c4012e4a014202bc0051d45014602880bb016e396c69e8d4100ae01bc75c805d02ee01f2037c50700bb02dc05d820300b9015e1ea80bb016e34ec02e8ec10bae01bc75c805709f2052431185f90dfe026403ec5011d7501be05b80bb1d8234ec02e89dd1d4e088c74b881b1d09015e05b80bb1d82577c204886f10ea475440b91fd118a01bc74b40518176015c0288e610a02015c02880bb0156017203ac3fb0552160c03e889480a3014428080bb0b7a0172028c05d01760f9420488750f7a47f4437880b23aa21b4b97807500a2031c1fd83771d3a34dc6998e9f014204bc4c78e81033a043473640a180ba5cbc05d8d351a62526c74081230a8607d41d885d50bb2176c2fe81a704a61a7c11a823b0141014603a83d500ba17cc20080c9029246bc28680230076198c332839527be283487a854f00a1032605d83e500ba1024b97887510da231406440d9a216488a064d10b1d46488c74e406f80ba08e4a9691232bda094c2ce806e80eb02ec0648074814318842d1856f0afa192c44f8747115610f48dd407580ba02ec1f2840910da442c43a91fd10de202c8ea972f01c603646998e9d1a6234d403a8e95004a088c74f8e810a8607d499a81a704ae094c152832504760d4c42788072b56056405040e38176032402e972f0176017474e8ea301c63a6a02bc0bb00ba015c51b8e5681575cbc72b40578226020c1fc80bb00ba17cc055847f0212015c27c9225027a088c97197a9020104f604183d5289a17b42f9821320d605dc994803b1a5a185c6ab4057822602ac08480bb00ba17cc02b82232e5e34cc085410981760e5444a802521ea011c08440ab817601740b080aa821334cc29e8108815702ac111813c81b302ec06c805c8157044c05580bb00ba015c2838e891da64ddc0da8e9a80af02ec02e83e52e5e10247408e9f10de21d48ea91fd0f7a015a089c3d501060fe402e811308fe05248f483c90dfe17542fc91f510ea52f2089c113044602ec02e813d02c3141c530413d81760174206886f11064754097821101b104be05d805d2e5e3a52089c0bb027a04bc2838112825f02ec02e812f2e5e3a7c2a18e80827b02ec02e839521ea14f409785071dae352c421412f81760174206886f23aa44644598ea280af166402e84010a8607d409185a304a6175402b4123a1f6017208ec1490106042c83591e924820a1401d898902ea1b6c0ae410980ba0f945ac410187f611fcaa78f99088a272429240dd80624a4c946405f8426017a063c2a92ad603ea062c1f32ada3c6205dc3e52902101a028c5bb00a208b2055c04307aa00941ca80ab06dd02568ad84390be210841e4406fa232282c34d8a2b2bda064c037407580ba1024437888323aa0842037c1090af101b6037923280bb017403680dd016e100400a806d00ba577c03a80bb272a350416a8eb9024615a428381dd08f204ec738407580da0174742805d00da01d475e81f508020054760810f1d2d01d6036805d0176010c6a08401002a3b0403a855b198e025475c9479283a3a9c32c8e97149e3b0a04ac06d00ba100400a8ec12bbe520c4378817012902ee200801500da017476095df1cb65c6474b4095a2463a5a036c06d016e0174062406d816e01742008015012a01b405d804327c651e47f18031090e07cc0809024817701b404a80b700ba4f8c435822080db02542008015016e017403a806d1e7e02ecac090a4817700bc2008015016e38242ad87c901f23f8c20292e324ee2f84216905b2466479c09880ba80db025402e8401018e4b6403640c787c6025405b805d00ea156c036840525c6031c5f090670cb25dac7928f411e2a1434206834f0472563a063c3e31aee5c646de40958802005405b805d012a)) (q (ReplayFast.packedGroup 6 0x21ac72d405388e60d849b680531cc903564358e6080bf148484f4013809a00f4057821310d618847308e6308e613ec11f81f50026399402f85211cd21d2406c8e5b07260e2415e843b026d017e730862117962da432e95c71cd21d245e8401383ea0fc42a193d7000f001c009404d807a0fc4784847309f602bc72a929f0fc21f8c42c889126da3c0c1f98393009a017c7ca9451002e14841c596c51185017e1c980d50ade0af2026c21326fa2ea401bc41900bd00b606580090a2e02bc1fa804d0f824d5c0a18197005a21ac01b839f07e208fca2587d90fa22314885913111d6011c04c838d0ade189c1d885d70a723baa016c51707ea4d5c05783f105860b14747802d05760ad20cbc14307ea145c9ab87c1015e065c4358200850711e40b7888b094508ce1e5841b131a3334a3986070e761abc4b0420187e2399473485d7264222c48858869171e4f3483784712825065e1fa851726ae1f040578e551e1a3c4494f87070fbe47545058f008287145c1fa9357015e00f403680c3806e21ac061404d819602bc0a1804d032e21ac05780f725fa3a7a0cbc0af028a03dc740404d815e084c28b8197040221ac1fa80af0a2e0f2c731823f03ea08cc72d83932a22106c73485090d9a2f344a28b692b9645441989433009908ce9dd8e628403084c72a937d04020e4ca888ba90a123c420cbc0af032e21ac0578e650002398a0cbc9a31ca9050e004803d028621ac97e8ed282873a2405dc02f0175030e76a8d4f1a96030a036cff71b6636bc0368e88823f35bc76d41119d724be476a40d987e2557422096d6814f398c7ac8f3b26da10cc07c84fb014d034e25493b1094d032e00480cb0006034c98187d12216036494f9113020b000c0eb40d9a53e064a069c18b10d6068a033c71110e6019a065c17b0006050a04ccebf1a7e34ec061405da7763afa020c151005e4cfa007c24d045e58c410140099346124c02080350196043c04c81050a3a0174004800f0cb6156c9ab87390615003e310823f073e0442004c39f079a1884004865b0ab6038c9ab830b011e10dc21a83f3097a1cb48d4827f08962aec2948ea719ee187a004c03511aa08cc098826f18a6003c3e887d522164a5c898800901a6118c605405da8961f643e888c522160fc483780d9279a1d1c159805c820b0e7c1e68621058a147432d855b01c61c6c20d830b086a0fcc396844b2352047a065c10f0132124c020803513460fc40c9819704f20a0c14080c3047e092c0658093029656245bf8104819704c49ae81d6801f314c3ec87d510224a5c1688905001e032a04cc4930082043c04c815f10d600dc6ac8d5503ba147411f80c31dc60b1c75795892cd63b6c5bc94d11cf10b1e098935d1d3d02ee9be868e81331e742498041021e02ec16392fd047e147404c95892cd63a2c5bc94a51cd5026628e83cd1d064a741a5834f1d261cb432e8098858f1e7401a82c511ea01f475042c59d1e34bc69580c281770fc405d82c381f208fc30040cb806e032a160c3cf002903760ff80dc857f01141c483932a3e11146f792b4857b0fcc1c6975f002e547a15dc53d09350ae6120912e85670544abb42b187e60e4c95a80450712547c2ab841f089a0a6c2c894ae854f25944b3845d120d08060af93bb1e05038e1cf855b12c1002e01980e2800307d400580010371002e0fa823f0015050e435825e807b01040a180ad007a268c0d141438082050c02080af04510536add87e8820b067c0a682108083010408782a7015a041208fce8b1d0a33dc749410593460fc40a4827905020414108811f272a2dfc0c9819f047e05363a4820103ad047e1088621047e0aac0d98395023e147c0cf86650299047e1ca828104f2047c0cf866508d1047e0a483d927be047c8d7873704590416140827902921884158824b020a56245bf81b30126067c11f97a08563188415880ff03650ac61ec814923d21bfc2eb91d911d50a9e02082a70211040608084ee854f043c4d182a6855f05b4abb42ad9db24e3a153c51d079a18841538e610556396c1f98399250239a43a48503131a0f7c66742abacde23aa153c51d07ea4d5c1fa847f047e147473282a11cb60e6483c862102210a862eb823f00aa23acaad87e10e8e2164a7b84ec80a301443ad429980a2205214bc0512f490a560289786851f01446cb428380a2350a140c0511a8909f602890c684f70144861427980a2352213bc0511c45024e028809284e701447a5426d80a23d22133c0511c3109960288e1484bf014472e425d80a23bca12dc0511e2d09660288f4c84a70144715425180a2386a126c0512181092e0288eca849301447f6424580a2422a11cc051205d08be02890ba845301447a1422580a242ca110c0512161087e02890b6843b0144857421b80a23d1210cc051217d08460288ec6841b014485e420b80a23b32104c0512169081e0288fa4840b01447bd420380a23e9a0fec0511f5107e60288f7083db01446cc41e980a23e8a0f3c0511f4107860288e7283bf01447cb41dd80a23b220ecc0512171075e0288e9883a701446df41cf80a240a20e5c05120350716028902a8387014481641bf80a240ca0dec051206106ee0288dc2836f014484641b580a2421a0d9c0511d6d06c60288fd8835f014484441ab80a23cd20d4c0512109068e0288ec4833f) (q (ReplayFast.packedGroup 6 0x2c0bd804501b25d5c4de8a63074a05f40b983fb169612cc0ab9503177e09749848745084e272a155c3ef022603e40189561267e06ac0ab83fb04ba09561e88085287a08fc2f6806082db08dc50582550dfe0d2c92240db90a605b406d42a38baa23ba150c50325910a7e5e5914d1a090a2676c87c52a190a0e41e8ef084ff0f34a26409b8a2e0f34bb18e9f000a08dc93482cd013639e49268eaf029659648f44197832e3a6a13ac657016f0fdc05b426383821cea130c0350c71066e0ff819a8483012404440f381e610b4231831e847f021424283c8842b00541e780810bce03c418a861484030a242d6887683df10840cc41e589ba138c51f41cd842a187a0e4d051152906e622986bf28a506761308263030e0c6a0ccd519085210e20cbce5f0c5e3ae20add37d046e2dac946415383be0814b8081f882870bfc55040db88fe036a09ec70714c90196024803103e626d4032411b8236426a097c50f08fe113cabb411b9eb218bc81f410d87b212141e485ed00c20a7c94340e7a8e604ba05bc7550a2a1d849a183c310be054c2794087a56a14f496b8ea280fb0e4c1e5951f021a0dc201ed05104fe1adc663400da6124ad2004c0b7241a13d2000c00901ce268c001803d001a000412f8211047e01f49ca813b1302078203ec00d0006064c0eb807d0bbe0774521976f036500f601e8009810e0022006c00d01cf02b400440958a3a0f3420d400d80060024043803d0002003411180931346188411f8211049611cc27d85d72c420254458866310d24b54011400d80020024043803d001a01240dc81f3032a0924184818c801b0024043803d00020fc4108824b0326075c184800d02b502562eb83f101ce58bc2168361290e0e540d9402d8abe153c04a4001801202b400080091ee6268c11f8009000204f40498087007a124c3108433026a00b40f08163091604ec08d9395048e02f40c98aa904de10e435b8aa2805b024c05a959503ad000600480ad001204f426583d50286024c0a3956900024a7c3ef87e523aa205c8fe88c5005a09248918238805b08fc2eb906f0bf2562c12a945f239e5472000c3f10496064c0eb85d700021b84521802d03ba15bc0d9804707f248020a1c9a30012021c01e813d0496588445888b7221621a489d906f0e8e050c1fc88eb0365050e3888433026a02dc25484f908e211e4279816303c100ce2a1803303f657ea09ec0a9001101ee1f7807a80d700cc0354137adda0672097c0450a6901ce25c8072824700c4a0b41218a56212202cc68700b104461c982bc82130f0c15b410385825152080c48d085503de24e801481e31d9c00a40ef8f360052065c2c12259026689b80148103194400a4073897617fa030c437164901761f388e680b319f4498404f884603c2004c00900c202c483c8621009e0ac402c973901964eec04c808100e6017204cd0790c420ac4b9c80cb129615a497184050131032e06582ab13463af2065c9a31db5026611f93bb0102350475d8be11d4e528494e8e71069e04fc09e8ec280b302bc31090790562268c04c805905563b6a04cd3bb00b202060178560809f41e431080af009e124c034814501ee3a7c9dd8e96809f02bc28b804f0102268c83c9381072601749c09079129649dc2b483f507961884971847f080a489483384170c2a1c8c0808717096d020683c86210a2e0fd41e5866108360e4c05789a3019611fc02c93bb05423b8a02cc0350131013e05783f50a2e41e40278569270249dc4a5865d072601644d1805d9d724eec769405988fe4d94912941c809f02bc1fa8517079641e40228059050a19ec01d87010db6106c118839303ca013a02cc9a3015e145c83c80450c42016495a92bb0a7a155c02e838900d209d423f871f0ea60abc1514059815e0fd428b83cb20f201141c980cb00ba4b8c23f826b0a7a4894a558231152e016421a8081004e0664a3586910e3e1bcc1cd83be80bb0ad402e8ee281c351cc39d40d99fae452454b40cb9d723b54769965b1d3502060e4935b0399013e31080cb0482020474d804f20390336070810281970fc403b81111da502c600180b08187072cb7281ce80c30024084806127020e4c83c9739025e048205dc47900db4c7478e4061a0f200f4249862100c201b41588f3b015e048a030d07900c101b683c8621015e01a40918f3a80d341e415f4061815e01849dd8f6080c3268c0778e6280a73d9477c84330a121c1c1414011886603e4008404d89ea04d445888b5227e4a5cb7140118e2204d42548881110a20cc94b8011019900b61f882b8802733744c994730e7653ac2af836c8013032c004802d00260134057805300c235bc057839f01863e54071865b002e03644358eb911d628943ef4061847e0fc407b80771d39014e0298d6f073e3a240368049005e4a7c7ca865b0fc2005c8ed885926da03e47ed806507e60e2c0f7806880a703dc7e2404d8012032c016801307e208fc057804d01ee4bf403b8e9e809b03dc05d8e80802700f40268013073e02bc0298f9501c6196c00b806101b30fcc1c6838b01ab161c99e80690516083a030c03d00a6038c8ad865b0c4203544c884fb00c21d7c4358e5b1cd211044074061847e0e7c3108521048e3102029c23f00a60fcc02f80d510d6399473485d700c1014ea6780d501b244c48de805281b3) (ReplayFast.packedGroup 6 0x1d43a6400f801a0014117800f006f5584122401383fe030411b8238801f0034002826d001e0514112400f87f60934017822f07de2fc413b83d1002609240fd800f298e0214242813f04aa08fc0a884b30172131c2f6807f020255e49d4807280270fbc00993670405004e97183d107f62fc413b8085090a04fc11f8059279e17b403780f9084e01040e8400d800a003400980af1db9004e00683f7000a004c32a839f012a02bc02e8e64802700140068013006e017c05792f310ae217c6f288170fce01c202fc0af1d7d00de1e5810f0726357c77194971dd6140c366803700bb35bc76a403787960e4ca4b821b021e147403094bb04262f32009c0af1cc900360028003049500160098037001a1664002805d0092017c83c92330fa21f5488591db00ee444494581e280ef4a2c7ee405f800206d4133826507d648cca8280770fb21f4407e80f5047a08ec8fa8855106213244518268800b003401b801307de017c00292330fa221549b6807b07ee19541cf8095077101ee02f8013006e48cc3e8885526da0fbc00281ca80df4b8c4e5869080bf003401b801300be0fdc32a839f012a02bc6b7819680bf0fbc00980050209003601b8013001a017c8ee811a80bf004c01b800d00bb01740578ebb0c5e3a7202ec0030421003601b801307de0014006923323ba1f4442a936d20410036009803700be0fbc002807b001a02bc02e805508820dec42b8de528963a0202ec3ef00dd00361f78005015e3a5c2208055008a13ec23983cb07ee0fbc979805d10ae216c42f85d51bca22443f3808b09ae028c5bc8747046a374c0428ead0c9653141e486570a6e123424786f7001a104c05f407b802600dc02f83ef000a01ec057819680f702bc03d80b2817f330c8cb8cf081673a5c0d08e6c80f702bc4a18d37008d017e1f780050006075c91991dd0fa258d40d7404787ee147412a403780260fec087803700da031c1ca82a90b862db4ab5930d0a7a011c108821d24661f648fa9335017e0862023c5c3261a14f4154956b07f60e545b6979d27822254023843b0b06031c036810f07de017c91980770fa208d443381210c96194c3a393ff21a2234a02fc1a3032611cc27d944b00f61f4201bc10f002600dc05983cb0726525c062805f246647743ec87d721be47d489d85090e0e4cd4990853d07624f0ca47405f9db63b840708e8b00be512a070c0452a3e10b414940c5821e02cc5a6839307f62db40878ed11db614741148b791d3a177496b93fd0a7a4ad474540b383b24774108405fa202135201bc0371ade004a01bc0b1006e0fbc009800500be48cc3e8910b25d6477481b83fb07262db428e82291f01017e1f780050436043c7528e9f0a060fbc0028393021e0fec366805f007602cc10980c526ee10645e640c587f60e4c5b6851d04522f340fa857681673a6c030c3fb07262db428e811280bf025474d4037806e0f2c1c99496806f0fbc009810f000a075c8ee81c2802703ec1fb83cb00c200dc32a839f00be106c05980131ebd02ce07d8037015e01b41cf83f70796195420d806100be41e4a6780131e8239a44e98f108027124c383801280db160c088403781f600dc7ac81ab006e3d64030849301f60f2c1fb8393015e525c7308f5f00924a84383825d01c23c2201bc06107de11cc01b80c5299e01b40308037018a05cc12c80b304b5097626a911b2515096e72d8e691caa4bcc8e384d484b3018401b80c502e6533c27d83ef092603ec1fb825903fe55b479187070d9a038420b8415053d096623983ef1cb639a41b081398e0e04e472b4173806e0314a67806108e60fbc98e8f1d00c211cc07d8521006e0314a6783ef09f6195c98e8e5703fe2f2c372845119e2110478a40c5815e03ea01bc06109f6124c07d83cb07ee0e4ca4b80af018a05cc3838259006e08ca12cc393008a4ad4a8f853d085a197a0b9c47300920fbc98e83cb292e3c8a070c3cb01b24ad44468ce10ad60382062c4fb08e639a43838433094622248fa963e80c303ec1fb80610caa0e7c83c80951e0e02bc7a78e5f07de0124062406181f601847ac8f4f02e606ae79c83eb00aa02bc73081ff2ada3c6a0b9cf5907960e4c08794971cc23d7c02481ff01f24b3c950806b0f9a3c243de8f9d2dc1018607d83ef015e05cc03081ab1e6e4db442f87e72e163c620d5c0fb07ee14741f781ab045200c407c9561050508a64a18254835755846bb4061815e05cc1e5839300c2525c0d5821b9fae4524a4741ab9eae3d440bed75702f7106415040618a3a0fdc1c98b6d012a00ec12a851b00c2084c018937d07de531c5d481570a063bfa030c03b0726146c1fb8b6d008a5b842ab951f086a018400f898d111a0e341c5850308ce18d48788573141d05ce1fb8e5f1a4a348c28e82551ca605cc0d08e5a82e714746918e631a4a0fdc1c9851b012a39a428186cd02263954109854303ea2f34b9d8bc682270e4c28d83cb07ee0114b7080d90aae547c4d6806081f7086c001825f009203ec114830904b503ee001825f2bee086c07d800304be57dc10d81130a3e0aaa089d5f7000601e408941618bba484a059d793086603e4053816101663d020b0c3a7262611ba07dc0fb2ac206aa089c25902c20a6412f80490436140c1e880f90016044c0bd80d91a09044e12f816104b20a6402483d10226)))) (q (q (ReplayFast.packedGroup 6 0x1400380430292025c01d822d07de024c1ea804900c6008406c80790046035c1a7813703b60e94bab81c28043010c0a48097045a121405c87690a3e008c8c380a1086a0cfc3cb879f089a00840208171146a0e941fd82e3026d01060508149090a02e4af98189255222ba01dc943000a001c11180a5006a00e60e2910f032900d60028043000e0fbc01a8025006f00dc07c956100ca072a01bd561036100d602480630426014403c8b9b004655b45ed86cd038500ceab081de801f079c10382050e2200ca006c7090e22087a003c005000e000c1088281004a003a003c005001a08440ee83ef006a068c239803700a2064c2a1800727b2075a01bc2230126075c27a82d7116100d61f7803503c2055c01b805127ea08dc0eb4037a936024c50981d6806b077401a80510326150c01c940703ad00d613c8137001f075c4fc81b2801b02a4002c00d007602c402c8004801b00ec05880050a2e00d40078037001a3d8477d8f3d03fe0a243a78f52807702c40028517006a02bc0078037001a3afc73280af16f24cbc75040378162001428b8035001e00341e580af07265d1410d804700823ed4874803b006e434a01dc0050162003428b8035001e01047da83cb015e0e4cba2821b07fa106c01d804700a600bc5bc80f9208e019411b815f011a011495a87d12a3e155cadd843500b62352020c00501620f2c0578517006a003c1c997450436011c029802f00921ba400681ff24421f1c3e68de523fa4d24020806f21b65cac7dd404187965d14020904e80a7001405883cb015e145c01a800f07265d1410d83fd083600ec0238b6d0dd200347718e7b1dd61b3402980371da9014e05783cb1c42090c5bc8ea100ba08dc1188bec808f1ba47328f6100de3da201ac3cb2ec9003e00280b1001a003c01a804700a6017c030806724661f5c89d87d523b61f4442a802f2a0a01c4383973d02c23e02038c02f214e3edc1f59477203204b423c845d2915019e849862f206d018602391dd00a5017e01780490cae02dc91991dd2a0a1f543eb90931f36476c89d806710e6059c82b40538162001400780af006a00340238053032e2de4383850901161f643eb91f522764b4c9904053815e0184057865704ea3ae4099808b0fb247d48fe816d1d2d011e01a800f000a02c400680af299e011c79d8f511df20fac05d404780be00141fe80b10a2e003c023805303fe1b3425680711e31002e07c800a80e31c1c2848233232e0a7a02fc053000a02c40578035299e003c0068f411eae3bfc1f58479263a3c8a029c047000a02c401a827500bd011e00280b1015e00d4007800d1cbe394c72d847906c20fac13a81391cd100d600280b1001a00d41208035000a02c400780af001a0e4c02388bf0fb247d48fe80531d3600dc73640538bba44649a487130a7a4ad49bb404787965d145bc808b008e1f6201bc509049d00d600280b10a2e003c057803507960e4cba2821b0dd20034057803700a601be07c806e80a7014c7a8406f8d9a07fc5d888ad147500d61e583932e8a086c7318e5f1cd21b3421987070a1233ac68589ad0d5e098a007c00501620034007803504820f2c06d80af00c211fc45f87d100de3b6474b406f917e1f648fa85dd0c5e282c38a86ff2d363a9a030cec30c5e3a9201ac0050162003c05794cf00c200d2036c1ff2ad9018696787c51db2017e78a85551e7500d600280b1001e0f2c06d80c907fa145c23f9225001a02bc7318d231cae394c72d8e690bba08dc3668a211caa03649f282cf1cb203ac92f91df1379003e0588005001e00d402cc04900b10106047803b07fa145c23f92250d9a01044cb8ccb08c6497c6604059801a022201ac3cb07265d1410d847f07960e4c047974507fa145c912800d015e00d45bc808d0fb247d440c804701361b3402c405d81d6052c497925e80b300ec4cb8c0f15d23e6418a89e6808f20648fa8ea5223208dcb01853d256a3a4a007c0050162003c710847f07960e4c37482432e8a086c047803b07fa145c91280f9006e010478e823702b6011495a951f0aae497c21a805b04622542020c08f00760ff428b847f244a1b3451d899702f2497c3ca40379eca1554791400f9c4211fc1e583930dd2090cba2821b011e00ec1fe8517244a02bc7318e691cae1b3411b896d17da09fc7cc925f13ce0c54a1b400d8a2e0f2c1fe808502c6567c245947f038248a438596c1008e006c03e80e8800b00140068049001e00dc7ad804120f24ae47fe4041801a001401b8f5b001e012486e8041213a0fac959861b0f89010686e83cb00c60e4ca4b90e3043607fc366922117621f3410987bd1f3a4ad201bc00f07960fdc0068049000a00dc0368655073e41e450a809509f201041f7804900b211049b6885b10be22443e787e7270a08d402e847309ae0a8c41d405da5163fda02cd2b91fc1010679e89d31e1900de0068005006e010402c85c121450166ab0802f0336408a020c00d000a00dc1f780491e7a4db442f87e7077900de00783cb001a00141c99497043600dc02080591ade434a02cc3930796525c10d8041028a05f486d404187960e4ca4b821b07ee2db428e8095045201040bd93671f6901069b38fba806f3d840be8f68801f0034002822f006e003c002826d045e0fbc5f882772f3a031c1ca85c3044a4f0423984fb0492) (q (ReplayFast.packedGroup 6 0x1ce430f858b000d0036002800f001600541fb8081005203bc1c993570bce06e40788025015e0f3c9c4810902aa004c0f79791147e003400d81710b2604646884013800a00541fb802926ae03bc1c9800b0102179c9c4800f037203c439c84af24ee08aa005c005002a0fdc04085e70026003c002872d0e5e005401480ef07260fdc04085e7079e009c0bc803701324e2400f8019001500de0aa81ef147d009e00780050e5a1cbc00a802901de0e4c1fb85e7079e00dc042802713223bbc015c02b124d009e01a80e5004d00de00780050e5a00541fb80810bce0f3c9c481ef000a003c014801507ee02bc01b80ef0726179c9c481550e5a1cbc9ab808124ee084c5da9377268a4df409a8125023e029a01bc01501de0e4c2f383f727120554394871d0e5e4d5c04094b50ad2154c308836906ce114c35f8213038e2ed419d9373268a4a640e44029801e001400a83cf0102007400c803b0b4a0dc200ec0150a42145c28e83f7079e02042f3938928e600e40c38181003a00a40f78960805300541fb83cf0102179c2ad8036803b020408485e7002a0fdca5a83cf0b1200740f7948e803b15943089199062e4dcc9da92c3084a13aa007c0050102179c00a83f7296a0f3c08186152e1e15a400780ef015e0e4c1b48367256e114c35f8029078a00d449f84bf02f200749bb4029a712071c37a95c30ec6055422a87b0801f00140408015079e179c30a85530aca15a4b87810307ee17cc28e85170a42003c00c822b007624a40c38181030a067401e802908a500f600c801f07ee01f41c5403b800a00e620a8014804f02140138019003e002c77795d8801f00142f3801501020fdca5a851d0a2e14849c483cf0c2a5c3c01b818703020e4c1e786150ad207bca8f8017071655ac212844d276a0a2c37a86fb22f60c6c007403788a61afc4904009801209c201ac31f006a267c233890e806b03cc230891680670cec2a6402b925e116c4924029938e26444c58917121624246718918804b19244e380f6804705a451f401d935e308a009c7550a9a0572008c215029d003e69080d10399003614d966d2c29002e0a780850792045c01540098e5200541fb80810bce1e1436d80f719765d6a003c57306563d7a002c005015a001c001824b0012001c001824b000a00341128223012604d4005822f0052080c11c816f046e0532005c003000e0014125803117e2002a006c007000a09dc5f88177045e02a4125803100175584122802500260932004c249221e08e2003c005015a0014006800b007a001c00480350126020c1ea81c105c208b48d7814902fe008c5fd92530016024c388800d0012001401a8295001e063410280310039003e00580050012003401a8295000e042c049808307aa0704024800f004a00441d983ad07d604540d840118bba1c44000828f03f2077c01880f904de10cc2fd818f07d6033c2a280110fe21fa423a8477102221540d2400f81260b84007803322be00fa007c00f03f100d6116895480170034002800700160022011c18b039e07cc083400b8046012401a800b006e00e423c803b031a03e40b781f3035900ee024910f263a05941f58025036100e60f6802502a500de01c8205025200da005c023006a051c8d7808307aa0ff40b1959f0916377c2618eb5059a0c1c005802501d251fc27b818523de00ec0df80f9027900ee9f2910f0361002e0248039031a06fc00581c2807303e40ad40358316443c0e7402380c60ff4041847f1c42144c835922524be0a14148829702ca15ec107824301f207cc4fa400d800a020c00383d50012018c1fe8223006a039c00680290446024c3888295004611e4219839102dd00ce38882cf006500de0e180f9086602d406e40238446024c01182048053088c1ea808303820ff409d81632b3e122c2619229127229a416e80bd09ee4c24a7380e9009e00944bb400d8446073c049804900c603e4006803b03cd0036049808307aa0704021813b02c6377c26189551272003410f82dd028600a41a78287019a28ca01ac22300860f541fe808302164b8c0e393df023900ce600809115ad008e21980f9006208dc0264009800a001c001802303ae024c13c828102ee068c09a8003001213d428488b1033e00846ef81e08047000c14082230326075cb8081b3004a01440834021846e56ea00ec4330155001e003801d007200140038021003a008c172803680470fbc02480630002014402580232ada3f4c1bb81bb03a6063411d823d259e00c407c85430f9a531c03593c90f7a056436781910b4620e4452857c803b00840038049000a088c049801d043a10cc2bf809e803b00140038223012600841ea80490066008c9ef9421003a10b44c8852321a21d04006942f19ea2214220863b035100ce1f7804903fe55b40e7813528fa1f2c947402384420c240e14021800a001c01080330126088c01c8005000e008401980930446010c03180830046031c00e81c70069008e1f7804900c60144011956d25d6070c0c696f70fc100ce0248033038a07a401dc2cf024e4c5493483a9257d00ce1f781f703da00cc0128023809208140368206804300140218149012e001c0248083128600ec11692e3004209440e2810d046e0f74b514021800a010c0a48097007608b4249800700920fbc010942f0fc25504ab080c28043) (ReplayFast.packedGroup 5 0x2c0568001001e004613d81ff095a06f2007c00b015a00360008005001602a4105400b800a0004087800b1ece3ba400790a9001a4dac86c400d821e0004002800b1dd2003c854800d00920ab4058400f800a00040058f67001e436408781451dd1003e002800b000202c41c9810f1dd203e4007907920120194826400f800a002c00080b1001a0f2c28b871b0cc22004123904d046208dc5f4400d800a0004005810f1dd24384006956121510036006800b0002001405890792012043c7748f6703e630fa006c001000a002c87083ef1ece043c774802f0162439c1588389201245fc0fd94c702a2055c7dc8745028a4362005c00b169a0022005c0b1001641e4004810f000a0004748944b0fb220642708ea2801700245a6810f016200240058001000a0034760805507d6145c1fa8005000222fc3e890ef1db211c42458ed7091239f2006c001021e001400480b10016145c1e583930e3619843b4838907263b946b288bf0fb247d48fe8811001a3b5c034807d026610cc748829d003607ac2a193fd23da095c75985fd034e0ec415281f11d6a2ff473e400d917e1f6440891fd23ea09ac7598131131e021c748400b969a00140008edf07de015a004c005021e000473380b101f20014000800920f23c3c0328f20801300140008f6303fe12b47904007815a09f2002c005002a02b40028007002a0fdc00593570012179c00a83f726ae03bc1c98081079e18542b282010db5002e00a83cf0102179c29097351f2a5c3c00c801c800f001400a83f70102179c007802901de4d5c1c9800b051a001c00680190b4a03c4bc8832d0032020400a83f701de4d5c2d2979101e2032c2f38393051a0f3c008809d061e260c0cc84e7083e00aa008c3c50e16032c00a80ef072602bc1fb93570102179ca5a83cf2b124f1421a8367025e03c4115894b096e18fc008946101da4954351954280230f14277802b02ea05c44c182a70c3e12c40958572801b032c2f3801501de02bcb99800d002200542f3973307ee4e2404083cf03de03bc00a80af001a03c42f39733079e1e8c1fb938901960e4c9ab808124ee084c00982171dde556409284e303ca2ed40c1853b26fa3b9a009c015015e084c0658081061e008cb36950b03aa2ed4121937726fa0cbc4708b7910f5003600a83930102179c1fb94b506d2071c5424007800a179c040801507ee003c014935701de0e4c146800b0372001c00680f102f20cb401a400d800a00a40038179002a03bc1c983f7079e02042f39389002600da003c005001600541fb8081005203bc1c9800f26ae179c0dc800d0032021401997911306264401584e7010a))) (q (ReplayFast.packedGroup 3 0x5400080050006082c07c804904a6001c16a91e704e5001e00280010016001c00680ad0015003600680050002003c0b5800500020042007c0050002004c1048433001a03e4018800f036e0fac024800b0446024c3888135267e4b3c0a887c70f8a220c3f5885501a605bc09184710c0a07f2008d10f0379003e00783f9000a004c00583d5010600441ca9487005a43d2008c00d000200140084013801a01240008005002606dc1f592cf0f8a442cb8581bc8027002c00780050002003407f8010801f003c0058005000202b410680132ac206da009c001000a002c056800f01f2004c9ef801582d601940de4013800a) (q (ReplayFast.packedGroup 2 0xe341c580950a2e0352005c0050002043c005800d9d823a8c13080088017000400280091dca001c001839327023a4406f81408013000c0568008800700040028003041603e400a80050002002c10480b1000e010c4b48093026a000c1058049044e25540de81fd259e00843e2400b800a0004001820b01f2) (ReplayFast.packedGroup 1 0x402492cf0f8e379445f80088003000c00380050002002c9bd800d1f2a005c83c839f0cb6038c9bd83f316c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37283 : (runProg 6 (evenMask 217) (s37283,get4 s37283 0) p37283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h22 h24 h36 h38 h44 h56 h71 h72 h74 h80 h85 h98 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7560,(R u1 Z3 1)⟩,⟨Z1018,Z4949,Z1018,Z1018⟩,⟨Z2011,(R Z5452 u22 22),Z2011,Z2011⟩,⟨Z2784,Z6579,Z2784,Z2784⟩⟩,⟨⟨Z191,Z3742,Z7731,Z191⟩,⟨(R u27 Z1368 27),Z5075,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2307 101),Z5650,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2937 121),(R Z6793 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4051,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1530,(R Z5174 u56 56),Z1530,Z1530⟩,⟨(R u44 Z2440 44),(R Z5834 u56 56),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3166,(R Z6946 u85 85),Z3166,Z3166⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4530,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1799,Z5347,Z1799,Z1799⟩,⟨Z2623,Z6085,Z2623,Z2623⟩,⟨(R Z3289 u56 56),(R Z7328 u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R Z7601 u85 85),(R u65 Z25 65)⟩,⟨(R (R Z1067 u5 5) u22 22),(R Z4992 u36 36),(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R u121 Z2096 121),(R Z5491 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2806,Z6618,Z2806,Z2806⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3787,Z7790,(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1393 91),(R Z5100 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,(R (R Z5713 u36 36) u56 56),Z2348,Z2348⟩,⟨(R u57 Z2954 57),(R Z6815 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z670,Z4138,Z670,Z670⟩,⟨Z1552,(R Z5204 u56 56),Z1552,Z1552⟩,⟨(R u80 Z2481 80),(R Z5871 u56 56),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3188,(R Z6969 u85 85),Z3188,Z3188⟩⟩,⟨⟨Z892,Z4614,Z892,Z892⟩,⟨(R u98 Z1857 98),Z5370,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2662,Z6284,Z2662,Z2662⟩,⟨Z3307,Z7371,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R Z7624 u85 85),(R u65 Z67 65)⟩,⟨(R u7 Z1164 7),Z5026,(R u7 Z1164 7),(R u7 Z1164 7)⟩,⟨(R u44 Z2175 44),(R Z5544 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2853,Z6682,Z2853,Z2853⟩⟩,⟨⟨(R u10 Z462 10),Z3822,Z7812,(R u10 Z462 10)⟩,⟨(R u91 Z1424 91),Z5121,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2377,(R Z5758 u36 36),Z2377,Z2377⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6854,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z705,Z4279,Z705,Z705⟩,⟨(R u91 Z1592 91),Z5285,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2552,Z5996,Z2552,Z2552⟩,⟨Z3208,Z7008,Z3208,Z3208⟩⟩,⟨⟨Z926,(R Z4718 u56 56),Z926,Z926⟩,⟨(R u101 Z1897 101),Z5390,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2688,(R Z6418 u85 85),Z2688,Z2688⟩,⟨Z3339,(R Z7493 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3661,Z7707,(R Z139 u71 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5049,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2235 44),Z5589,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2907 u88 88),Z6726,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u91 Z541 91),Z3864,Z7846,(R u91 Z541 91)⟩,⟨(R Z1498 u85 85),(R Z5149 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2416,(R Z5786 u36 36),Z2416,Z2416⟩,⟨(R u57 Z3106 57),Z6877,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4374,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5327,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2582,Z6019,Z2582,Z2582⟩,⟨Z3259,Z7031,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z971 91),Z4921,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),Z5415,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2719 37),Z6504,(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3385,Z7536,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7564,(R u1 Z9 1)⟩,⟨Z1030,(R (R Z4962 u22 22) u56 56),Z1030,Z1030⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5465 u22 22) u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2792,Z6596,Z2792,Z2792⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3747,Z7772,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1380 91),Z5082,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),(R (R Z5668 u36 36) u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2941 121),Z6800,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,⟨Z1537,Z5178,Z1537,Z1537⟩,⟨(R u44 Z2447 44),(R Z5849 u56 56),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3173,Z6954,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z826 80),Z4550,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1812 u97 97),Z5351,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2632,Z6090,Z2632,Z2632⟩,⟨Z3293,Z7345,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R Z7606 u85 85),(R u65 Z31 65)⟩,⟨Z1141,Z4996,Z1141,Z1141⟩,⟨(R u121 Z2109 121),(R Z5496 u22 22),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2830 u56 56),Z6623,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3794,Z7794,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1397 27),Z5106,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),Z5727,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2975 121),Z6831,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4166,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1560 27),(R Z5231 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2497 57),Z5968,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3195,Z6986,Z3195,Z3195⟩⟩,⟨⟨(R Z906 u22 22),(R Z4658 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1879 37),(R Z5375 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2674,Z6368,Z2674,Z2674⟩,⟨Z3312,Z7375,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R Z7628 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z5033,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2214,(R Z5548 u36 36),Z2214,Z2214⟩,⟨Z2857,Z6702,Z2857,Z2857⟩⟩,⟨⟨(R u10 Z478 10),Z3830,Z7816,(R u10 Z478 10)⟩,⟨(R u91 Z1429 91),Z5125,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2381,(R (R Z5770 u36 36) u56 56),Z2381,Z2381⟩,⟨Z3052,Z6859,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z712 80),(R Z4299 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1603,Z5305,Z1603,Z1603⟩,⟨Z2563,Z6000,Z2563,Z2563⟩,⟨Z3219,Z7013,Z3219,Z3219⟩⟩,⟨⟨Z932,Z4904,Z932,Z932⟩,⟨(R u101 (R Z1904 u97 97) 101),Z5398,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2693,(R Z6426 u85 85),Z2693,Z2693⟩,⟨Z3353,(R Z7498 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3668,Z7711,(R (R Z164 u8 8) u36 36)⟩,⟨Z1318,(R Z5058 u22 22),Z1318,Z1318⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5595,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R Z2911 u88 88),Z6730,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u91 Z554 91),Z3874,Z7850,(R u91 Z554 91)⟩,⟨Z1503,(R Z5154 u36 36),Z1503,Z1503⟩,⟨Z2425,(R Z5798 u56 56),Z2425,Z2425⟩,⟨(R u57 Z3118 57),Z6881,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4398,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u98 Z1754 98),Z5333,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u98 Z2586 98),Z6046,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3264,Z7035,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z980 91),Z4928,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),(R (R Z5421 u22 22) u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2732 101),Z6516,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3412,Z7541,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R Z7582 u85 85),(R u1 Z16 1)⟩,⟨(R Z1037 u88 88),Z4977,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u72 Z2053 72),(R Z5474 u22 22),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2797,Z6607,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z287 72),Z3754,Z7782,(R u72 Z287 72)⟩,⟨(R u91 Z1384 91),Z5086,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R Z5689 u56 56),Z2325,Z2325⟩,⟨(R u121 Z2945 121),Z6804,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4094,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1544,Z5184,Z1544,Z1544⟩,⟨Z2464,(R Z5853 u56 56),Z2464,Z2464⟩,⟨Z3178,Z6958,Z3178,Z3178⟩⟩,⟨⟨(R u1 Z840 1),(R Z4570 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1817 u97 97),(R Z5359 u56 56),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2642,Z6098,Z2642,Z2642⟩,⟨Z3297,Z7350,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3574,(R Z7610 u85 85),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5007,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2129 44),(R (R Z5505 u22 22) u56 56),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2837,Z6627,Z2837,Z2837⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),Z3810,Z7804,(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨(R u27 Z1401 27),(R Z5111 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2362,Z5737,Z2362,Z2362⟩,⟨(R u121 Z2979 121),Z6836,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4182,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1570 27),Z5241,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),(R Z5977 u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3200,Z6990,Z3200,Z3200⟩⟩,⟨⟨Z913,Z4674,Z913,Z913⟩,⟨(R u37 Z1885 37),(R Z5379 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2678,Z6378,Z2678,Z2678⟩,⟨Z3316,Z7387,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,Z7697,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z5038 u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R Z2221 u108 108),(R Z5568 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2888,Z6712,Z2888,Z2888⟩⟩,⟨⟨(R u10 Z483 10),Z3839,Z7836,(R u10 Z483 10)⟩,⟨Z1469,Z5132,Z1469,Z1469⟩,⟨Z2392,(R Z5774 u36 36),Z2392,Z2392⟩,⟨Z3074,Z6869,Z3074,Z3074⟩⟩,⟨⟨Z724,(R Z4314 u22 22),Z724,Z724⟩,⟨(R u24 Z1624 24),(R Z5315 u22 22),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2571,Z6009,Z2571,Z2571⟩,⟨Z3239,Z7023,Z3239,Z3239⟩⟩,⟨⟨Z936,Z4909,Z936,Z936⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5402,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2698,(R Z6442 u85 85),Z2698,Z2698⟩,⟨Z3372,Z7517,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3691,Z7722,(R u72 Z174 72)⟩,⟨Z1329,Z5065,Z1329,Z1329⟩,⟨Z2276,(R (R Z5613 u36 36) u56 56),Z2276,Z2276⟩,⟨(R u57 Z2929 57),Z6770,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨Z1510,Z5162,Z1510,Z1510⟩,⟨Z2431,(R Z5819 u56 56),Z2431,Z2431⟩,⟨(R u121 Z3138 121),Z6923,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4418,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5337,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2597,Z6058,Z2597,Z2597⟩,⟨Z3270,Z7312,Z3270,Z3270⟩⟩,⟨⟨(R u24 Z1000 24),Z4934,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5431 u22 22),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R Z2748 u85 85),Z6526,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3418,Z7545,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7587 u85 85),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),Z4985,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u72 Z2057 72),(R (R Z5484 u22 22) u56 56),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2802,Z6611,Z2802,Z2802⟩⟩,⟨⟨(R u7 Z317 7),Z3778,Z7786,(R u7 Z317 7)⟩,⟨(R u91 Z1389 91),(R (R Z5092 u22 22) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,Z5699,Z2339,Z2339⟩,⟨(R u57 Z2950 57),(R Z6810 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z665,Z4114,Z665,Z665⟩,⟨Z1548,Z5190,Z1548,Z1548⟩,⟨(R u80 Z2471 80),(R Z5863 u56 56),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3183,(R Z6965 u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z866 65),Z4594,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1850,(R Z5363 u36 36),Z1850,Z1850⟩,⟨Z2647,Z6262,Z2647,Z2647⟩,⟨Z3302,Z7365,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3579,(R Z7620 u85 85),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u24 Z1152 24),(R (R Z5017 u36 36) u56 56),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5525,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2841,Z6662,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z443 65),Z3816,Z7808,(R u65 Z443 65)⟩,⟨Z1420,Z5116,Z1420,Z1420⟩,⟨Z2369,(R Z5749 u56 56),Z2369,Z2369⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6850,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z695 u16 16),Z4267,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1584 91),Z5251,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z5986,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3204,Z7004,Z3204,Z3204⟩⟩,⟨⟨Z921,Z4690,Z921,Z921⟩,⟨(R u101 Z1892 101),Z5385,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2682,Z6398,Z2682,Z2682⟩,⟨Z3323,Z7395,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7702,(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5043 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2227 44),Z5579,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2896,Z6720,Z2896,Z2896⟩⟩,⟨⟨(R u27 Z518 27),Z3859,Z7840,(R u27 Z518 27)⟩,⟨Z1483,(R Z5144 u56 56),Z1483,Z1483⟩,⟨Z2404,(R Z5780 u36 36),Z2404,Z2404⟩,⟨(R Z3101 u108 108),Z6873,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u7 Z742 7),(R (R Z4330 u22 22) u36 36),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u80 Z1644 80),(R Z5321 u22 22),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2578,Z6015,Z2578,Z2578⟩,⟨Z3247,Z7027,Z3247,Z3247⟩⟩,⟨⟨(R u27 Z951 27),Z4916,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1940 101),Z5409,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2706 37),Z6499,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3378,Z7531,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3697,Z7726,(R u72 Z184 72)⟩,⟨Z1355,Z5070,Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z5636,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2933 121),Z6775,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3887,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1519,(R Z5168 u56 56),Z1519,Z1519⟩,⟨Z2435,(R Z5824 u56 56),Z2435,Z2435⟩,⟨(R u121 Z3149 121),Z6928,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4486,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1786 u36 36),Z5341,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2618,Z6070,Z2618,Z2618⟩,⟨Z3277,(R Z7323 u85 85),Z3277,Z3277⟩⟩,⟨⟨Z1004,Z4940,Z1004,Z1004⟩,⟨(R u101 Z1995 101),(R Z5436 u22 22),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6570,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3445,Z7555,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7561,(R u1 Z5 1)⟩,⟨Z1019,(R (R Z4956 u22 22) u36 36),Z1019,Z1019⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5457 u22 22),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2786,Z6586,Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3743,Z7732,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1377 27),Z5076,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z5656,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2938 121),Z6795,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4054,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1531,Z5175,Z1531,Z1531⟩,⟨(R u44 Z2441 44),Z5844,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3167,Z6950,Z3167,Z3167⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4538 u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1800,(R Z5348 u56 56),Z1800,Z1800⟩,⟨Z2626,Z6086,Z2626,Z2626⟩,⟨(R Z3290 u56 56),(R Z7329 u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R Z7602 u85 85),(R u65 Z26 65)⟩,⟨Z1138,Z4993,Z1138,Z1138⟩,⟨(R u121 Z2100 121),(R Z5492 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2823,Z6620,Z2823,Z2823⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3789,Z7791,(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1394,Z5102,Z1394,Z1394⟩,⟨(R Z2350 u38 38),(R Z5714 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2955 57),(R Z6816 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,⟨(R u27 Z1554 27),Z5205,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2482 u108 108),Z5954,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3192,(R Z6970 u85 85),Z3192,Z3192⟩⟩,⟨⟨Z898,Z4626,Z898,Z898⟩,⟨(R u98 Z1860 98),Z5371,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6350 u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3308,Z7372,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3595,(R Z7625 u85 85),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z5027,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2179 44),(R Z5545 u36 36),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2854,Z6690,Z2854,Z2854⟩⟩,⟨⟨(R u10 Z471 10),Z3823,Z7813,(R u10 Z471 10)⟩,⟨(R u91 Z1425 91),Z5122,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2378,(R Z5761 u36 36),Z2378,Z2378⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6855,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,Z4282,Z706,Z706⟩,⟨(R u91 Z1596 91),Z5293,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2554,Z5997,Z2554,Z2554⟩,⟨Z3209,Z7010,Z3209,Z3209⟩⟩,⟨⟨Z927,Z4722,Z927,Z927⟩,⟨(R u101 Z1901 101),(R Z5393 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2690,(R Z6419 u85 85),Z2690,Z2690⟩,⟨Z3341,(R Z7495 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7708,Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5051 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2236 44),Z5591,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2908 u88 88),Z6727,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u91 Z546 91),Z3866,Z7847,(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),(R Z5150 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2420,Z5789,Z2420,Z2420⟩,⟨(R u57 Z3110 57),Z6878,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4378,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5328,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u98 Z2583 98),Z6020,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3260,Z7032,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z973 91),Z4923,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),Z5416,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2720 37),Z6510,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3386,Z7537,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,Z7566,(R u1 Z10 1)⟩,⟨Z1031,(R Z4963 u22 22),Z1031,Z1031⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z5466 u22 22) u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2793,Z6600,Z2793,Z2793⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3749,Z7773,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1381 91),Z5083,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R Z5669 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2942 121),Z6801,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z630,Z4078,Z630,Z630⟩,⟨Z1539,(R Z5179 u56 56),Z1539,Z1539⟩,⟨Z2449,Z5850,Z2449,Z2449⟩,⟨Z3174,Z6955,Z3174,Z3174⟩⟩,⟨⟨Z830,(R Z4558 u36 36),Z830,Z830⟩,⟨(R Z1813 u97 97),Z5352,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2636,Z6091,Z2636,Z2636⟩,⟨Z3294,Z7347,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3566,(R Z7607 u85 85),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4997,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2112 u97 97),(R Z5500 u22 22),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2831 u56 56),Z6624,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z392 72),Z3795,Z7795,(R u72 Z392 72)⟩,⟨(R u27 Z1398 27),Z5107,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),(R Z5734 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2976 121),Z6833,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z679,Z4170,Z679,Z679⟩,⟨(R u27 Z1564 27),Z5235,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),Z5973,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3197,Z6987,Z3197,Z3197⟩⟩,⟨⟨(R Z908 u22 22),(R Z4659 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1880 37),(R Z5376 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2675,Z6370,Z2675,Z2675⟩,⟨Z3313,Z7376,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R Z7629 u85 85),(R u1 Z90 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5034,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z2217 u108 108),(R Z5550 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2858,Z6704,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z480 10),Z3833,Z7817,(R u10 Z480 10)⟩,⟨(R u91 Z1430 91),Z5127,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,(R Z5771 u36 36),Z2382,Z2382⟩,⟨(R u44 Z3066 44),Z6860,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z713 80),Z4302,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1606,(R Z5307 u56 56),Z1606,Z1606⟩,⟨(R Z2565 u34 34),Z6005,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3233,Z7014,Z3233,Z3233⟩⟩,⟨⟨Z933,Z4905,Z933,Z933⟩,⟨(R u101 (R u98 Z1932 98) 101),(R Z5399 u56 56),(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨Z2694,(R Z6434 u85 85),Z2694,Z2694⟩,⟨Z3355,(R Z7499 u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3670,Z7718,(R Z165 u36 36)⟩,⟨(R u10 Z1319 10),Z5059,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5596,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2915 57),Z6765,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z555 91),Z3875,Z7852,(R u91 Z555 91)⟩,⟨Z1504,Z5157,Z1504,Z1504⟩,⟨Z2427,Z5799,Z2427,Z2427⟩,⟨(R u121 Z3132 121),Z6882,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4406 u56 56),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u98 Z1755 98),Z5334,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u98 Z2587 98),(R Z6049 u85 85),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3265,Z7036,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z982 91),Z4930,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5426 u22 22),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u101 Z2734 101),Z6518,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3413,Z7542,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3496,(R Z7583 u85 85),(R u1 Z17 1)⟩,⟨(R Z1038 u88 88),Z4979,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2054,(R (R Z5477 u22 22) u56 56),Z2054,Z2054⟩,⟨Z2799,Z6608,Z2799,Z2799⟩⟩,⟨⟨(R u72 Z288 72),Z3756,Z7783,(R u72 Z288 72)⟩,⟨(R u91 Z1385 91),(R Z5089 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z5690,Z2329,Z2329⟩,⟨Z2946,Z6805,Z2946,Z2946⟩⟩,⟨⟨(R Z643 u5 5),Z4098,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1545,Z5185,Z1545,Z1545⟩,⟨(R u80 Z2465 80),Z5854,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3180,(R Z6960 u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u1 Z842 1),(R (R Z4574 u36 36) u56 56),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u98 Z1845 98),Z5360,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2644,Z6100,Z2644,Z2644⟩,⟨Z3298,Z7351,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7611 u85 85),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),Z5010,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5509,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2838,Z6628,Z2838,Z2838⟩⟩,⟨⟨Z406,Z3811,Z7805,Z406⟩,⟨(R u27 Z1402 27),Z5112,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2366,Z5744,Z2366,Z2366⟩,⟨(R u121 Z2980 121),Z6837,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4202,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1571 27),Z5242,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),(R Z5978 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3201,Z6991,Z3201,Z3201⟩⟩,⟨⟨Z914,(R Z4678 u56 56),Z914,Z914⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5381 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2679,Z6379,Z2679,Z2679⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,Z7699,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5039,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2222,Z5569,Z2222,Z2222⟩,⟨Z2890,Z6715,Z2890,Z2890⟩⟩,⟨⟨(R u10 Z484 10),Z3841,Z7837,(R u10 Z484 10)⟩,⟨Z1470,Z5133,Z1470,Z1470⟩,⟨Z2398,(R (R Z5775 u36 36) u56 56),Z2398,Z2398⟩,⟨Z3096,Z6870,Z3096,Z3096⟩⟩,⟨⟨(R u7 Z735 7),(R Z4318 u22 22),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R Z1629 u16 16),(R Z5316 u22 22),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u98 Z2573 98),Z6011,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3240,Z7024,Z3240,Z3240⟩⟩,⟨⟨(R u27 Z938 27),Z4913,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z5404 u56 56),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2699,(R Z6446 u85 85),Z2699,Z2699⟩,⟨Z3373,Z7518,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z175,Z3692,Z7723,Z175⟩,⟨Z1344,Z5066,Z1344,Z1344⟩,⟨(R u37 Z2278 37),(R Z5621 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2930 121),Z6771,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1512,Z5165,Z1512,Z1512⟩,⟨Z2432,Z5820,Z2432,Z2432⟩,⟨(R u121 Z3142 121),Z6924,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4430 u36 36),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5338,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2600,Z6065,Z2600,Z2600⟩,⟨Z3271,Z7316,Z3271,Z3271⟩⟩,⟨⟨(R u24 Z1001 24),Z4935,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1985 101),(R Z5432 u22 22),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2753,Z6530,Z2753,Z2753⟩,⟨Z3420,Z7552,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z7597 u85 85),(R u65 Z21 65)⟩,⟨(R (R Z1063 u5 5) u22 22),Z4986,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨Z2058,(R Z5488 u22 22),Z2058,Z2058⟩,⟨Z2803,Z6612,Z2803,Z2803⟩⟩,⟨⟨(R u7 Z318 7),Z3783,Z7787,(R u7 Z318 7)⟩,⟨(R u91 Z1390 91),(R Z5093 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R Z5703 u56 56),Z2341,Z2341⟩,⟨(R u57 Z2951 57),(R Z6812 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z666,Z4122,Z666,Z666⟩,⟨Z1549,Z5191,Z1549,Z1549⟩,⟨Z2475,(R Z5864 u56 56),Z2475,Z2475⟩,⟨Z3184,(R Z6966 u85 85),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z872 65),Z4598,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1851,Z5364,Z1851,Z1851⟩,⟨Z2649,Z6264,Z2649,Z2649⟩,⟨Z3303,Z7366,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R Z7621 u85 85),(R u65 Z62 65)⟩,⟨(R u24 (R u7 Z1154 7) 24),(R Z5018 u36 36),(R u24 (R u7 Z1154 7) 24),(R u24 (R u7 Z1154 7) 24)⟩,⟨Z2170,(R Z5528 u56 56),Z2170,Z2170⟩,⟨Z2842,Z6666,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z447 65),Z3817,Z7809,(R u65 Z447 65)⟩,⟨(R u91 Z1421 91),(R Z5117 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,Z5750,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6851,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4271,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1586 91),Z5255,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2537 u97 97),Z5993,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3205,Z7005,Z3205,Z3205⟩⟩,⟨⟨Z922,Z4702,Z922,Z922⟩,⟨(R u101 Z1893 101),(R Z5386 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2684,(R Z6406 u85 85),Z2684,Z2684⟩,⟨Z3325,Z7396,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7703,(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5044,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2229 44),(R Z5581 u56 56),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2897,Z6722,Z2897,Z2897⟩⟩,⟨⟨(R u27 Z522 27),Z3860,Z7841,(R u27 Z522 27)⟩,⟨(R Z1494 u85 85),Z5145,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2409,(R (R Z5783 u36 36) u56 56),Z2409,Z2409⟩,⟨(R Z3102 u108 108),Z6874,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u7 Z744 7),(R Z4346 u22 22),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u80 Z1648 80),(R (R Z5323 u22 22) u56 56),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u98 Z2579 98),Z6016,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3251,Z7028,Z3251,Z3251⟩⟩,⟨⟨(R u27 Z954 27),(R Z4917 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1941 101),(R Z5412 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 Z2708 37),Z6501,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3380,Z7533,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3699,Z7727,(R u72 Z185 72)⟩,⟨(R Z1356 u74 74),Z5071,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2290 37),Z5644,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2934 121),Z6776,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z3890,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R Z1524 u22 22),Z5169,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u44 Z2436 44),(R Z5828 u56 56),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3150 121),Z6929,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4490,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1787 u36 36),(R Z5342 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2619,Z6072,Z2619,Z2619⟩,⟨Z3280,(R Z7324 u85 85),Z3280,Z3280⟩⟩,⟨⟨Z1005,Z4945,Z1005,Z1005⟩,⟨(R u101 Z1996 101),(R Z5441 u22 22),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6571,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3446,Z7557,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,Z7562,(R u1 Z6 1)⟩,⟨Z1025,(R Z4957 u22 22),Z1025,Z1025⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5460 u22 22) u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2788,Z6590,Z2788,Z2788⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3745,Z7770,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1378 91),Z5077,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R Z5659 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2939 121),Z6797,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,⟨Z1533,Z5176,Z1533,Z1533⟩,⟨Z2443,(R Z5847 u56 56),Z2443,Z2443⟩,⟨Z3169,Z6951,Z3169,Z3169⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4542,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1801,Z5349,Z1801,Z1801⟩,⟨Z2627,Z6088,Z2627,Z2627⟩,⟨Z3291,(R Z7330 u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3551,(R Z7603 u85 85),(R u65 Z28 65)⟩,⟨Z1139,Z4994,Z1139,Z1139⟩,⟨(R u121 Z2102 121),(R Z5493 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2827 u56 56),Z6621,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3792,Z7792,(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1395 27),Z5103,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),Z5720,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2973 121),(R Z6817 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4158,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1558 27),Z5206,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),Z5956,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3193,Z6983,Z3193,Z3193⟩⟩,⟨⟨(R Z904 u22 22),(R Z4634 u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1869 u108 108),Z5372,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2671 u36 36),Z6358,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3310,Z7373,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3596,(R Z7626 u85 85),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5029,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2207,(R Z5546 u36 36),Z2207,Z2207⟩,⟨Z2855,Z6694,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z472 10),Z3824,Z7814,(R u10 Z472 10)⟩,⟨(R u91 Z1427 91),(R Z5123 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2379,(R (R Z5764 u36 36) u56 56),Z2379,Z2379⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6857,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,Z4286,Z707,Z707⟩,⟨(R u91 Z1597 91),Z5295,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2559,Z5998,Z2559,Z2559⟩,⟨Z3210,Z7011,Z3210,Z3210⟩⟩,⟨⟨Z930,Z4726,Z930,Z930⟩,⟨(R u101 Z1902 101),Z5394,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2691,(R Z6420 u85 85),Z2691,Z2691⟩,⟨Z3351,(R Z7496 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3665,Z7709,(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5052 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2239 44),Z5593,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2909 u88 88),Z6728,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u91 Z548 91),Z3868,Z7848,(R u91 Z548 91)⟩,⟨Z1500,(R Z5152 u36 36),Z1500,Z1500⟩,⟨Z2421,(R Z5792 u56 56),Z2421,Z2421⟩,⟨(R u57 Z3112 57),Z6879,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4390,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u98 Z1750 98),Z5329,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u98 Z2584 98),Z6022,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3262,Z7033,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z977 91),Z4924,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5417,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2722,Z6512,Z2722,Z2722⟩,⟨Z3388,Z7538,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R Z7579 u85 85),(R u1 Z11 1)⟩,⟨Z1035,Z4967,Z1035,Z1035⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R Z5469 u22 22) u36 36) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2794,Z6605,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3750,Z7774,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1382 91),(R Z5084 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z5687,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2943 121),Z6802,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z634,(R Z4082 u36 36),Z634,Z634⟩,⟨Z1540,Z5180,Z1540,Z1540⟩,⟨(R u44 Z2452 44),Z5851,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3175,Z6956,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z833 1),(R Z4562 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1814 u97 97),Z5356,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2639,Z6092,Z2639,Z2639⟩,⟨Z3295,Z7348,Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R Z7608 u85 85),Z35⟩,⟨(R (R Z1143 u85 85) u88 88),Z4999,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2117,(R (R Z5503 u22 22) u56 56),Z2117,Z2117⟩,⟨Z2833,Z6625,Z2833,Z2833⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3799,Z7796,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1399 27),Z5108,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2356,Z5735,Z2356,Z2356⟩,⟨(R u121 Z2977 121),Z6834,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z680,(R Z4174 u56 56),Z680,Z680⟩,⟨(R u27 Z1565 27),Z5239,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2503 57),Z5974,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3198,Z6988,Z3198,Z3198⟩⟩,⟨⟨(R Z909 u22 22),Z4662,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1882 37),(R Z5377 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2676,Z6372,Z2676,Z2676⟩,⟨Z3314,Z7383,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R Z7630 u85 85),(R u1 Z91 1)⟩,⟨(R u24 Z1206 24),Z5036,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2219 u108 108),(R Z5562 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2886,Z6706,Z2886,Z2886⟩⟩,⟨⟨(R u10 Z481 10),Z3835,Z7834,(R u10 Z481 10)⟩,⟨Z1447,Z5129,Z1447,Z1447⟩,⟨Z2388,(R Z5772 u36 36),Z2388,Z2388⟩,⟨(R u44 Z3069 44),Z6861,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z717,Z4303,Z717,Z717⟩,⟨(R u24 Z1617 24),(R Z5313 u22 22),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2568,Z6006,Z2568,Z2568⟩,⟨Z3234,Z7015,Z3234,Z3234⟩⟩,⟨⟨Z934,Z4907,Z934,Z934⟩,⟨(R u101 Z1933 101),Z5400,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2695,(R Z6438 u85 85),Z2695,Z2695⟩,⟨Z3357,Z7513,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3689,Z7719,(R (R Z167 u8 8) u36 36)⟩,⟨(R u10 Z1321 10),Z5060,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5601,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2923 57),(R Z6766 u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z557 91),Z3876,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1506,Z5158,Z1506,Z1506⟩,⟨Z2429,(R Z5811 u56 56),Z2429,Z2429⟩,⟨(R u121 Z3136 121),(R Z6919 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4410,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5335,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2589,(R Z6050 u85 85),Z2589,Z2589⟩,⟨Z3267,(R Z7307 u85 85),Z3267,Z3267⟩⟩,⟨⟨Z985,Z4931,Z985,Z985⟩,⟨(R u37 Z1972 37),(R Z5428 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2738 101),Z6522,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3415,Z7543,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,(R Z7584 u85 85),(R (R u1 Z18 1) u5 5)⟩,⟨Z1039,Z4980,Z1039,Z1039⟩,⟨(R u72 Z2055 72),(R Z5478 u22 22),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2800,Z6609,Z2800,Z2800⟩⟩,⟨⟨(R u72 Z289 72),Z3763,Z7784,(R u72 Z289 72)⟩,⟨(R u91 Z1387 91),(R Z5090 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2332,Z5691,Z2332,Z2332⟩,⟨(R u57 Z2947 57),(R Z6807 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4106 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1546,(R Z5187 u56 56),Z1546,Z1546⟩,⟨Z2469,(R Z5857 u56 56),Z2469,Z2469⟩,⟨Z3181,(R Z6962 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z852,(R (R Z4575 u36 36) u56 56),Z852,Z852⟩,⟨(R u98 Z1847 98),Z5361,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2645,Z6250,Z2645,Z2645⟩,⟨Z3299,Z7352,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3577,(R Z7618 u85 85),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1148,(R Z5013 u36 36),Z1148,Z1148⟩,⟨(R u98 Z2148 98),Z5516,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2839,Z6653,Z2839,Z2839⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3813,Z7806,(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1403 27),Z5113,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,(R Z5747 u56 56),Z2367,Z2367⟩,⟨(R u121 Z2981 121),Z6838,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4242,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1572 27),Z5244,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),(R Z5979 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3202,Z7001,Z3202,Z3202⟩⟩,⟨⟨Z916,Z4682,Z916,Z916⟩,⟨(R u101 Z1889 101),Z5382,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2680,Z6390,Z2680,Z2680⟩,⟨Z3319,Z7392,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,Z7700,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5040,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 Z2224 44),Z5572,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2891,Z6717,Z2891,Z2891⟩⟩,⟨⟨(R u10 Z485 10),Z3854,Z7838,(R u10 Z485 10)⟩,⟨Z1472,Z5135,Z1472,Z1472⟩,⟨Z2401,(R Z5776 u36 36),Z2401,Z2401⟩,⟨(R Z3099 u108 108),Z6871,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u7 Z738 7),(R Z4322 u22 22),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u80 Z1635 80),(R (R Z5317 u22 22) u36 36),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2574,Z6013,Z2574,Z2574⟩,⟨Z3245,Z7025,Z3245,Z3245⟩⟩,⟨⟨(R u27 Z941 27),Z4914,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z5406,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2700,(R Z6448 u85 85),Z2700,Z2700⟩,⟨Z3375,Z7519,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3694,Z7724,(R u72 Z180 72)⟩,⟨Z1351,Z5067,Z1351,Z1351⟩,⟨(R u37 Z2281 37),(R Z5628 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2931 121),Z6773,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 Z574 44),Z3882,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1513,Z5166,Z1513,Z1513⟩,⟨Z2433,Z5821,Z2433,Z2433⟩,⟨(R u121 Z3143 121),Z6926,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4442,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5339,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2604,Z6066,Z2604,Z2604⟩,⟨Z3274,Z7317,Z3274,Z3274⟩⟩,⟨⟨(R u24 Z1002 24),Z4938,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1986 101),(R (R Z5433 u22 22) u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2758,Z6532,Z2758,Z2758⟩,⟨Z3441,Z7553,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R Z7599 u85 85),(R u65 Z22 65)⟩,⟨(R (R Z1065 u5 5) u22 22),Z4989,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨Z2086,(R Z5489 u22 22),Z2086,Z2086⟩,⟨Z2804,Z6614,Z2804,Z2804⟩⟩,⟨⟨(R u7 Z320 7),Z3784,Z7788,(R u7 Z320 7)⟩,⟨(R u91 Z1391 91),(R Z5095 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R Z5709 u36 36),Z2342,Z2342⟩,⟨(R u57 Z2952 57),(R Z6813 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z668,(R Z4131 u22 22),Z668,Z668⟩,⟨Z1550,Z5192,Z1550,Z1550⟩,⟨(R u80 Z2476 80),(R Z5869 u56 56),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3186,(R Z6967 u85 85),Z3186,Z3186⟩⟩,⟨⟨(R Z878 u85 85),(R Z4606 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1854,Z5366,Z1854,Z1854⟩,⟨Z2651,Z6278,Z2651,Z2651⟩,⟨Z3304,Z7367,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R Z7622 u85 85),(R u65 Z64 65)⟩,⟨(R u24 (R u7 Z1156 7) 24),Z5021,(R u24 (R u7 Z1156 7) 24),(R u24 (R u7 Z1156 7) 24)⟩,⟨(R u44 Z2171 44),Z5529,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2849,Z6674,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z450 65),Z3818,Z7810,(R u65 Z450 65)⟩,⟨(R u91 Z1422 91),Z5119,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2374,Z5752,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6852,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4274 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1590 91),(R Z5264 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z5994,Z2541,Z2541⟩,⟨Z3206,Z7006,Z3206,Z3206⟩⟩,⟨⟨Z924,(R Z4710 u56 56),Z924,Z924⟩,⟨(R u101 Z1895 101),Z5387,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2685,(R Z6416 u85 85),Z2685,Z2685⟩,⟨Z3326,(R Z7490 u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,Z7704,(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5045,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2230 44),(R Z5582 u56 56),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2899,Z6723,Z2899,Z2899⟩⟩,⟨⟨(R u27 Z529 27),Z3861,Z7843,(R u27 Z529 27)⟩,⟨(R Z1495 u85 85),Z5146,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2411,(R (R Z5784 u36 36) u56 56),Z2411,Z2411⟩,⟨(R Z3103 u108 108),Z6875,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4354 u22 22) u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1651 80),(R Z5324 u22 22),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2580,Z6017,Z2580,Z2580⟩,⟨Z3257,Z7029,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z967 91),Z4918,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,(R Z5413 u56 56),Z1958,Z1958⟩,⟨(R u37 Z2710 37),Z6502,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3382,Z7534,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3727,Z7729,(R u72 Z186 72)⟩,⟨(R Z1357 u74 74),(R Z5073 u22 22),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),(R Z5647 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2935 121),Z6777,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 Z585 44),Z3891,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1527,Z5172,Z1527,Z1527⟩,⟨Z2437,(R Z5832 u56 56),Z2437,Z2437⟩,⟨Z3155,Z6930,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z816 80),(R Z4498 u56 56),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1788 u36 36),Z5345,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2620,Z6081,Z2620,Z2620⟩,⟨Z3283,(R Z7326 u85 85),Z3283,Z3283⟩⟩,⟨⟨(R u24 Z1007 24),Z4947,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u101 Z1998 101),(R Z5443 u22 22),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6572,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3447,Z7558,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3483,Z7563,(R u1 Z7 1)⟩,⟨Z1029,(R Z4959 u22 22),Z1029,Z1029⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5462 u22 22),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2790,Z6592,Z2790,Z2790⟩⟩,⟨⟨Z247,Z3746,Z7771,Z247⟩,⟨(R u91 Z1379 91),Z5081,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),(R Z5665 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2940 121),Z6798,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,Z4066,Z621,Z621⟩,⟨Z1535,Z5177,Z1535,Z1535⟩,⟨(R u44 Z2446 44),(R Z5848 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3172,Z6953,Z3172,Z3172⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4546,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1811,Z5350,Z1811,Z1811⟩,⟨Z2630,Z6089,Z2630,Z2630⟩,⟨Z3292,Z7344,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R Z7604 u85 85),(R u65 Z29 65)⟩,⟨Z1140,Z4995,Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R (R Z5495 u22 22) u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2829 u56 56),Z6622,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3793,Z7793,(R u7 (R Z326 u5 5) 7)⟩,⟨(R u27 Z1396 27),(R Z5105 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2353 u38 38),(R Z5721 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2974 121),Z6830,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4162,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1559 27),(R Z5215 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2493 57),Z5966,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3194,Z6984,Z3194,Z3194⟩⟩,⟨⟨(R Z905 u22 22),Z4650,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 Z1878 37),(R Z5374 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6366,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3311,Z7374,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R Z7627 u85 85),Z88⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z5032 u56 56),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2209,(R (R Z5547 u36 36) u56 56),Z2209,Z2209⟩,⟨Z2856,Z6698,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z475 10),Z3825,Z7815,(R u10 Z475 10)⟩,⟨(R u91 Z1428 91),Z5124,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2380,(R Z5765 u36 36),Z2380,Z2380⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6858,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4290,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1598 91),Z5304,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2562 u34 34),Z5999,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3211,Z7012,Z3211,Z3211⟩⟩,⟨⟨Z931,Z4730,Z931,Z931⟩,⟨(R u101 Z1903 101),Z5397,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2692,(R Z6425 u85 85),Z2692,Z2692⟩,⟨Z3352,(R Z7497 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3666,Z7710,(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5054,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2242 44),(R Z5594 u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z2910 u88 88),Z6729,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u91 Z550 91),Z3873,Z7849,(R u91 Z550 91)⟩,⟨Z1501,(R (R Z5153 u36 36) u56 56),Z1501,Z1501⟩,⟨Z2424,Z5793,Z2424,Z2424⟩,⟨(R u57 Z3117 57),Z6880,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4394,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u98 Z1752 98),(R Z5330 u36 36),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2585,Z6026,Z2585,Z2585⟩,⟨Z3263,Z7034,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z979 91),Z4925,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),(R Z5419 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2729 101),Z6514,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3390,Z7540,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R Z7580 u85 85),(R u1 Z15 1)⟩,⟨(R Z1036 u88 88),(R Z4969 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u72 Z2047 72),(R (R Z5470 u22 22) u36 36),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2795,Z6606,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z284 72),Z3752,Z7775,(R u72 Z284 72)⟩,⟨(R u91 Z1383 91),Z5085,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z5688,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2944 121),Z6803,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4086,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1541,Z5181,Z1541,Z1541⟩,⟨Z2463,Z5852,Z2463,Z2463⟩,⟨Z3176,Z6957,Z3176,Z3176⟩⟩,⟨⟨(R u1 Z836 1),(R Z4566 u36 36),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1815 u97 97),Z5357,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2641,Z6094,Z2641,Z2641⟩,⟨Z3296,Z7349,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7609 u85 85),(R u1 Z36 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5000,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2121 10) 44),(R (R Z5504 u22 22) u56 56),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨Z2834,Z6626,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3809,Z7803,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1400 27),Z5110,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2361,Z5736,Z2361,Z2361⟩,⟨(R u121 Z2978 121),Z6835,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z681,Z4178,Z681,Z681⟩,⟨(R u27 Z1566 27),Z5240,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z5975,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3199,Z6989,Z3199,Z3199⟩⟩,⟨⟨Z910,Z4666,Z910,Z910⟩,⟨(R u37 Z1883 37),(R (R Z5378 u36 36) u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2677,Z6377,Z2677,Z2677⟩,⟨Z3315,Z7384,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R Z7631 u85 85),(R u1 Z92 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5037,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2220 u108 108),Z5567,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2887,Z6710,Z2887,Z2887⟩⟩,⟨⟨(R u10 Z482 10),Z3837,Z7835,(R u10 Z482 10)⟩,⟨Z1455,Z5131,Z1455,Z1455⟩,⟨Z2389,(R Z5773 u36 36),Z2389,Z2389⟩,⟨(R u44 Z3072 44),Z6862,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z722 u74 74),Z4307,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u24 Z1621 24),(R Z5314 u22 22),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u98 Z2570 98),Z6007,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3237,Z7022,Z3237,Z3237⟩⟩,⟨⟨Z935,Z4908,Z935,Z935⟩,⟨(R u101 Z1934 101),Z5401,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2696,(R Z6440 u85 85),Z2696,Z2696⟩,⟨Z3359,Z7514,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3690,Z7720,(R u72 Z173 72)⟩,⟨(R u10 Z1324 10),Z5061,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5604 u56 56),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2925 57),Z6768,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3879,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1507,(R Z5161 u56 56),Z1507,Z1507⟩,⟨Z2430,(R Z5812 u56 56),Z2430,Z2430⟩,⟨(R u121 Z3137 121),Z6921,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4414,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5336 u56 56),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2594,(R Z6052 u85 85),Z2594,Z2594⟩,⟨Z3268,Z7311,Z3268,Z3268⟩⟩,⟨⟨Z989,Z4932,Z989,Z989⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5430 u22 22),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u101 Z2740 101),Z6524,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3417,Z7544,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z7585 u85 85),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),Z4983,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u72 Z2056 72),(R Z5479 u22 22),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2801,Z6610,Z2801,Z2801⟩⟩,⟨⟨Z298,Z3776,Z7785,Z298⟩,⟨(R u91 Z1388 91),(R Z5091 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2333,Z5695,Z2333,Z2333⟩,⟨(R u57 Z2948 57),(R Z6809 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,Z4110,Z651,Z651⟩,⟨Z1547,(R Z5188 u56 56),Z1547,Z1547⟩,⟨(R u80 Z2470 80),(R Z5858 u56 56),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3182,(R Z6963 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z859 65),(R Z4578 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z1848 98),Z5362,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2646,Z6261,Z2646,Z2646⟩,⟨Z3301,Z7362,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R Z7619 u85 85),(R u1 Z41 1)⟩,⟨(R u24 (R u7 Z1151 7) 24),(R Z5014 u36 36),(R u24 (R u7 Z1151 7) 24),(R u24 (R u7 Z1151 7) 24)⟩,⟨(R u98 Z2160 98),(R Z5517 u56 56),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2840,Z6658,Z2840,Z2840⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3814,Z7807,(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1404 27),Z5115,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,(R Z5748 u56 56),Z2368,Z2368⟩,⟨(R u121 Z2982 121),Z6848,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z691,Z4263,Z691,Z691⟩,⟨(R u91 Z1580 91),Z5245,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R Z5980 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3203,Z7003,Z3203,Z3203⟩⟩,⟨⟨Z920,Z4686,Z920,Z920⟩,⟨(R u101 Z1891 101),Z5383,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2681,Z6394,Z2681,Z2681⟩,⟨Z3321,Z7394,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7701,(R u65 Z116 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5042,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 Z2226 44),Z5574,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2893,(R Z6718 u85 85),Z2893,Z2893⟩⟩,⟨⟨Z512,Z3858,Z7839,Z512⟩,⟨Z1476,Z5136,Z1476,Z1476⟩,⟨Z2403,(R (R Z5779 u36 36) u56 56),Z2403,Z2403⟩,⟨Z3100,Z6872,Z3100,Z3100⟩⟩,⟨⟨(R u7 Z739 7),(R Z4326 u22 22),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u80 Z1642 80),(R Z5320 u22 22),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u98 Z2577 98),Z6014,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3246,Z7026,Z3246,Z3246⟩⟩,⟨⟨(R u27 Z945 27),Z4915,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1939 101),(R Z5408 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2703 37),Z6497,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3376,Z7521,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z181,Z3696,Z7725,Z181⟩,⟨(R Z1354 u74 74),Z5068,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2284 37),(R Z5634 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2932 121),Z6774,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z579 10),Z3883,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1516,Z5167,Z1516,Z1516⟩,⟨Z2434,Z5822,Z2434,Z2434⟩,⟨(R u121 Z3144 121),Z6927,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4446,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1765,Z5340,Z1765,Z1765⟩,⟨Z2616,Z6068,Z2616,Z2616⟩,⟨Z3276,Z7319,Z3276,Z3276⟩⟩,⟨⟨Z1003,Z4939,Z1003,Z1003⟩,⟨(R u101 Z1987 101),(R Z5435 u22 22),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6569,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3443,Z7554,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R Z7600 u85 85),(R u65 Z24 65)⟩,⟨(R (R Z1066 u5 5) u22 22),Z4991,(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R u121 Z2093 121),(R (R Z5490 u22 22) u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2805,Z6616,Z2805,Z2805⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3786,Z7789,(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1392 91),(R (R Z5098 u22 22) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,(R Z5710 u36 36),Z2345,Z2345⟩,⟨(R u57 Z2953 57),(R Z6814 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z669,Z4134,Z669,Z669⟩,⟨Z1551,Z5201,Z1551,Z1551⟩,⟨(R u80 Z2477 80),(R Z5870 u56 56),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3187,(R Z6968 u85 85),Z3187,Z3187⟩⟩,⟨⟨Z883,Z4610,Z883,Z883⟩,⟨(R u98 Z1856 98),(R Z5369 u56 56),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2656,Z6282,Z2656,Z2656⟩,⟨Z3305,Z7369,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3591,(R Z7623 u85 85),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u24 (R u7 Z1158 7) 24),Z5022,(R u24 (R u7 Z1158 7) 24),(R u24 (R u7 Z1158 7) 24)⟩,⟨(R u44 Z2172 44),(R Z5532 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2850,Z6680,Z2850,Z2850⟩⟩,⟨⟨(R Z455 u74 74),Z3820,Z7811,(R Z455 u74 74)⟩,⟨(R u91 Z1423 91),Z5120,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2376,(R (R Z5757 u36 36) u56 56),Z2376,Z2376⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6853,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4278,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1591 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2545,Z5995,Z2545,Z2545⟩,⟨Z3207,Z7007,Z3207,Z3207⟩⟩,⟨⟨Z925,(R Z4714 u56 56),Z925,Z925⟩,⟨(R u101 Z1896 101),Z5389,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2686,(R Z6417 u85 85),Z2686,Z2686⟩,⟨Z3327,(R Z7492 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,Z7706,(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5048,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2233 44),(R Z5588 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2902,Z6725,Z2902,Z2902⟩⟩,⟨⟨(R u27 Z531 27),Z3862,Z7845,(R u27 Z531 27)⟩,⟨Z1496,Z5147,Z1496,Z1496⟩,⟨Z2414,(R (R Z5785 u36 36) u56 56),Z2414,Z2414⟩,⟨Z3105,Z6876,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4355 u22 22) u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1654 u88 88),(R Z5326 u22 22),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u98 Z2581 98),Z6018,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3258,Z7030,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z970 91),Z4919,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1959 37),(R Z5414 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2716 37),Z6503,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3384,Z7535,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z187,Z3729,Z7730,Z187⟩,⟨(R Z1358 u74 74),Z5074,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2304 101),(R Z5648 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2936 121),Z6778,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4050,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1528,Z5173,Z1528,Z1528⟩,⟨Z2438,(R Z5833 u56 56),Z2438,Z2438⟩,⟨Z3158,Z6931,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4526,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1791,Z5346,Z1791,Z1791⟩,⟨Z2621,Z6084,Z2621,Z2621⟩,⟨(R Z3285 u56 56),(R Z7327 u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4948 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2009 u71 71),(R (R Z5450 u22 22) u56 56),(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z2783,Z6577,Z2783,Z2783⟩,⟨Z3449,Z7559,Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37283 ok37283)
