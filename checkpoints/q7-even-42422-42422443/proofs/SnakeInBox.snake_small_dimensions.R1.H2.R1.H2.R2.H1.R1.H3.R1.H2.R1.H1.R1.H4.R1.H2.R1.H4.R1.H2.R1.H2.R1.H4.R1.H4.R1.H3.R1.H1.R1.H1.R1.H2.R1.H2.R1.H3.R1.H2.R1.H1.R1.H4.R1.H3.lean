import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s25794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871083409438) (lf 57349) (lf 57349)) (node (lf 12953297049) (lf 9371846801737359360040) (lf 12953297049) (lf 12953297049)) (node (lf 12953575601) (lf 6051198665889813790732) (lf 12953575601) (lf 12953575601)) (lf 1941613)) (node (node (lf 22541666164743) (lf 878307491728326696) (lf 22541666164743) (lf 22541666164743)) (node (lf 12416524425) (lf 806234502782550030) (lf 12416524425) (lf 12416524425)) (node (lf 1925325) (lf 8191093037137563779086) (lf 1925325) (lf 1925325)) (lf 2089207)) (node (node (lf 114910844559497) (lf 1135014321366990912) (lf 114910844559497) (lf 114910844559497)) (node (lf 483379) (lf 98418102894640) (lf 483379) (lf 483379)) (node (lf 1745107) (lf 7674584209669826576410) (lf 1745107) (lf 1745107)) (lf 3383707)) (node (node (lf 32437673631771) (lf 837768496401563700) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 7231763262812585050120) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 891809491833110576) (lf 69825364418591) (lf 69825364418591)) (lf 3178821))) (node (node (node (lf 1335431) (lf 13087408224) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 9371846814931498893376) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8191093036038052151308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 892977)) (node (node (lf 7379454317793767399558) (lf 109964250415176) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884109) (lf 846758101792555028) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679557) (lf 7674728318260832927758) (lf 1679557) (lf 1679557)) (lf 16846250171)) (node (node (lf 46732801122323) (lf 1144031962425442390) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 891820490371940420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 7674728324857902694426) (lf 14430134471) (lf 14430134471)) (lf 3195157)) (node (node (lf 8043618171440365453450) (lf 954873081829687368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900736126696767516) (lf 6493947543058389352456) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8634112179769926238370) (lf 8191291220809935880252) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 954870333587488792) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 806225706286743560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 7674728317161321299980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007267)) (node (node (lf 7527046286980976582794) (lf 107214061436974) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154436111) (lf 891811142845382682) (lf 3154436111) (lf 3154436111)) (node (lf 647183) (lf 7231862348601457147924) (lf 647183) (lf 647183)) (lf 140204511772862)) (node (node (lf 7822230220957683957892) (lf 1144052856904466556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564839) (lf 1112518863621029958) (lf 1564839) (lf 1564839)) (node (lf 117661972889752) (lf 8191147092427720228900) (lf 117661972889752) (lf 117661972889752)) (lf 3178789)) (node (node (lf 12684861589) (lf 7379400274593406222360) (lf 12684861589) (lf 12684861589)) (node (lf 103915996946589) (lf 6936768480020026228744) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 8707800060372300988486) (lf 125909316706469) (lf 125909316706469)) (lf 3178861))) (node (node (node (lf 1006706695) (lf 85771235885084) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 806225706555179020) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 6493920524759159963662) (lf 13490512009) (lf 13490512009)) (lf 7852564565)) (node (node (lf 9731956877) (lf 107214866743354) (lf 9731956877) (lf 9731956877)) (node (lf 106114751783085) (lf 90168543830052) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912656949392) (lf 7305793440084505690132) (lf 114912656949392) (lf 114912656949392)) (lf 8658034785)) (node (node (lf 1253401) (lf 1116979578671136798) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 5460866824533992112136) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 936838891037130788) (lf 14698569883) (lf 14698569883)) (lf 3375413)) (node (node (lf 12819095707) (lf 900814493943660572) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 882780302345797640) (lf 12953575583) (lf 12953575583)) (lf 15504023721) (lf 3473785)))) (node (node (node (node (lf 286727) (lf 11543904323) (lf 286727) (lf 286727)) (node (lf 86871888822416) (lf 864790096044884020) (lf 86871888822416) (lf 86871888822416)) (node (lf 869299194305118384) (lf 666609719254876172) (lf 869299194305118384) (lf 869299194305118384)) (lf 139104127590573)) (node (node (lf 9740205152082650513412) (lf 1116999921246863400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 19998916654) (lf 1112496869630050318) (lf 19998916654) (lf 19998916654)) (node (lf 1925327) (lf 7231916388498450808846) (lf 1925327) (lf 1925327)) (lf 1693419988264583224)) (node (node (lf 1812111379) (lf 109964249792584) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 882808893070671932) (lf 1532083) (lf 1532083)) (node (lf 1745093) (lf 7305703371390492999706) (lf 1745093) (lf 1745093)) (lf 3326217)) (node (node (lf 50031738740763) (lf 98965710962740) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 639585922467348488) (lf 1548349) (lf 1548349)) (node (lf 1144036915530088606) (lf 8707863098672456384560) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3342661))) (node (node (node (lf 1597579) (lf 138548129915004) (lf 1597579) (lf 1597579)) (node (lf 10773132748219717271556) (lf 9298276011418640646208) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412634141899923931268) (lf 7231916387398939181068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8657936465)) (node (node (lf 1269899) (lf 125357413204068) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025420) (lf 1062930883168067604) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679501) (lf 7674737325460087685134) (lf 1679501) (lf 1679501)) (lf 16980599021)) (node (node (lf 46732801187861) (lf 136348770959456) (lf 46732801187861) (lf 46732801187861)) (node (lf 516153) (lf 999906881429028932) (lf 516153) (lf 516153)) (node (lf 122609976631495) (lf 7674737332057157451802) (lf 122609976631495) (lf 122609976631495)) (lf 3408153)) (node (node (lf 33537051025429) (lf 116557897007188) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187757) (lf 7674539163777948139528) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918533) (lf 999902479959965756) (lf 64328745918533) (lf 64328745918533)) (lf 3473749))) (node (node (node (lf 9463472261) (lf 1134990678310223896) (lf 9463472261) (lf 9463472261)) (node (lf 2751782947) (lf 806241099449761800) (lf 2751782947) (lf 2751782947)) (node (lf 44535120453701) (lf 7674737324360576057356) (lf 44535120453701) (lf 44535120453701)) (lf 2056419)) (node (node (lf 1215997190170861574) (lf 878304193998700596) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 104465417232550) (lf 1112511164086730778) (lf 104465417232550) (lf 104465417232550)) (node (lf 14966972615) (lf 6936768486617095995412) (lf 14966972615) (lf 14966972615)) (lf 8658083961)) (node (node (lf 2080579607) (lf 94568470151196) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 1062963873282097232) (lf 2023591) (lf 2023591)) (node (lf 1794139) (lf 7674692301558441803812) (lf 1794139) (lf 1794139)) (lf 3375401)) (node (node (lf 1548445) (lf 900814493675225112) (lf 1548445) (lf 1548445)) (node (lf 7084401006900703232156) (lf 8191147077034557440008) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547845) (lf 1062958372301406278) (lf 16443547845) (lf 16443547845)) (lf 3211631))) (node (node (node (lf 1543626759) (lf 783713205909569566) (lf 1543626759) (lf 1543626759)) (node (lf 10920724719606218145800) (lf 846753699786547212) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646789) (lf 7674512145478718750734) (lf 1646789) (lf 1646789)) (lf 16712114405)) (node (node (lf 114908697059465) (lf 1144016569262653498) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766697) (lf 846775148047990832) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107619411) (lf 7674737328758622568468) (lf 6107619411) (lf 6107619411)) (lf 3162371)) (node (node (lf 1261038683667218440) (lf 810740301567524904) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622825) (lf 6936606350433440595976) (lf 16711622825) (lf 16711622825)) (node (lf 138553096569036) (lf 7305757426680649449520) (lf 138553096569036) (lf 138553096569036)) (lf 3424567)) (node (node (lf 12819095695) (lf 7822230220953321111580) (lf 12819095695) (lf 12819095695)) (node (lf 17114325179) (lf 891787501600555016) (lf 17114325179) (lf 17114325179)) (lf 16711983305) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 107214464483380) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105563586494608) (lf 105564659777600) (lf 105563586494608) (lf 105563586494608)) (node (lf 1614019) (lf 7674539165976971395084) (lf 1614019) (lf 1614019)) (lf 1135037413930401964)) (node (node (lf 92918464454791) (lf 1144021519011135528) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390243469) (lf 1062947927880466446) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925339) (lf 8707655914397899292686) (lf 1925339) (lf 1925339)) (lf 2056315)) (node (node (lf 10403094675) (lf 1135017070347386952) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 936852088599216188) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295802005) (lf 792718205402873882) (lf 14295802005) (lf 14295802005)) (lf 3260685)) (node (node (lf 10404369013426501156891) (lf 900822189719748666) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064504349) (lf 6936642379230459625480) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 7674728343549600366652) (lf 70925010329681) (lf 70925010329681)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 702645109250031640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927599102173188) (lf 9371972920119112007752) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98531217821735768226848834) (lf 8707655913298387664908) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 958563)) (node (node (lf 17985282052) (lf 139649520590974) (lf 17985282052) (lf 17985282052)) (node (lf 3288719375) (lf 98416223846420) (lf 3288719375) (lf 3288719375)) (node (lf 6376005711) (lf 8707800029585975410702) (lf 6376005711) (lf 6376005711)) (lf 139104664527037)) (node (node (lf 83418980840616371454885892) (lf 139647305891936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 107764153057348) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 8191291202118238208026) (lf 14430150809) (lf 14430150809)) (lf 3162395)) (node (node (lf 10537361549) (lf 1144031962760986710) (lf 10537361549) (lf 10537361549)) (node (lf 103916399599773) (lf 6493992579054663139336) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604257418382426148) (lf 891820486949388356) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 107213927710748) (lf 10000375941) (lf 10000375941)) (node (lf 11342766243) (lf 936847137911209992) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 8191291194421656813580) (lf 13490512069) (lf 13490512069)) (lf 1859763)) (node (node (lf 9961593105864873598982) (lf 98965375418420) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 104465350049934) (lf 806241101328810020) (lf 104465350049934) (lf 104465350049934)) (node (lf 1712209) (lf 8707655917696434176020) (lf 1712209) (lf 1712209)) (lf 8658083905)) (node (node (lf 10671562903) (lf 954848892573876252) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 135803645722704) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 8191237164420267802660) (lf 8255135771) (lf 8255135771)) (lf 3506473)) (node (node (lf 12684861581) (lf 6641539521041959993372) (lf 12684861581) (lf 12684861581)) (node (lf 1564735) (lf 7305757404690416893960) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 1062971566440939614) (lf 134705543946405) (lf 134705543946405)) (lf 3391859))) (node (node (node (lf 13355786375) (lf 963877533244899358) (lf 13355786375) (lf 13355786375)) (node (lf 11342766217) (lf 882803942651101196) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 6936669404126758780942) (lf 14027399305) (lf 14027399305)) (lf 16980549813)) (node (node (lf 9731940489) (lf 954870336271843392) (lf 9731940489) (lf 9731940489)) (node (lf 7084346957107568115856) (lf 891811144321777712) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134419) (lf 8707800032884510294036) (lf 14430134419) (lf 14430134419)) (lf 3293443)) (node (node (lf 10268876937) (lf 95669055520814) (lf 10268876937) (lf 10268876937)) (node (lf 4094124059) (lf 8190984947447971807240) (lf 4094124059) (lf 4094124059)) (node (lf 1135026967093543068) (lf 846773495559323696) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3244349)) (node (node (lf 8191210140077751713934) (lf 7822257242551085383708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 8707863076682223829000) (lf 1581121) (lf 1581121)) (lf 136354878750920) (lf 83572212391960)))) (node (node (node (node (lf 1335429) (lf 107215269789760) (lf 1335429) (lf 1335429)) (node (lf 811043) (lf 9371846808334429126708) (lf 811043) (lf 811043)) (node (lf 1613893) (lf 6936714439023520940044) (lf 1613893) (lf 1613893)) (lf 843823)) (node (node (lf 6198790635083801870468) (lf 107214464712756) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 135799216537614) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432133) (lf 8191201123528620867598) (lf 14027432133) (lf 14027432133)) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 116561319559252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 103362683437107) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416725) (lf 8191201130125690634266) (lf 16443416725) (lf 16443416725)) (lf 3211535)) (node (node (lf 120407194837147) (lf 105562780729408) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311925) (lf 8191020976244990836744) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 7674737350748855124028) (lf 6913040483) (lf 6913040483)) (lf 3260747))) (node (node (node (lf 2483101701) (lf 107213927677976) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 9372081032898448162936) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 8191201122429109239820) (lf 127008023060679) (lf 127008023060679)) (lf 679987)) (node (node (lf 95118293082253) (lf 864786795295408174) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154436111) (lf 846775146571595802) (lf 3154436111) (lf 3154436111)) (node (lf 647239) (lf 1062927585975828494) (lf 647239) (lf 647239)) (lf 2089087)) (node (node (lf 6641530511650192507012) (lf 1135043454868357240) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023609) (lf 1112503470458011718) (lf 2023609) (lf 2023609)) (node (lf 16711852233) (lf 1062934183045595162) (lf 16711852233) (lf 16711852233)) (lf 3293467)) (node (node (lf 10537361557) (lf 1144050654458658936) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472885) (lf 7674584199774221926408) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789637) (lf 8707863109667572662340) (lf 15369789637) (lf 15369789637)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 1112518859460280328) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 999876091680899084) (lf 14027399367) (lf 14027399367)) (lf 8389599349)) (node (node (lf 7600842263877932630150) (lf 864793392365174842) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362477615) (lf 882795694904606756) (lf 4362477615) (lf 4362477615)) (node (lf 941365585509941392) (lf 7674692292762348781588) (lf 941365585509941392) (lf 941365585509941392)) (lf 70926889590849)) (node (node (lf 10671546503) (lf 94568604368926) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 129754385612908) (lf 8120639529) (lf 8120639529)) (node (lf 1794203) (lf 8707755005684329529380) (lf 1794203) (lf 1794203)) (lf 3260715)) (node (node (lf 52228882915343) (lf 7822176177757792567324) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 846751505326768136) (lf 4228341791) (lf 4228341791)) (lf 15504007367) (lf 3375481))) (node (node (node (lf 13355901063) (lf 878297596123529256) (lf 13355901063) (lf 13355901063)) (node (lf 12416524453) (lf 1062947927746248716) (lf 12416524453) (lf 12416524453)) (node (lf 181425459019842) (lf 693632416530776078) (lf 181425459019842) (lf 181425459019842)) (lf 991351)) (node (node (lf 14026940557) (lf 1035935129564659776) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912512144) (lf 1112503468981616688) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 64327135043605) (lf 6493992588950267789338) (lf 64327135043605) (lf 64327135043605)) (lf 3416479)) (node (node (lf 10268876937) (lf 109962706681928) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 5682236760618164142088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 8707746005082144538672) (lf 69825498701911) (lf 69825498701911)) (lf 3375425)) (node (node (lf 10671562897) (lf 8412580074508629049372) (lf 10671562897) (lf 10671562897)) (node (lf 11806492703664705601584) (lf 6936615359831718608908) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 136354744303784) (lf 83572548526104))))) (node (node (node (node (node (lf 155653) (lf 92368641548328) (lf 155653) (lf 155653)) (node (lf 12953297041) (lf 963865989312331822) (lf 12953297041) (lf 12953297041)) (node (lf 12953559225) (lf 6493920523659648335884) (lf 12953559225) (lf 12953559225)) (lf 200119438647396)) (node (node (lf 40134926082057) (lf 92368305651752) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 806241099852414990) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679499) (lf 8707601871202370748430) (lf 1679499) (lf 1679499)) (lf 2023655)) (node (node (lf 14027202705) (lf 1144019867797536832) (lf 14027202705) (lf 14027202705)) (node (lf 417827) (lf 96765614153776) (lf 417827) (lf 417827)) (node (lf 14295916741) (lf 738675009874329626) (lf 14295916741) (lf 14295916741)) (lf 3178761)) (node (node (lf 50029859676187) (lf 864790094165835828) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 7305550239107557474312) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 8191291214212866113584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195205))) (node (node (node (lf 1597575) (lf 126456924602470) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 8412670166292385923136) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940565910645915652) (lf 8707601870102859120652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1056849)) (node (node (lf 7379454317793767399556) (lf 116561320181844) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 882803943187972116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480325) (lf 8191237152325639897102) (lf 15906480325) (lf 15906480325)) (lf 9372081034554964132026)) (node (node (lf 29139004497941) (lf 1144031966183538774) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 1112497972765573188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038151) (lf 8191237158922709663770) (lf 14967038151) (lf 14967038151)) (lf 3227925)) (node (node (lf 8043618172539877081226) (lf 109960827240520) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11658900734477227950108) (lf 6936669400828223897608) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876069) (lf 8707800054874742849596) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 83572212629528) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 806229004821676040) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 8191237151226128269324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007251)) (node (node (lf 7527046286980775231620) (lf 1116999921649516590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 1112497969947000858) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448519) (lf 7674584206371291693076) (lf 14027448519) (lf 14027448519)) (lf 1148555360443547838)) (node (node (lf 7822230220957885309060) (lf 702645114417414168) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564823) (lf 108863664685126) (lf 1564823) (lf 1564823)) (node (lf 136353804877976) (lf 792723702961012772) (lf 136353804877976) (lf 136353804877976)) (lf 3227941)) (node (node (lf 1286293) (lf 7822122132363240767512) (lf 1286293) (lf 1286293)) (node (lf 139100905971885) (lf 7231916385199915925512) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 936857582734803014) (lf 16443613413) (lf 16443613413)) (lf 3244397))) (node (node (node (lf 1543577607) (lf 1026927927893983260) (lf 1543577607) (lf 1543577607)) (node (lf 31338833158153) (lf 806234502648332300) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399365) (lf 6936642382528994508814) (lf 14027399365) (lf 14027399365)) (lf 7852564533)) (node (node (lf 97316511015053) (lf 1035935129162006586) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 98417297588260) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 7674728321559367811092) (lf 5839167571) (lf 5839167571)) (lf 8658034753)) (node (node (lf 13745439023113) (lf 1134993977180651550) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 5682227753418909384712) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 999889285820432420) (lf 16846119067) (lf 16846119067)) (lf 3391797)) (node (node (lf 14966579355) (lf 6862972507520915324956) (lf 14966579355) (lf 14966579355)) (node (lf 17114341567) (lf 7674737322161552801800) (lf 17114341567) (lf 17114341567)) (lf 16711999689) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 95667176431662) (lf 286739) (lf 286739)) (node (lf 105563720745112) (lf 98967590010932) (lf 105563720745112) (lf 105563720745112)) (node (lf 1597507) (lf 6051225687487578062860) (lf 1597507) (lf 1597507)) (lf 1135037413930598604)) (node (node (lf 79791760605869319544422404) (lf 1134999474403246120) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 19998916642) (lf 891811142040076302) (lf 19998916642) (lf 19998916642)) (node (lf 1695883) (lf 7305703364793423233038) (lf 1695883) (lf 1695883)) (lf 1693423836756623416)) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 882808889044140092) (lf 1466531) (lf 1466531)) (node (lf 2007253) (lf 7674638252865355120666) (lf 2007253) (lf 2007253)) (lf 3178765)) (node (node (lf 50031738707987) (lf 1116991673299042356) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738222026805) (lf 5682263782215928414216) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144036915530023070) (lf 999895882890199088) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162439))) (node (node (node (lf 1335443) (lf 138551552508028) (lf 1335443) (lf 1335443)) (node (lf 10773348927599102173218) (lf 9372062987713613070400) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172895966150788) (lf 7305703363693911605260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8657936433)) (node (node (lf 1155085) (lf 136350985707640) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 1062947928283119636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480269) (lf 8707754993589701623822) (lf 15906480269) (lf 15906480269)) (lf 139105067180221)) (node (node (lf 46732801122309) (lf 136352529055840) (lf 46732801122309) (lf 46732801122309)) (node (lf 466967) (lf 1062957276212330564) (lf 466967) (lf 466967)) (node (lf 9076798001593970114710) (lf 8191246166121964421146) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424537)) (node (node (lf 33537051025421) (lf 117657408634966) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472891) (lf 8191047997842755108872) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162274341) (lf 1062952874743267388) (lf 59930162274341) (lf 59930162274341)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 1143997877564981272) (lf 10000343173) (lf 10000343173)) (node (lf 3154452519) (lf 846775145363636232) (lf 3154452519) (lf 3154452519)) (node (lf 40136939708425) (lf 8191246158425383026700) (lf 40136939708425) (lf 40136939708425)) (lf 2056403)) (node (node (lf 1216014782356905990) (lf 878307492533633076) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 96768768655502) (lf 1062947928685772826) (lf 96768768655502) (lf 96768768655502)) (node (lf 13893165199) (lf 7231916391796985692180) (lf 13893165199) (lf 13893165199)) (lf 70927023808609)) (node (node (lf 1677910023) (lf 810733704497758236) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361316282518) (lf 114357799878707) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 846766898489557028) (lf 8255168603) (lf 8255168603)) (lf 3408169)) (node (node (lf 103914386137229) (lf 7379508360984463310872) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401632412) (lf 8707655911099364409352) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369543845) (lf 8707863116264642429008) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 878297595452440606) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 846775145632071692) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495625) (lf 8707529813608332689422) (lf 13490495625) (lf 13490495625)) (lf 16712114357)) (node (node (lf 11879456911) (lf 1144021520219095098) (lf 11879456911) (lf 11879456911)) (node (lf 97318390276241) (lf 1112492473865175088) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839151123) (lf 8707754996888236507156) (lf 5839151123) (lf 5839151123)) (lf 3195139)) (node (node (lf 10268893333) (lf 864783497096069160) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405299277976) (lf 7231754255613330292744) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 119860996178076) (lf 7674692308155511570480) (lf 119860996178076) (lf 119860996178076)) (lf 3522871)) (node (node (lf 14966579343) (lf 810733701276532764) (lf 14966579343) (lf 14966579343)) (node (lf 12819226783) (lf 8191291192222633558024) (lf 12819226783) (lf 12819226783)) (lf 16711983273) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 102264246198330) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 1144024268058640456) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 8707556834106585333772) (lf 1630403) (lf 1630403)) (lf 9298226494919463764140)) (node (node (lf 110512261111943) (lf 95669055479854) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 1112518859862933518) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794187) (lf 792711608333107214) (lf 1794187) (lf 1794187)) (lf 8255135803)) (node (node (lf 14161191059) (lf 1144024265844047944) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 936852084572684348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 7231970438291049119770) (lf 16443416725) (lf 16443416725)) (lf 3293453)) (node (node (lf 10404369013426366930962) (lf 102264245846074) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860085) (lf 7231790284410349322248) (lf 68723570860085) (lf 68723570860085)) (node (lf 193522637217886) (lf 8191237177614407335996) (lf 193522637217886) (lf 193522637217886)) (lf 3162443))) (node (node (node (lf 1089541) (lf 878287699444989976) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 9372062992111659581512) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 792710508821479436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 958547)) (node (node (lf 17985404941) (lf 139651064365182) (lf 17985404941) (lf 17985404941)) (node (lf 401455) (lf 135799619190804) (lf 401455) (lf 401455)) (node (lf 663631) (lf 936826796409225230) (lf 663631) (lf 663631)) (lf 16980549821)) (node (node (lf 99516339658901) (lf 139651063988320) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564857) (lf 107760730431556) (lf 1564857) (lf 1564857)) (node (lf 16711868617) (lf 8707800036183045177370) (lf 16711868617) (lf 16711868617)) (lf 3195163)) (node (node (lf 12684861595) (lf 136349106503776) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021037) (lf 6936714436824497684488) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134568224772871192612) (lf 8191291225207982391364) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342687))) (node (node (node (lf 11074117765) (lf 783712106397941788) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 1112503466297262088) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 8707800028486463782924) (lf 13490512069) (lf 13490512069)) (lf 1728691)) (node (node (lf 96217938927759) (lf 107214464090164) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 846775147242684452) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 792714906867990548) (lf 6510223433) (lf 6510223433)) (lf 70927023611969)) (node (node (lf 14429659287) (lf 85771571429404) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 1062971569863491678) (lf 4362543129) (lf 4362543129)) (node (lf 1827035) (lf 8707745998485074772004) (lf 1827035) (lf 1827035)) (lf 3162411)) (node (node (lf 1302559) (lf 7084261378811794538524) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 7674692286165279014920) (lf 4362592315) (lf 4362592315)) (lf 9003074083391570215076) (lf 3473779))) (node (node (node (lf 10134610055) (lf 107212987695134) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 1112496869495832588) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399305) (lf 7231817309306648477710) (lf 14027399305) (lf 14027399305)) (lf 16443547861)) (node (node (lf 97316510998665) (lf 105562445185088) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544936) (lf 936845484885434416) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8043744303020015894674) (lf 936830094944108564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3318163)) (node (node (lf 12416393365) (lf 98967590404148) (lf 12416393365) (lf 12416393365)) (node (lf 4228341787) (lf 8707493781512778776584) (lf 4228341787) (lf 4228341787)) (node (lf 138552693850268) (lf 7305793455477668479024) (lf 138552693850268) (lf 138552693850268)) (lf 3277117)) (node (node (lf 10671595673) (lf 9371783744745506291740) (lf 10671595673) (lf 10671595673)) (node (lf 35738356260913) (lf 999873892657643528) (lf 35738356260913) (lf 35738356260913)) (lf 136354878750888) (lf 85771235647516)))) (node (node (node (node (lf 1597573) (lf 109964250185800) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 9371810782835944980538) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 7231862344203410636812) (lf 55531042054213) (lf 55531042054213)) (lf 1648386739695894574)) (node (node (lf 7379382255801213173892) (lf 107214867365946) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 806234503185203220) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712333) (lf 8707709957593427836942) (lf 1712333) (lf 1712333)) (lf 16980598971)) (node (node (lf 1220629) (lf 1117009268907638868) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 103366106546236) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 8707709964190497603610) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 6862900449933387776138) (lf 1116998270368809024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 8707529810309797806088) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778806307) (lf 8191246184813662093372) (lf 6778806307) (lf 6778806307)) (lf 3293515))) (node (node (node (lf 4630585349) (lf 878297595049787416) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 98418102820912) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 8707709956493916209164) (lf 127008023109831) (lf 127008023109831)) (lf 111830139851395718072385586)) (node (node (lf 6346382602072256233604) (lf 878307492130979886) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 385063) (lf 1112492472388780058) (lf 385063) (lf 385063)) (node (lf 5302181903) (lf 6493947549655459119124) (lf 5302181903) (lf 5302181903)) (lf 8658083935)) (node (node (lf 7822122132367603810436) (lf 1135043458626453624) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 1062958370958917683) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 6936768495413189017636) (lf 14295834777) (lf 14295834777)) (lf 3326235)) (node (node (lf 10537361549) (lf 6198808653873847435288) (lf 10537361549) (lf 10537361549)) (node (lf 106115557073053) (lf 8191093033839028895752) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789605) (lf 999906878006476868) (lf 15369789605) (lf 15369789605)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 878307490923020316) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 98415418540040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614601) (lf 1062926486464200716) (lf 114912455614601) (lf 114912455614601)) (lf 8121131109)) (node (node (lf 7600842271574581174410) (lf 878307492936286266) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4362477609) (lf 891811143516471332) (lf 4362477609) (lf 4362477609)) (node (lf 941365585509941392) (lf 8191201126827155750932) (lf 941365585509941392) (lf 941365585509941392)) (lf 8658067553)) (node (node (lf 14429708439) (lf 783713206245113886) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 129750962987116) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 891802894763343908) (lf 14967070931) (lf 14967070931)) (lf 3309867)) (node (node (lf 10551960982613777399830) (lf 810742501396086812) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 7305793433487435923464) (lf 4228243487) (lf 4228243487)) (lf 15503777959) (lf 3408249))) (node (node (node (lf 13356032135) (lf 878300894658461736) (lf 13356032135) (lf 13356032135)) (node (lf 11342749833) (lf 98415686975500) (lf 11342749833) (lf 11342749833)) (node (lf 1695949) (lf 6493992582353198022670) (lf 1695949) (lf 1695949)) (lf 974951)) (node (node (lf 114910844559501) (lf 1116998270033264704) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446778294416) (lf 999897535378866224) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1531270608053633044) (lf 6936714446720102334490) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3482023)) (node (node (lf 1253513) (lf 11543904352) (lf 1253513) (lf 1253513)) (node (lf 105016045559963) (lf 6051171642093026263048) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 882802292578353200) (lf 53332690001951) (lf 53332690001951)) (lf 3440961)) (node (node (lf 12953313433) (lf 9371846795140289593372) (lf 12953313433) (lf 12953313433)) (node (lf 11806492703664705568816) (lf 7674485122781442850828) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15906726115) (lf 107212585435160))))) (node (node (node (node (node (lf 286725) (lf 107213659177000) (lf 286725) (lf 286725)) (node (lf 12953264273) (lf 1026916384095633454) (lf 12953264273) (lf 12953264273)) (node (lf 12953559217) (lf 6936642381429482881036) (lf 12953559217) (lf 12953559217)) (lf 139104127639781)) (node (node (lf 9740061028098481635332) (lf 107213658783784) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 163831125229602) (lf 846775145766289422) (lf 163831125229602) (lf 163831125229602)) (node (lf 1695939) (lf 738668412804562958) (lf 1695939) (lf 1695939)) (lf 2023639)) (node (node (lf 7674638247921714299016) (lf 1144021520621748288) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 417811) (lf 135801498239024) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 6936768489915630878746) (lf 14295916741) (lf 14295916741)) (lf 3211529)) (node (node (lf 32437539397651) (lf 900818891184865332) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126003273486450842) (lf 7674485120582419595272) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144036915530088654) (lf 8707800048277673082928) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3227973))) (node (node (node (lf 1204363) (lf 136349106659448) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 1116998268757999680) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167502018) (lf 738667313292935180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1056817)) (node (node (lf 1155211) (lf 11543863392) (lf 1155211) (lf 1155211)) (node (lf 1062952877965025444) (lf 891811142442729492) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758931085) (lf 8707745986390446866446) (lf 13758931085) (lf 13758931085)) (lf 2072701)) (node (node (lf 46731190542357) (lf 125357412614240) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 936856486645727300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038103) (lf 8707745992987516633114) (lf 14967038103) (lf 14967038103)) (lf 3293461)) (node (node (lf 1286173) (lf 1035937875122503752) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696718364) (lf 7231817306008113594376) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 59930162520133) (lf 936852085176664124) (lf 59930162520133) (lf 59930162520133)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 1026927927625547800) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1112473779482869768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 8707745985290935238668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007219)) (node (node (lf 1171471) (lf 1135014320159031342) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 936847139119169562) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966989007) (lf 8707601874500905631764) (lf 14966989007) (lf 14966989007)) (lf 140204243140798)) (node (node (lf 1237015) (lf 810731505474502680) (lf 1237015) (lf 1237015)) (node (lf 2023615) (lf 135802974634054) (lf 2023615) (lf 2023615)) (node (lf 136353804779672) (lf 7231970443788607258660) (lf 136353804779672) (lf 136353804779672)) (lf 3309861)) (node (node (lf 12684861581) (lf 8412417942723020161048) (lf 12684861581) (lf 12684861581)) (node (lf 139100905971869) (lf 7305703361494888349704) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676933) (lf 8707863110767084290118) (lf 15906676933) (lf 15906676933)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 1116999920441557020) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061833) (lf 1112479277309526028) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399365) (lf 7231790287708884205582) (lf 14027399365) (lf 14027399365)) (lf 7852433461)) (node (node (lf 114908697059469) (lf 1116999922454822970) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783081) (lf 90168544387108) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107603027) (lf 8707745989688981749780) (lf 6107603027) (lf 6107603027)) (lf 70926620958785)) (node (node (lf 31337759285257) (lf 1144001176435408926) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526441) (lf 6051162634893771505672) (lf 12953526441) (lf 12953526441)) (node (lf 16980336797) (lf 1062939680603734052) (lf 16980336797) (lf 16980336797)) (lf 3359031)) (node (node (lf 10671546511) (lf 7379481341585722294300) (lf 10671546511) (lf 10671546511)) (node (lf 12819325103) (lf 8191246156226359771144) (lf 12819325103) (lf 12819325103)) (lf 16711999657) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 107214061830190) (lf 548883) (lf 548883)) (node (lf 105563720745104) (lf 864793394579767354) (lf 105563720745104) (lf 105563720745104)) (node (lf 565315) (lf 6493947545257412608012) (lf 565315) (lf 565315)) (lf 1135037413930598572)) (node (node (lf 9740205152083657170950) (lf 1135014319756378152) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 163831125229602) (lf 936847138313863182) (lf 163831125229602) (lf 163831125229602)) (node (lf 1794243) (lf 7674638246268285353998) (lf 1794243) (lf 1794243)) (lf 2040053)) (node (node (lf 82814444134824463330082835) (lf 1117002671837872200) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466515) (lf 1112496872717058108) (lf 1466515) (lf 1466515)) (node (lf 1745045) (lf 8191147086930162090010) (lf 1745045) (lf 1745045)) (lf 3195149)) (node (node (lf 10404224882845128286226) (lf 1135006071808557108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026781) (lf 6051198663690790535176) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915261587614) (lf 1062946277673500720) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3211591))) (node (node (node (lf 1597587) (lf 139647641542782) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 9372081002112122585152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 7674638245168773726220) (lf 1630279) (lf 1630279)) (lf 7315529777)) (node (node (lf 147336437276676) (lf 136352529481848) (lf 147336437276676) (lf 147336437276676)) (node (lf 8707709976289488437388) (lf 1062930883906732052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 891790800135438350) (lf 1695823) (lf 1695823)) (lf 16980598973)) (node (node (lf 83417800140907063963435012) (lf 138547794247776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516119) (lf 1112518863486812228) (lf 516119) (lf 516119)) (node (lf 14430150857) (lf 8707755000186771390490) (lf 14430150857) (lf 14430150857)) (lf 3473689)) (node (node (lf 33537050976269) (lf 1117010364996714582) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665325) (lf 8707556831907562078216) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328208785445) (lf 7674737355146901635140) (lf 64328208785445) (lf 64328208785445)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 878294296783290396) (lf 11074084997) (lf 11074084997)) (node (lf 6912548903) (lf 882803942382665736) (lf 6912548903) (lf 6912548903)) (node (lf 44535120453641) (lf 8707754992490189996044) (lf 44535120453641) (lf 44535120453641)) (lf 2056371)) (node (node (lf 1216014783430647814) (lf 900827139937992756) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 104465417232526) (lf 98416626499610) (lf 104465417232526) (lf 104465417232526)) (node (lf 14966972559) (lf 7674638249566820237332) (lf 14966972559) (lf 14966972559)) (lf 70927023808577)) (node (node (lf 5838675991) (lf 837755302262030364) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 114361222824016) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 7305793448880598712356) (lf 6376087579) (lf 6376087579)) (lf 3424553)) (node (node (lf 10537312397) (lf 9371846792941266337816) (lf 10537312397) (lf 10537312397)) (node (lf 9298010295745849426076) (lf 792708309798223880) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079493) (lf 999913475076243536) (lf 134706081079493) (lf 134706081079493)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 900827138461597726) (lf 4764852231) (lf 4764852231)) (node (lf 11342766245) (lf 846753703746043916) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 666610818766503950) (lf 13490495625) (lf 13490495625)) (lf 16980549861)) (node (node (lf 14026940559) (lf 900825487919087680) (lf 14026940559) (lf 14026940559)) (node (lf 106114751766673) (lf 882803945067020336) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 891794098670321684) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 84122774184073) (lf 963862688898400296) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 7305541231908302716936) (lf 1531963) (lf 1531963)) (node (lf 138553096568988) (lf 8191201142220318539824) (lf 138553096568988) (lf 138553096568988)) (lf 3391803)) (node (node (lf 14966841503) (lf 9150395794262824747036) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 8707800026287440527368) (lf 17114325167) (lf 17114325167)) (lf 15369576617) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 107214867136570) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 9371846805035894243374) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 693631317019148300) (lf 1728707) (lf 1728707)) (lf 1135037413527748780)) (node (node (lf 92919001391241) (lf 107214062059566) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915728511117) (lf 98415821193230) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925259) (lf 7231970431693979353102) (lf 1925259) (lf 1925259)) (lf 17114833147)) (node (node (lf 10403111059) (lf 1144024264971190339) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1112503469786923068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416773) (lf 7305757414586021543962) (lf 16443416773) (lf 16443416773)) (lf 3326221)) (node (node (lf 10404369013426501148690) (lf 1116994971833925690) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570860061) (lf 7305577260705321746440) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337444088922192) (lf 8707746011679214305340) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3195211))) (node (node (node (lf 872488965) (lf 878294296514854936) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 9372081006510169096264) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 7231970430594467725324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958515)) (node (node (lf 147336437276676) (lf 878300895061114926) (lf 147336437276676) (lf 147336437276676)) (node (lf 34637904994319) (lf 806234503587856410) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 8707863079980758712334) (lf 5436465167) (lf 5436465167)) (lf 16980484285)) (node (node (lf 117110136316053) (lf 1117018065000661092) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 135802840416324) (lf 1515687) (lf 1515687)) (node (lf 14430052505) (lf 936833393478991898) (lf 14430052505) (lf 14430052505)) (lf 3244315)) (node (node (lf 1286299) (lf 138548129792096) (lf 1286299) (lf 1286299)) (node (lf 106115557138605) (lf 7231862342004387381256) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418382180388) (lf 8707800059272789360708) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 13221601413) (lf 13221601413)) (node (lf 11342766215) (lf 999897532694511624) (lf 11342766215) (lf 11342766215)) (node (lf 110514274869385) (lf 936825696897597452) (lf 110514274869385) (lf 110514274869385)) (lf 9224480056518695862450)) (node (node (lf 6420178585566483398790) (lf 1144013270727770164) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622121) (lf 882795691481915428) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076936) (lf 7231970434992514236436) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8658067577)) (node (node (lf 10671546515) (lf 1116978479159509020) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 135804585246814) (lf 8120705081) (lf 8120705081)) (node (lf 1794259) (lf 882795695508586532) (lf 1794259) (lf 1794259)) (lf 3195179)) (node (node (lf 17044242358287) (lf 9371657643955939688476) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592303) (lf 8191201120230085984264) (lf 4362592303) (lf 4362592303)) (lf 1892455) (lf 3506547))) (node (node (node (lf 11208351879) (lf 1144021518340046878) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 936847138179645452) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646729) (lf 7674539167076483022862) (lf 1646729) (lf 1646729)) (lf 16443547829)) (node (node (lf 114908697043081) (lf 107215269396544) (lf 114908697043081) (lf 114908697043081)) (node (lf 797232803100295312) (lf 936847140595564592) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 8707863083279293595668) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 1253525) (lf 102266125287482) (lf 1253525) (lf 1253525)) (node (lf 8254906427) (lf 630578723212591112) (lf 8254906427) (lf 8254906427)) (node (lf 1826911) (lf 7674728336952530599984) (lf 1826911) (lf 1826911)) (lf 3309885)) (node (node (lf 10671595665) (lf 7379562406379015110684) (lf 10671595665) (lf 10671595665)) (node (lf 70922862567473) (lf 1062924287440945160) (lf 70922862567473) (lf 70922862567473)) (lf 126459139653800) (lf 102263910064186)))) (node (node (node (node (lf 1138823) (lf 117660831580246) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 9371846811632964010042) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 7305649320498383061004) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1056877)) (node (node (lf 7379454313395251101828) (lf 105564660129856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 806241100255068180) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513101) (lf 846754803861651470) (lf 15906513101) (lf 15906513101)) (lf 17114816747)) (node (node (lf 29138736029715) (lf 117657073090646) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996881045) (lf 103362683920444) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672278) (lf 846761400931418138) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326223)) (node (node (lf 8043492070650799079562) (lf 1135012668878323776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 666607520231620616) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 8707755018878469062716) (lf 15504023779) (lf 15504023779)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 837753102903230488) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 806221308240166920) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093634) (lf 846753704350023692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2023669)) (node (node (lf 7526974222789667537028) (lf 900827139535339566) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243471) (lf 882803943590625306) (lf 4228243471) (lf 4228243471)) (node (lf 778319) (lf 7674539170375017906196) (lf 778319) (lf 778319)) (lf 140204578693311)) (node (node (lf 7822230220957885309074) (lf 1144050654123114616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466535) (lf 1062958375723958342) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 7231916400593078714404) (lf 16711852185) (lf 16711852185)) (lf 3408159)) (node (node (lf 12684861595) (lf 6641530511643681980440) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472877) (lf 8707601867903835865096) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681093) (lf 1062957272789778500) (lf 130307497681093) (lf 130307497681093)) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 900805696709787676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 135798813884424) (lf 1384489) (lf 1384489)) (node (lf 1646791) (lf 5682263785514463297550) (lf 1646791) (lf 1646791)) (lf 8121131093)) (node (node (lf 7600842271574514024582) (lf 900827140340645946) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369129474381430824) (lf 936847139790258212) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 114912791199888) (lf 8707709960891962720276) (lf 114912791199888) (lf 114912791199888)) (lf 8658067521)) (node (node (lf 14429642887) (lf 963857191340261406) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 135805524770924) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 8191291207615796346916) (lf 16846151899) (lf 16846151899)) (lf 3326251)) (node (node (lf 10671579287) (lf 837764099160358940) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 7674728314962298044424) (lf 12953575611) (lf 12953575611)) (lf 1108012517094375590) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 878304193193394216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416589993) (lf 135799082319884) (lf 12416589993) (lf 12416589993)) (node (lf 1679555) (lf 7231862345302922264590) (lf 1679555) (lf 1679555)) (lf 974935)) (node (node (lf 11879456905) (lf 1116999922857476160) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1062947930162167856) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304852) (lf 7231862351899992031258) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3514795)) (node (node (lf 1515673) (lf 125355869470820) (lf 1515673) (lf 1515673)) (node (lf 138001394393243) (lf 6493893499862860808200) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 7674737344151785357360) (lf 69825498701855) (lf 69825498701855)) (lf 3522881)) (node (node (lf 12953313425) (lf 9371909845535072895004) (lf 12953313425) (lf 12953313425)) (node (lf 11806492703664571351088) (lf 8707502790911056789516) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16846266603) (lf 85771571781660))))) (node (node (node (node (node (lf 155655) (lf 11543904395) (lf 155655) (lf 155655)) (node (lf 864778000343957648) (lf 837768498280611892) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12953526449) (lf 7674512144379207122956) (lf 12953526449) (lf 12953526449)) (lf 139104127639725)) (node (node (lf 9740205143286557491204) (lf 1116985075893731368) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 19998818338) (lf 882803942785318926) (lf 19998818338) (lf 19998818338)) (node (lf 1794255) (lf 6936768483318561112078) (lf 1794255) (lf 1794255)) (lf 13872528070710259515448)) (node (node (lf 1204243) (lf 109960491696200) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 882808885621522483) (lf 1482931) (lf 1482931)) (node (lf 14295916693) (lf 7231916395095520575514) (lf 14295916693) (lf 14295916693)) (lf 3227913)) (node (node (lf 32437673615379) (lf 954862086713409588) (lf 32437673615379) (lf 32437673615379)) (node (lf 1126004372998078618) (lf 8707502788712033533960) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1004422578034032798) (lf 936845488106897456) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293509))) (node (node (node (lf 1335435) (lf 136352529252472) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 1144019866924875840) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 6936768482219049484300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 663601)) (node (node (lf 1171595) (lf 13087637600) (lf 1171595) (lf 1171595)) (node (lf 1062946280693858444) (lf 936847138716516372) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1941709) (lf 882783600880680974) (lf 1941709) (lf 1941709)) (lf 70926889492541)) (node (node (lf 46732801155093) (lf 126453166162016) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1112503470323793988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430036119) (lf 882790197950447642) (lf 14430036119) (lf 14430036119)) (lf 3375385)) (node (node (lf 15944730714125) (lf 1144024266179592264) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187765) (lf 7305604282303086018568) (lf 106115557187765) (lf 106115557187765)) (node (lf 55531981545509) (lf 8707863105269526151228) (lf 55531981545509) (lf 55531981545509)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 1116976279800709144) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855876) (lf 806234502379896840) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 882782501369053196) (lf 1646665) (lf 1646665)) (lf 2056439)) (node (node (lf 43433863667727) (lf 1144021519413788718) (lf 43433863667727) (lf 43433863667727)) (node (lf 855780697969049742) (lf 1112503467505221658) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 738671711339446292) (lf 14027448463) (lf 14027448463)) (lf 8658083965)) (node (node (lf 1677910035) (lf 83572548173848) (lf 1677910035) (lf 1677910035)) (node (lf 1368215) (lf 999913478498795600) (lf 1368215) (lf 1368215)) (node (lf 136353670561944) (lf 7305757420083579682852) (lf 136353670561944) (lf 136353670561944)) (lf 3326245)) (node (node (lf 1286285) (lf 9150287705672744402968) (lf 1286285) (lf 1286285)) (node (lf 139100905906333) (lf 7674638242969750470664) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676901) (lf 999907977518104646) (lf 15906676901) (lf 15906676901)) (lf 3342701))) (node (node (node (lf 4764803079) (lf 1144000076588236828) (lf 4764803079) (lf 4764803079)) (node (lf 10920724719606218145828) (lf 806241099718197260) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 114912455598217) (lf 7305577264003856629774) (lf 114912455598217) (lf 114912455598217)) (lf 16980582645)) (node (node (lf 9731956873) (lf 1135009370007896122) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783057) (lf 135800692932644) (lf 106114751783057) (lf 106114751783057)) (node (lf 5704933395) (lf 882786899415564308) (lf 5704933395) (lf 5704933395)) (lf 8657838145)) (node (node (lf 1261038683667218452) (lf 783718703803252776) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711688377) (lf 6493884492663606050824) (lf 16711688377) (lf 16711688377)) (node (lf 16980287645) (lf 7231970450385677025328) (lf 16980287645) (lf 16980287645)) (lf 3408183)) (node (node (lf 14966579351) (lf 7379508363183486566428) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 8707754990291166740488) (lf 12819325087) (lf 12819325087)) (lf 15503794345) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 98965711314996) (lf 548899) (lf 548899)) (node (lf 105563720712336) (lf 102266124894266) (lf 105563720712336) (lf 105563720712336)) (node (lf 581699) (lf 6936669403027247153164) (lf 581699) (lf 581699)) (lf 1067481769849749676)) (node (node (lf 9740205152083657170948) (lf 1144006673658003496) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915728511141) (lf 1112503466699915278) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925315) (lf 8191147080333092323342) (lf 1925315) (lf 1925315)) (lf 2039993)) (node (node (lf 10134659219) (lf 1135017066589290568) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 936852081955274803) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 8707655920994969059354) (lf 16443416773) (lf 16443416773)) (lf 3244301)) (node (node (lf 10404368998033204142098) (lf 864793392700719162) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311931) (lf 6493920521460625080328) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 7305793462074738245692) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227975))) (node (node (node (lf 1597603) (lf 139651064135806) (lf 1597603) (lf 1597603)) (node (lf 10773348927598900822020) (lf 1144024264971386952) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 8191147079233580695564) (lf 56630687899719) (lf 56630687899719)) (lf 8657707057)) (node (node (lf 147336437276676) (lf 138550008963196) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433647) (lf 1112518860265586708) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8191291195521168441358) (lf 5436465223) (lf 5436465223)) (lf 16980549869)) (node (node (lf 83418980732527781374738436) (lf 138551552344160) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123072213014) (lf 107760730013747) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 891797397205205018) (lf 16711868629) (lf 16711868629)) (lf 3490073)) (node (node (lf 10537361557) (lf 1135024763506229334) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021045) (lf 693629117995892744) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426180) (lf 8707755023276515573828) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 94568470110236) (lf 13221568645) (lf 13221568645)) (node (lf 3154436131) (lf 891811141637423112) (lf 3154436131) (lf 3154436131)) (node (lf 44535120437257) (lf 891789700623810572) (lf 44535120437257) (lf 44535120437257)) (lf 1859795)) (node (node (lf 1216014783430770703) (lf 954870335466537012) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 855780697969049742) (lf 135800021843994) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 8191147083631627206676) (lf 999913480378695822) (lf 999913480378695822)) (lf 8658083937)) (node (node (lf 5838725143) (lf 900805697045331996) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 114357800198224) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 7674728330355460833316) (lf 6107586587) (lf 6107586587)) (lf 3457321)) (node (node (lf 12684861589) (lf 6198817663272125448220) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808193998979228) (lf 7231970428395444469768) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497435301) (lf 1062963869859545168) (lf 130307497435301) (lf 130307497435301)) (lf 3359091))) (node (node (node (lf 9597689991) (lf 954870333990141982) (lf 9597689991) (lf 9597689991)) (node (lf 11879653543) (lf 1112492471449255948) (lf 11879653543) (lf 11879653543)) (node (lf 1712329) (lf 6493947546356924235790) (lf 1712329) (lf 1712329)) (lf 16980549845)) (node (node (lf 114910844559503) (lf 900827140743299136) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751733905) (lf 1112496871911751728) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 8191291198819703324692) (lf 14295916691) (lf 14295916691)) (lf 3252619)) (node (node (lf 1253527) (lf 92368641196072) (lf 1253527) (lf 1253527)) (node (lf 34638710399003) (lf 7674476113383164837896) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553096503452) (lf 8707709976285125509168) (lf 138553096503452) (lf 138553096503452)) (lf 3440955)) (node (node (lf 122608365592719) (lf 9371756723147742019612) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 936823497874341896) (lf 17114325151) (lf 17114325151)) (lf 16711753897) (lf 9664815171)))) (node (node (node (node (lf 1204357) (lf 105562781081664) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 8412553066105004310580) (lf 319523) (lf 319523)) (node (lf 1859779) (lf 6493992581253686394892) (lf 1859779) (lf 1859779)) (lf 1040487)) (node (node (lf 110512261177481) (lf 98967590363188) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812916909) (lf 78073916481550) (lf 130304812916909) (lf 130304812916909)) (node (lf 8634058124478226382986) (lf 7674692289463813898254) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980599019)) (node (node (lf 14161240211) (lf 1144024269602144328) (lf 14161240211) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 1062952878165819452) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295802005) (lf 7674692296060883664922) (lf 14295802005) (lf 14295802005)) (lf 3162383)) (node (node (lf 102815008792731) (lf 1135009370343440442) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977629) (lf 7674512142180183867400) (lf 35738221977629) (lf 35738221977629)) (node (lf 193522637217872) (lf 882808889648119868) (lf 193522637217872) (lf 193522637217872)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 94568201674776) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 1144050653250650208) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 7674692288364302270476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1007699)) (node (node (lf 86321394720901) (lf 878304193596047406) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719375) (lf 806241100657721370) (lf 3288719375) (lf 3288719375)) (node (lf 6375989319) (lf 999877191192526862) (lf 6375989319) (lf 6375989319)) (lf 1139548161054703804)) (node (node (lf 117110136348821) (lf 1144040758518464614) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515671) (lf 936857586157355078) (lf 1515671) (lf 1515671)) (node (lf 16711868569) (lf 8707863086577828479002) (lf 16711868569) (lf 16711868569)) (lf 3277083)) (node (node (lf 86322065875085) (lf 139647641436256) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557138589) (lf 7305649318299359805448) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906676963) (lf 936856483223175236) (lf 15906676963) (lf 15906676963)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 878300893853155356) (lf 11074183301) (lf 11074183301)) (node (lf 15503532199) (lf 1062947927477813256) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 8707863078881247084556) (lf 14027399367) (lf 14027399367)) (lf 2007157)) (node (node (lf 7600770206283894702214) (lf 1144021519816441908) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719401) (lf 882803944261713956) (lf 3288719401) (lf 3288719401)) (node (lf 114912791199944) (lf 7305757411287486660628) (lf 114912791199944) (lf 114912791199944)) (lf 70926889590881)) (node (node (lf 14429642899) (lf 1134992877669023772) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 129750962896947) (lf 3825541145) (lf 3825541145)) (node (lf 2056411) (lf 7674737337554715590692) (lf 2056411) (lf 2056411)) (lf 3244331)) (node (node (lf 34636696870927) (lf 7379454319987958022172) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362592287) (lf 8707709954294892953608) (lf 4362592287) (lf 4362592287)) (lf 6912794663) (lf 3252619))) (node (node (node (lf 13355835527) (lf 107213927809064) (lf 13355835527) (lf 13355835527)) (node (lf 11879653541) (lf 1112503466565697548) (lf 11879653541) (lf 11879653541)) (node (lf 745551) (lf 8707556835206096961550) (lf 745551) (lf 745551)) (lf 16443416757)) (node (node (lf 11879456909) (lf 1026927930309902400) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 936845487502917680) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 46734814781461) (lf 1062930884510711828) (lf 46734814781461) (lf 46734814781461)) (lf 3350935)) (node (node (lf 101715094446217) (lf 105564660170816) (lf 101715094446217) (lf 101715094446217)) (node (lf 8254873627) (lf 5460875831733246869512) (lf 8254873627) (lf 8254873627)) (node (lf 53332690034775) (lf 8191237171017337569328) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 12953313437) (lf 7822284264148849655836) (lf 12953313437) (lf 12953313437)) (node (lf 11806492703664705601592) (lf 6493893502061884063756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 136354878521512) (lf 105562444947520)))) (node (node (node (node (lf 1204359) (lf 9664815200) (lf 1204359) (lf 1204359)) (node (lf 1017911383462019235) (lf 1144016568389992506) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940559313576148996) (lf 7674584201973245181964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 893009)) (node (node (lf 7379454317793297612932) (lf 107215270019136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 846758097833058324) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432077) (lf 7305793436785970806798) (lf 14027432077) (lf 14027432077)) (lf 17114816699)) (node (node (lf 46730922074131) (lf 117660831187030) (lf 46730922074131) (lf 46730922074131)) (node (lf 6936804533563976614036) (lf 135802303545404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038163) (lf 7305793443383040573466) (lf 14967038163) (lf 14967038163)) (lf 3358995)) (node (node (lf 8043618172539944263818) (lf 1144019868133081152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11658630518499585720348) (lf 6051225685288554807304) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15772459235) (lf 891816088902877244) (lf 15772459235) (lf 15772459235)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 864774700667502616) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 806222407751811080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7896134315035445444742) (lf 7305793435686459179020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056437)) (node (node (lf 7527046280383705464964) (lf 95666840535086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 385039) (lf 1112496870435356698) (lf 385039) (lf 385039)) (node (lf 6375989263) (lf 693635715065659412) (lf 6375989263) (lf 6375989263)) (lf 140204511772894)) (node (node (lf 7822230218758660702340) (lf 1144050657881211000) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466519) (lf 1062958371697426502) (lf 1466519) (lf 1466519)) (node (lf 136353804878024) (lf 7674638258362913259556) (lf 136353804878024) (lf 136353804878024)) (lf 3440927)) (node (node (lf 10537312397) (lf 6862891440528599253016) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472861) (lf 738665114269679624) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 8191291226307494019142) (lf 130307497681061) (lf 130307497681061)) (lf 3457381))) (node (node (node (lf 1105927) (lf 900827138327379996) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 806222408020246540) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 6051198666989325418510) (lf 13490512009) (lf 13490512009)) (lf 8121131061)) (node (node (lf 79724190736521) (lf 102263910301754) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526761) (lf 1062947929356861476) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912791167120) (lf 846758102396534804) (lf 114912791167120) (lf 114912791167120)) (lf 70926889394241)) (node (node (lf 7895918115861830975622) (lf 86871083057182) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 5239505895649074839560) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 8707800041680603316260) (lf 14967070875) (lf 14967070875)) (lf 3309873)) (node (node (lf 10671579279) (lf 864785696924631068) (lf 10671579279) (lf 10671579279)) (node (lf 12953575599) (lf 8707745983091911983112) (lf 12953575599) (lf 12953575599)) (lf 16711999717) (lf 3449251))) (node (node (node (lf 1122313) (lf 864783496760524840) (lf 1122313) (lf 1122313)) (node (lf 11879653513) (lf 806229005224329230) (lf 11879653513) (lf 11879653513)) (node (lf 1794253) (lf 7674584203072756809742) (lf 1794253) (lf 1794253)) (lf 2040055)) (node (node (lf 14026940553) (lf 1135012668542779456) (lf 14026940553) (lf 14026940553)) (node (lf 434227) (lf 96765613596720) (lf 434227) (lf 434227)) (node (lf 1531287650685190164) (lf 7305649328194964455450) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3547567)) (node (node (lf 17044376608787) (lf 864786795630952494) (lf 17044376608787) (lf 17044376608787)) (node (lf 855787295844221082) (lf 6936615357632695353352) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909938719) (lf 8191246178216592326704) (lf 52232909938719) (lf 52232909938719)) (lf 3547567)) (node (node (lf 10537345169) (lf 9371846796239801221150) (lf 10537345169) (lf 10537345169)) (node (lf 12953575613) (lf 639588121490604044) (lf 12953575613) (lf 12953575613)) (lf 137454793089250) (lf 85771571191836))))))
set_option maxRecDepth 524288 in
private def p25794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b84452442f8ace10ba299c0a7014a09ec13b8532885f19bc0548e1f05ce12540148027105a10bc34a8501106e23ec1b2882587c610241778824906f1a042f285eb0b4238d2217c2e7091600a400e8837109214e429e852f087e179421786cf11be2344430884311da0e440918cd6885f122c00e8029087e23a446a88671242244c42589370722048c2178cd6906f009400a877c905b20b434a86c4905b225c48586c58dc2222a173c2e70d8a20da3d3c267065e37c43a4476383b60cbc705873e8d8b1d8c10287a705ce223c362881f0d9620b2447c7630402124c2418e2e8f4f0b9c44787630926120c100856e8ecb0fa43b2431585fe0c5237cc6f90f4d239e34088e68f4f1e9c27e48f38fd61e9a473c6950d7d22fe18383b906ba19c4191474f8f9a1d3a3b2c0a906121a7c1c34701865e1d9438087d90d111f763ef87dc913b0fbc28f858691171b2449847638926120c3b1856b03860b9c3b188970dc2120c249856b0ad2222c05288a5117e239c35782a8912f1b84479488b877e0f1c44e484f82d21bf43f14327860e0c9a3b1c2e70a1a142c47f81c911161d8c173883791e61b84173476387120b9c33c83b9077a213c44b883702460bfc1a7865f0ec523fe37088a5117e23ce37188f2917f029445788e7055222fc36a892c91cf0bb440f48bf814a009c00a82a30c12090a457c30706ba0c8a3b1c3150ec61be43ed8688913b227437288a49117124c241856f111e0eec445487f90fe1f6a447c88f125a1b64479488f8dae1b9447f488b914a1b5c457477d8a1a0502362c6810d891bfe37f877c85f30be40b447cf8e021f3c31d48878d6e07242b548838e5221fe3f5876290071a7c361474d8e021d94197472b8ef61f7c3a644ed82ce0cbc6f8872685f31cac3ef877a85cf0be444384ed10fe0b9c401487f8cfe14dc44186e70db621fc44586c587c61a5445f86c285cf13b471f868d0d1e125424180a7014a38ac08288830dce1b6c43f888b07c60b9c17684050d2a1b1435b85df0c1d13b644786cf11050be671f82f909d9212649e86cf125113b62768829905224c436888f290531b9c367890289db20a410284ec905338ac41484ed05da211e45886cf114920a605380a50a670414276c82d0d9e207a17cce3f0926120c05380a505f20f8c48e8e2b09da14cc0828825103e1a3c29c86db081220a41df856a8a6713b448e82f90a66209417688aa8a671a3c2f185390a660f8c249848b0d8a211c0fb85870e5d211e24984830ad51b163408027003a096c36286c1108e201e326834a8df70d5c37d44ed923a38ac17c8e3f09da201c424881f05da2292424c0a7014a041440f48078d1e38ac1f180a90db6242c34f86951092243c48388e70106201c5d48371080a2f4a485c3e31c95201e05380a50812041441483bd100d211e012801d0a4a079c0af44ed9c561a044948545108e151c2fb85f912161b6c33984ed0b3a134c041893914a21a5432a4e2b803a005471549278d021b1248ec2f9040a0f8c34088250a6e22fc3618695103e1b6c41449078db6134c48748ed923a249c2178906917f124c24581fb0b0d22e633a832485f30be400e8015107f11d471442f99c821a5447d86811c7e391472182f90d7e3904249848b090600a400a8e471c9e0fbc10585870ace14cc2918427107e1b9c45f88431c62241a41fc8b9107e23b4718c0831c61393e7208e4d8d2a392e34086c09c87390c171889d0dce2292724c449149d391e249848b03f214dc2c34e45814e02940828e428e5f1a043974e43902e1b9c40f4e419c821b9c36d88fe9c8323cc36e892c91f723ec37389289c7f122c2418e3d88de135a397c3ed0d891bf637e872e9c772ee42248bb49c7314242134e3786121a0434f86549c6338c471b8449014e0afc5c14e37814e0afc5c04e358d8238ce19d865486430c1c1904325860e0c92718c0a7057e2e1237dc2690e9e1bec39681689c5f14c42b54e2d88ea0272715c475013d38a60bd809e8f5b1fb43d642cd8d2a1b02165c2cb06820b32713c17503860842712c21b04b5388e2ac819c9c4307840ee81a106120e04323834a863f0c1c18f4e1f86121a6c1c24e1d86120dfa3bcc3d507f60cbc6f887789c3711e405a8ded9bda1e4a70cc1c30a2e15aa70bc1c700aa02f270ac1bf014a014405e4e138a4610fa708c0a5053e12ac02980be8f871f0c3c2c7d70f09383e1a084089c1b12a402881cd0179376e02a8dda9c171f7c3b4444188261102704c0a500aa129405f4e07852202fa702c0a701b1377e0528dde8f231f9c3a946f78dee1e42377c0b10e1e1bbc3c2841e9c0710342d5841e9c0310342d58047083d1bce379875a9bff05c409c4dfd808e103420f822f0f0e1d163d887449bf71abc32a47558fd21d526fcc2b7019937de0668de19bc21d526eec03f1bba02c26fac04704c2112c03380889be70acc14347d184fe02723c5c7eb0fa11d863f3878a86270c4c19787611be31fb43b24def8ea637b63f3870a9bd701b40664de98e16379e3f387169bcb1f9c3984de38e6637863f487189bbf127c05f4ddd845a1d0e38784e18fae1d0a26fc4c701b10cb626f847b09c10cae195832d07ed1ede3dc87b684af1a0c12b834a9bb712942144dd987ae0fea6ebc68104b217720a9c52b02a6151a6eac5990b61374e13e826f0695) (q (ReplayFast.packedGroup 6 0x11443fc4e7f8e1a1c62455c4a1115539f62a98e7b899220da447c0a7111d036607580a71c4e05d4286840704121fd403a82c301b239e623d84870ad539de07580a703be388c106801f022a100420380d51ceb0b0c1a54801899a2002739c5b90b921952738c4110a1210aa737c4cd0aa6200237bc01108661bdc37a470d8fd21c32730c1711cc1395607e84751ca939a63f48e689cdb01b420787050e321e34043808901960334219814d07b6092c3d34e6b808216ac3774e6980821c32733c7050e32021c065816103a60822386c70d0161399628485409cbf03c472f4e619cc204ea425c0a501ee12a442540b38fd21c3405947a79026021c1ab87a69cc7128405280f71c2d398600f80989cbf029425481c7009202f2384c7770e11397625080a51c2d396e0438e598a3605842a04e579c6602ba72ac17b014709fc050c0a10026028a729c66d0d6d394620884a10a12016c213478b80ce204a3b3c32f0c761e2c3b34e4f84f20d2a123c2a9047f091c00c823e9c8f155432a49038972240a722c2810695390e1448e418de61ce23bfc31102611dae197877f0ed51cce3f487329c7f199c35b4e3988221284236804f1c7138d63828e338fd21c32718c415092d38be208805b08511b2e47a89050d9623f2715c5530ad5223e0ef888e9c3311cc196491d88de23fa3a9c91d0ea5382e46f856e87070c241f383829be302e440c499b933e2664365899a9bdb172c1214cd78326002c145493d80a206dc088814092730dc45d4493780420902390c023092d1c1e3f48720811f1f5c383808d811e0004046493188de0cb2496c0ed1253118c47f47238fae1c8a490c109032524763f3878092271ed43d7c7df0f5d243e12982c887030c241c0490b8aa615ba483c05f010d240e25984bd1b7d23fe24d84d891f700b424b48ed82c204ea474c49b11a915962b2849691bf1a6c1c048d9882e195246ac47109b123461b284088fef1e443e0447788ee1fda3e5c17101351dce3e5877287430dc41d047158eee1c52458c1ab016522ae284856a90ff029c43f48a58aa6162a44ec411094a01542e58428911f04447114861814e218243fc0e101ae004c42c4869855208f2430c06f01ce035a42cc4a9014e0384425c1c70179211e01a80b0907b1a143408584905307241084817834e1fda409c03501111cde3e587369017144409d42f1851e0bc2401c30d061600c23afc7b10ebd20060f585868ffb010443f4177850205dc04f47f980b2128428b84268feb07940f4834a8f8b1ec43e2458d894a030a2c4c58d090e16223f9c4890922161a3f8c68107d2200a361c6810d851e96183813306c20c8a1bfc30906fd1c5e38b87e70e050cde19b833303e11e763ce84788ecb01043adc0b10e631354345c7150eee1e921bfc3e706fd122e23784d886f31f5c3834183860206041bc40c98a9a07640c740c7892602a4052848b014e30cc6888c930d16032439881d91b16162c3b28847018e06940ff820303921fc46b88371015b02b438987b10eb60a22063c8470192122c24980a91a22029c649873103b2362c2c58765014a30cc3f9818103061fd405887130e2a1ec43bb875b0f3a0a2406384788fe7124c064848b015234440538c930e6207646c5858b0eca029461982cb0fe51fde084818e8e63029c16587308fdf219c058468b8d16032440047838fd21e0a345c7ef015234440538c9303b2362c0e980a51866124c245888f0ffa162c3b2881306e235c40e08cd3007a02bc38a87770f3a1fdc345880a8fef031c40b47f1814e324c0548d1103aa2c0c0528c3315fe0ae4063882906e235c40e08cd3007a1fc40578ded102d1fc63fb87f90fe120a641e87f911b1205e0c484788fe71fcc4298859018e062423c8ded01651fe61a987788e6303240538c93057e21a2064c829111e074c0538c93160602a468880a518662bfc3fe81f303ee205c3fc83530e622f34425846b08be35ec6c0804100da0322398c8290ffa07cc3fc81f7102e0d4c44781d3014e324c58180a91a2202946198aff006a0184064c0c90fce042e38580ae81931c5c3988861019211dc15c818f02161de244bc18f1bca1c2a43fc87f015d1ff63fe888f815234440528c330926120c0d281a719a6222e286856a90ff1074433c7150eee1e22414c0a91a2202946198015004a20a40d281a719a607e4286813a90c3032c067806b00d21de2423c0a51866124c2418041007a35ec70c8cd29053074c414482d8f1e1f5c38d4829814e324c26082bf019e1c643f4870d014a02cc619468b814e0b2a2b3c6790d1514ce012801502ea04ea1b4c5b70ca90c5643f831485cf0da441482e706d220b433f86670bca00a424a80270bd614ca166c68107c60b321b4c369077a159c1b483bd0cfe0ffc16688469097007400a884382f6026a41bc5230b0d20960bd820a8d83140432a45338b421a543608e330d2a124c24588e7113a1b021b4c2e706d20c1c1af86710646124c241850d085f070c2b5436985ce12542498029004e0094217882506d2199c2f785eb106e122c24184d7108614cc41448378cce1a5441b84f30a3e239a299c0a505d20a8c20483e30a65210e24184950c1e1adc45286950d9e22c2412c2e7105a0d9442189290d9e209449e484385ce20b41b286c507c610241748566905b225c47d45679156) (ReplayFast.packedGroup 6 0xa8c02d85cf1dff114c2144efd8a86178c2a0469380b6173c215418b97a63664033840f04de30dc01a81a51b4618045878b1309723bf46c8844b016a1c4c38787150de60de43c2841d083e062c6b58df50d25062e6d182931a9208540c54efd9b3209bc5e98c37006a06946d184a31dfa35ac15182b300b6173c05a842908561c4c387844709ea1bcc1bc87230f160a1c12e800b0426090c18781370262336277ec1a517a630dc6cc84b900ce103c13780351b460a4c6a48215031602d277cc75702121bb20c5c7130e161bcc374828b0dd6062c0da8d169d5f37a405a45659c0a07d406e426f97a630dc2b28d9104de35ac77c8eaf192d0da62e183689d5f30dc7578d9900ee132c0538413034a00d405a8715081a368c77e84a7038606d424b8cd91a2e17f43eb80dd1dfe1e7425e8da10b163c061f68e4a9dff15346d085230fe53bf603b8413034a30dc01a80b50e2a10342a4879d097a368477dc45d0f613be65e98c370aca36441378d6b034a00d405a8ef78e163bd66f387d49d5f069401a80b50e1e1e141bc87130de61c542068da30c022c3c589844b1bea1e5620e841f0d27198425c82b31be61e74144821909ca1a4c2d887990f2909be0d28bd3006a02d438a840d04de366477a8c9701d6237c0f581df1d5e368468b854d0f393bd60d28bd31ddf00d405a8eeb8e16379c447c4c1111d09be0d28bd3006a02d438787850e16379c6d18b11162a112c20f85a31dca325c1378ed788f63a8e244860e8acb2f4c61b8035034a3bac6a482151dde368c251856519b201642e28ea28acb30dc76b8eeb1a9208545e98035034a15942448ef5192e01dc07588df1c0a074c0f581df055e368468b82870a9a04243ac8737031d159661b8ed71dd6352410a8da3094610445e98035034a17143098ef5192e029c26585649deb0afc779c0b51de337bc1434ed79dd6352410a8bd3006a069476b8eef9ad63b9e05a87130de637ca76bc1a51b323b9c64b8b11162a3b5c244826f81d63bbc13e826f0fea035c06d8073058a0d2a777c0eb05f60bd420081f7080e0b0c776c0d700e60d2a76bced71b453bae02d8da31dd3128c2e78e709dcf2f4c01a80b50e16379c772c2bf1bd51f5626087d49dc71cdc23c4ee1881a019c22586f50f12107276fc04d01ce01bc13a8e2c915f129c13b85c70c2a0bec11f86af115d143e2fe85fb0a07140c28786549dbb111c421415f8a4e057a76dc04d0b8e090276cc5c70c1d0266120823f004219dc3d280989daf128c2e2860e9dab014c14880ba9da709ec04c4ed18b56085430187f7050d05662d58109081a085423c879d0f261cdc3a38785031e08bc094842282ab05540ac80309d9f379c0654ecd83c21f4c0d04ecb8d4a180a764c0d11d8f37841434ec58b963b0e02a84a91ce13b0610a828688d711ac2134ebf80e200c275ec52308793aee38c80cc9d73112c20e4eb782f6028275ac2871d671d743ce4eb1894a015405e4eaf897a13046d081eb192d3ab623a85469d5706bc7544e93857e0a1a2e8c1af1d2517062e085d10ca93aa6088819c9d4f00d40574ea589420164751c51708553a8625e8da09d373a6c1084e9f8a9a1efa74ec06101953a6e0b581730695368e6d1861d1b49089611286e89d3301840664e978afe1baa74ac4cb00ee0372749c11102753a1e15880ce9cd709ec04f4e218b16385e34f83e90701384e3ef8d989c17076406480070195381e22e844091bf132c03b80d6912f1c2c6f3888f80c23a1a3f6c40f0dd51fae06687e980120a1a3f3cde70fbf0ac46f547d783a607ac3df854d1b411f560308df88f4f00d43d347d38612382a3e6c0a91c411bbe02086ee82a71a140a947bf807a225a3dec40d1cd505de02581768f7312a470b47b18992384a344c0a51c0d1076206841c884310342104423881a108a20fc40d083d147633e851c8d0f19e434344378cf21a22218c40f086110d62078436862f103c21a42ff85fe0c5a219c40f08651eae0d7888e8eef0c2446f432f8fbe0cba37ac7770de91d763bb875c8e8f1ddc3a3473b8eee1cea38ec7770e391da63f4876880231fa4008479b8f721eaa3ccc7cd0f7d1e5e3f587bc8edb1fac3b6410d8fda04323bac7b10ee91bb63eb86ec8f1f1f5c3c746eb8fce1baa374c7e70dd118ee3ea863a8f2b1f4c31d44798f3211e23c9c79708f11da63ca84788e3f1e6c23c46eb8f2611e2197c769065d043638f810c80231bac00846f58dea0042378c6f100211bb637680108dd31ba40084e91836202f423f819c9bd712ec6f54e8f809e10a22c6c0a50b19388e0548e22833f02a40cf419b8152066a0d0c0a90341068e05481a2888b104c222443d882610f206ac0a701a9037605380dc8d7f1a0435f438786120e1a1c2c30907090676054819c89e7105427940c1814a0302061c0a5018502ee05280ba884f10442134119861a0462191c3070645177634185dc8887104c221443f882610fa2d0c4170b4110962088424885710442154429882210a210fc30b043d036e05380da81af029c06b44df814e137a05fc0a5017d02f605280bc8a571a142954e8388223a0a3fcc4110ff138360528e0c9bb710446ed4e8d89ea15aa745c035112f069c084889701693a263c187049d0f0afc0664e858ab222aa741c05b094214542e8842a9c8f155c7234e818826))) (q (ReplayFast.packedGroup 6 0xdcc1bb87669b43111c0a180a501c21ee46c8840d1cbe2f4c6d184ab01323664033808b10fe0824243853b0ad5022e6d1809902862c546a484ab01c2085470a8cd9040e35ac1308b1103a607ac0ef8da11a2e04242a686f100221bb43a287050e6a08a40458123031d1f9e6d1809902862c546a487e7186f1f5c38c4b1589560a7c02980c29623368c0a184ab013200cc01c80c3053e35223f3cda30132050c1038d6b1cbe1f545e94207895603dc14c80c08287050c0bd82068f9b176c221420782863c7404c8b11162a028c3e68c9700de039c050828104e2081a3e6c1430f9a01c47918d988f9b050c3e68c371b463c741898d910082384c13d80b10e16379c3898745050209742868da3094e352404c813d061e0c8411486af00121f9c2b847cd8286384c138828119b23c8c6cc8c371b46050c78e83131b220104058870b1bca368c25384131e3a30dc04c8b11162a1ec46d08ee91bf6345c2ac856b0ade142c28086a90caa3c342ec85a100561f347114f2382863c740518d6b186e368c1898d911e4301043924225844a04c2709c1431e3a028c6b58c371b460c4c6c8804101621c2c6f38f210096384c04f4f21986e368c0a18f1d062636440518d6b008202c43858de71e42384e0388e129e43050c78e80a31ad6336404f801b002e30dc6d181431e3a0c4c6c8804101621c2c6f28de70fbe36646d184a71e3a30dc04c87b11b4237ec68b8ecd8ab23b347114f1f83b21efa189c4a30625028e07e80a29e3b11d40a14ed3809a3b4a78dc4bf03b2033a103c7f501aa081c78cc3df081121860f584cd10c13c4e0588f0f90ce107a786c5fd1d2717ec32a4dfb8212069c06447258e4a02c23ebc75505d308547494143986e2f4c0a182e9014e02646d18b11162a129c3eb8413099601dc220843f0bb214846fd8e470d5e142c2b94dfb894e125c2b785fd1bf522be72386550bfa125a3ebcda30fae35ac01a809916222c546cc840f00ce20b47868d911db635242e384b9115e152474dceef108d1f5e58a8b111b4603ac04c87d7099601dc78988df1c0a35240e981e903d607940ef82af058608541a58da11a2e0a1c203854d0eb21cdc40b8e9b19b11f5e6d18d99081e019c4168f0d0fae3642784c5a3083d3b0e2518f0e85d330dc64b814317a63b0c7848da3094e2f4c030809916222c5477488470e16379c3f3856b0ade140428586a90caa17ec2ec860f0bea17c417582e90a7a08423f3c5530ab2368468b84bf0fcd3c5678a86549e2f087478ac5d90b413c4e2e384a7052609dc76c86150bf208fc24885fd0bf61abc1b1865506461404290811309e53c4601582409e1f173c7174ec3986e325c7618d98905b129c225882d1b213c366d184a7105b171428484248bc720b46f5414388ba178a09ec143002e04f2785c8471c6a204a784cd6b16272c4c3ea4f0780ee132c07588df1c0a0b0c3fa840702fa084216ec3d705b93b7e0ef80dc8bc730dc5e98edf192e11a42f18d909e0b129c3058f038d5e38c63548e471c621952779c29304ee015c120802b0275178e6cc8067081e111c01a87d71ad6178c76d8d488bc72c545888da301323ba42538d990972111c45784910a92154c2aa85591a2e3bcc66c80570a1a05d42b9813b0d5e00ac0878e470b4214ac2f185429de712e420781a71c353bbe375870a915f129c2b7856b0d5e1aa427a8501083a19543c085fb043a1d842d085d5062d1f5e58a8b111b46026401a80eb01b239dc66c8d170212069c4578d490fae02d4104870b0e1e058437483790f0a022c111841e9dd3129c2e185b71c8e15bc2b586a90d813b9e1f28776915f0a4c4574edf9b323b0c61b4edb9bea38d44234ec397a63b94589c719161f38cc42347e783b2032a3caceeb108d1c963f3870a88ab016c774412f8de61c9204cc1c7186e04bc04c8c9700de039c22a88df03a607cc0f581df1b42345c2a687bf19b2012c76d809a88ab026464b8c37034a366422a8d91008202d4389870f0e2a1bcc3c28d91081e04bc073806f1b4618045878b1309721e7476182af050e08546a4804d1dbe35ac76e840f0f293b0e09780e700de159406a84cd03be36842a68d1688ab04bc0278099192e039c037846d1085026661b812f034a368c04c8d991d8611546b54edb88be04ba22ac2b109823b6c6a484551b22010405a87eb8e261c2c3798de70fd5115625184550b9e3a3a76dc03f042a3b9a761c12f034a368c15f8edb1b22010405a87130de60a1c10982151d86352276dc4a308aa0c4e2e28e8e813330dc0d280b31ad602646c881a5008202d438986f3025e02cc6b58da3057e0c4c1438d4904263b0e14982751db502ce3ef80b30e3102666d18c37025e03f404c8d49042a00fc036840f034a070c0da8cd91a2e0424750c6e902150c4e15f83128133013c25182930b9e09d404c842a8627069401f8ef284df1714761412f838e04ba0c5c0f705323822097c26f17a630dc0c58eef1e0636440d28035016a1c3c3c287230e261bcc38a840d099601dc2b282af014e104c6d18b0f16260a24143800b042a085c25381c3036a336468b83731d42125c303856909ea108c097813102c6059433183129d4315242a98ea10f393c0e6d184a3186e00d478184cb00ee159415781a51b460a4c6a48ef3842a3bca777cbd3186e06947778c969e07) (q (ReplayFast.packedGroup 6 0x3d7e1b8879d0eba0a227acc24b0f4d1cae03384328d330104057435187661dda134c35104d1185630082a68a6f117c04f8537087d183630684810c2909a6134872b07f51a5e34b8699092d3cee22484d49dc3104425084969d5312a40e3856a9d1f197c21b4e0380ee132c7024dd587da39321ebc3d707ed351e24c8e8e878b0f143d24c35824e059a1c1c1970705303e34a86c2980b127426b4bf983b215347af80ca94df391c3548568857300fc058410d81160ae40868a6e95430a440614a9f89e63a4a537c08b0c462f62536c79d0e2a02c2274c6a50ad1043608684b30076111c2748d6901ee1a246a3840d038e081c6ce8e030b561e1c3c087c50dd6180c2a48c348d13014c344491389121d2e3f9858507de392a274c06700761034223874b15d22bac0e389130f021e243c287610e121e8c18b8433010e022426a85d5029a09742748d6f1dd217cc6b885390b2215ac2a98d6c922700ec206841d09ea15ac2a485531ada35c42c884d51eb21e82274c6290dd613a42bb8593122614723a5c61f0e95086610a82178432085c275474b8c463b3c6d546359e763aa2275c2670e9616c2086c4b309d635a461384470c3e04346648f831ade019c5758ae90076111c382878d0f16021c18b825d02ca17546ea81a5034e3ba47b88d0489d712cc275863494d703ac0f5820e8c6b188c6cf44eb888e18d427546398386036231ac50d00ce10340868a6f14d6070c06c856b17f215242ac8553181e30e40ec80cb1eb21c62086c11b00761c34033803b081a1c143c6808701120c5c219814d06ae059c33d8729021a23cc1818635060a18e427e8ee08aa306d473b44eb8076103422385511542301454f870d02190dce248860e821b019c382878d010e022418b8433029a0d5c0b3824d0e4e1cb43a78267042a02c438583730dd213ac08645518c3e019c01d840d1f021e0c20f841d0cc213d427b8f830aa2303c534c1b50ab215aa2a8ca6d14d204240088215043216c43dd87cf0aa23d627c1ce331ecd3e06033803b0e0a1e340438089062e05947c08dd5024a10743c487151ecd3e063118c3c9bab093420680af0ffa1c3c27c811f0f0a3a8420f82671baa1d2e3cb874a9eef12442b54f718be6156429c856a9edf06dc7544ecf838e081a585c55903410ae615c808b08d22c2c6b3416f82fa05bc1a54c358d4a15ba585c1c7040e36543148d968ec73b3c38142b99eee3dbc3b182b908d230d2583c1af03c63aa215cc08b0966111c01a84691ace3e043458d13006a3dc40ba8b07161613547c182b919293e0e07581df04113e065838b0b006a046c1b980b09de7171c7794373806a019c389870b0e1e1bcc3b0837908660c5c3c58373010d3dfe33f85f29d27185430786971d253df62e58ea486e70534126835702ce1c9c396874d0e9e0dcc1338f7b842a0a2a7bcc5c51d491d8e3b18f7788d22f3a7bac2771ee70a4c17d4ea1842a3a823b1c7631edf11a46c74cd5899a07ac06b47639ede022c259844708d2359c66a8c3516162c1c3b18f7301d6325434584d505730ae40584f739ee2344c5838b0b00ce02c43878e3306f21e8404384d502c20ae410481df19293dc60da8d128ec72c1c5858067081e069c08480af0e161c3c7198de50ec21ba41bc87a10866085410b8087011213540a687a706ae0dcc13381930ea215343db86230b250af60f5820c8573019c385870f1bce1d841bc8e99019610cc043808905720af40a7857b06ae1d8a7b7c035006e30127b6cecf0f3d3dae07b8e148e8f1d1c3e34f69820e0042116c21504591a2e34580b09ecf00f405847e98562379c3c887e88ea7011c3a98e029ecb007c04f4f638f0610727b0c2b305113d7e38e879c9ebb17141524f498cea3d22771cee303250dde1bb81929eb7144409f4f5989721da2709c051094a384a3b5c76b0fc93d5e2ae84969eab011c2d584229ea701b425d80ca9ea3149c21f48ed8076107404384f511d93d3e23a80a09e9b10343b44f4b8aa607344454f4984760c82189c46d0625384e2348e129e8f11a43fc4f2d8a223cb2588c1a1162206727a2c0710826117c3d847e98fd23d0e2608df89e830d3c3434f3f809206ec05e4f3d842a004277dc0770d3f104c77d43e98d3e0fa47254f3b87ce068279cc2bf1bef37dc1744f37853202fa79ac2bf1d913cce2de85cd0ca93cc615f82e91bc237aa797c5091e5b11442134f2b80aa12942848469084d39161388e449ceb035c73a8e049e530d841914f2787ca0e02792c41b11ed3c8e2838f0c9ceb0fac73a4f1d837204440d04f0f8aa615a23cdc7051c663a9a281c427085216e4281463b8a9a063a21ac317086a12dc28e454f8a9e154427e879b0c753be678684969d5f19ac34783209c2714442134da380f60d2a6ccc47701953646088804b1ad714340bc813a9a930f9c1c04d17882e3c1266cc51f09e5325e75780ca8a33129c35785190ae12f4e2b881a116230f9c3bb482d80c2021a3f3cf0f015d1d9e02080b082870ac47604099809203c405e408b9b4602640a182070fce325c070885900261d9c0458d990f73132c46f8e05088207a42ed82c881171d9c6d1809902862c546a484ab01c2085405287b91b22103470a8cd910b2005c72f8bd31622081c6b58067105a022c7118d171df237ca6d0c6f30de11d9e22e8da086ef) (ReplayFast.packedGroup 6 0x4862128dbc8007316c01a8dab02c207fc10281f9000632e407680eb1b9e3634058870b0e1e379c1bc8fd7024215ac2508dbd089e023413082471ac9048662d8dab1b9e04841b682a913b504862ac8d390a9200d4058870f06f21c2c6f28fad032633dc0038ea50241000e1c18dcf0936040c2b58d8d0aa615646e88d39035607644e989cf05aa000a1c1c061006a02c438783791f66021c6de84471f8104ae5fa81611b56038407c8ea91972373c2a9855900c212d46e88d3903b23a7438c871b1c660de47e381219f6636f2047c17b01071acc3578dab0cde199c04181a50386071c0da8cf718b634e40478547024211a46de4121888e00f405a87130eea1a947d1812706e20e8a047c083034a023c35781c319ee071c62d803d0cda19c43598dab00ca02d4387872306f206d469c81090cde199c09683111aca08fc2a3812117ea03f41544121888e3f4c04340838d661abc6d586710cde04f467b8fd10d5e19bc338813d19ee019433686b30cce18fc32b8083137626f44e189c5138e20c41ac8227074204ac09086871aca2fd43f08e830f3236f42d8841b0b36270422e846f0a8637246e7851b00ce12bc37b40838d5e19bc338813d19ee01943598dab0cda18fc23b83110742049c6b28bf513b23a0c0418dbd1f46316c7548559070511de04786710cde199c31f864313d227b41ad865d0fc61edc4f585430a8e164c22e85751f6e14ac0fe834313a21b0c2be89ee874336ac09e8cf706223594026824300560e0c2ac81a11a9206721c1cdab1a720e141b889f1024e26fa1b7c057027e00ac121408f8d661abc6d586710cde023c62d84a91c1a0dbc67b408f80ca1acc3578dab0ce219bc3528fdd070633dc01e8943016a1c4c38587751bce37940478bf5036a34e408483a107e2083c0e9818f031a11dc2a6838b1ba225a44308269019e32e2383c06100ce32e46e488df03a607ac0c7854d1ba1023e33786af0ce21acc6d58fdd070633dc01e80b50e161d84333854708ba023c0338dc8870719bc33889dc811f151c2a1845d088e11bc28d8dc91b9e12bc21940658d661abc338866f0cda199c04780651fb2383467b84a91b560dbe0e380bd1286014c6b28311130e04944a240658cce1acc336866f0d5e19c40478fd91b5618fc62d8ead17ea1c1c6de840d006a36ac7ee825d16ae2d6c057870f06f23f242a3844710261ff43c5806100c601944ee8dc9197233dc46f894302ca049c1c181b51316260469c865d06de1daa383c25d0e0d3ab6337808f0cce3ab24a8c4bb1f01250e4a1894b024e25427eccfd91fb62fd27eec1a5035a04f467b4fdb81fe03f46e786271b193f6612e8dab0e0e36f401d8fdb0e0a38cc3998fd919ee3f0c62d81c71b5612a40708cb91fba15aa7efc4b509a93f762a985591ba234e40d4810901913f6e12e85470076111c7e980889fb304f40d281cd015e316a7e9c06708ba37224eec1c302791c1e25089dd1d4a10ac7e384251aca33dc01980550e261c3c223831118b61d141bc8813001208a2047c25d0d661abc6d5866f0cda05840bd8bf50e0e3f4c6de84a11f8e10943878447011d3f4e5fa81611b563f243818de71fa63f5e7eb8c5b035a06ac67b8d3903f23aae2ac8eaa9faf3aa407080f90aa6156465c8dcf1ba234e425a8fd583b23a727e9c16117ea3f2438187051c6600ec0578c5b1d5203842a98559197237447058d389f9309740468447089e112c6e78dc91f8b126c4d0c4c309ad1c1e357817b17ea058412e86b31b5619c4337866d0cce190c4d08447011a1c1471987071f8e36f401d8fd319ee3f242548fc49fa71abc0bd8bf50cda19bc3598dab04ba058432186670ce22684223808d0e0a38cc7e38dbd007638340588c5a9f9305846d58fc91fa306a40d68d3918b63f3e2ac8ea89f9336ac0578c5b1f920c446b28fcd80a63f2e0e380bc9f93252c09681bb021234e27e3c4a11d4a10ac67b803300aa3f1662d8fc3835a02d24d0c9a11b7a3f062508424934326840a98dce93432fd401d816104ba113c4c289a1011a1c14719817519ee04a44a780af038e316a0a9c49b0a7e136426284c302a53efe25481c701813ef60e7813c8cbb19743434a098952074406149df8c5a18a46b8497b92f6134c4bc45c18b82277602d842a93b7277450489db0716277a504c9dd071a0e445044fbb80c21d8c044477d860e0c343be4fad821200f47d68192941b01dc70349dd93ba281c1cb8a0c9f7307241e54fb782a614ac29a815b04153eae09a8faa9f6b070c28b805902813ece227803b010d3ec625a80cc951701840338a8a9f3300ec01c8ad69c1737946f384bf1c15000e78d8f990e32000c72b47e780821f9a7d7c15700613eb639b871101693eae33b832484d30f5416a824b04d13ea6025805102093e9e03684bb01a13e96022841c9e83197c7a04fa380821fbc20e477f82121dfa7d0c06d00c22f127cfc06101113e7620681ad0ff91bbe20686ee9f371234249833f00fa200a7cccf1b1bc603227cbca911bd62cf27cac70b016110e629584390a8d3e4e0e9858681370124078809a9f231c3c3c2841d09ea15b22b9c06d062d15b62b6847f0ae53e3e1f582c89f1b127c07280bc9f171a6c1c14f89898e13622c1c6bb0b053e1e0e8829501813e1620282f69f0706d47114f8180da10ca7b8c1ed041d)))) (q (q (ReplayFast.packedGroup 6 0x1840338c9d1b3e07546d484b11cee34742a686271ae23c1c0d28eef0d31075606c80671b3e017c34f40d98312365c01d8b19163a0e8468e80d9193a12d426a824901621c2c3878de706f23a640658fb301120f6c12581d506ae0cbe19787b50b2509260c48d97007615d473f8fec81b30e8468e900b0312365c01d840d16322c7406c8cdf034e042434c87fd0e161c3c33084f71bca1d8437483790b363ecc044816502c60924802900f1b5215341bb500f9cde146c29184331b3d401625884af200903660e18b1f1636036480643a18742337c80787ab1939403e0c48d9716322c7401d847701610e860c48d9700762c6458e81b50ab239dc64e84b501623e8c1d0870b0e1e13d43cd8de706f215ac74c80cb1f66129c1ed82d7049605246d587bd0f4d0e8601d80b11f461c3c09283a09cef06d458f8b1b1cee40363138d70a01706246cb900980763c4a802cda91df6367a7fdc03b0d153f8e01d80b09edf131c5e9c46f1375236620a88d893bf12a40e681110ab22f4c7b749cb8252272a0c4c18900aa3f8c04589df089a376c6cf49df8312015442c81c713be32727f1c465031212947f18d7101f63fea7f1cff70c4236aa0c4d005031203b47f1500780b6376a802cff71b56400e30f808aa003004c6ed4fff889a12bc0588ffd8e161c3c3b083790e56021c28d81611ccb11a473249d988ca27620c4c4691fee30f401a8ffd01163ffc6cf8e511a9602c43858de70e261bcc155821510120a2c143836d055e380c64e84b500c2032c37586e903a606242a48107034634727ffcffd011611347fb8e51055625e24ecc5cb13b13ff624c84631ff7136c2638fe39fc63272583c55f160d3fe62ac81b511553fde2e289be8853128c22385c508511ec607587b09ebb128c22885c508493cbe2e28fc08d27128c3494ddb89423cba44ec89d0b1a2f6244ecfe70116277c223804901e23ac46cb84491b3e01c4421458d9fce022c4ef8447089e365c02a8eb10b1a376c44e80f71eb9277e4ef8fe71b49277e25a8ff71ae2277c6d584ab162a02646a58bd902870984030803902853fde07b82071daa3ac46d58d4b1b2e16ac700840d0f0e1e043e286eb0c0615243528ff5895215ba7c0c44b1f013fce02a85090e013fc629185409fdf118c3fc4fed818a36a442484bf01953fae02880c29fd30984030814381121c143aa81429fcf11bc07c832c9fc73f8c61e8fe581f239727f1c4650ff2337c01e849b065a135c07f8103090e2f646b880611e861c6471980b5034a22aa773c1091ec90ece1d98ee69dc70dc47714fe18a4a161a794c677026a3ca23bdc77b0fba159a1a9c3550acd0be60a4835305f20f5a41bc8371b3d3f7638980b09fb705340b34fd9870e0f941794fd786ba3f563388320909332740ec8da88f231e4414447438e8608ba405c015004a202a362c6c510911e6e01a80610f3602227e9c35f0cea08e41924fd186c60c8a3b9c3c30ae11c460d58371016a0e8c3b987109f9308541144fc7857e3b42042c37901093e9e35a86108f271e143c9481f9042207c0184e9183be06c474880bd003e11ec06b49ed81ea27b2474c0ff11d11ece38e87b29ecb07640648de31f4d35ae0258f651ad538be0e88e2e9f6f08546f94e2584da176c7124fad8d6619527c9c0770061241e26380ed1e7e082406b844702c2241a79fc0ed1f113af66f38df89d5b06ec0614ea9897e3f5274ec0f909b138be0298e2e9d1b127c07c80bc9cb3127c07c8e148537014c14d80be9c5f0a6c0614dd1899a07ac43f4da386c20c7a10fc21f006135262648ebc8c87148c3214cf7852a30d607b8fbe96b7014442547638ec6021a5abcdb90b2236f24fcc1d302c2082a4fbc6bb134d24de009893693eb12e44c349f183d2374a4f6c0491bbd20a6202882893d71ce44f4c6f3051502ee0e282950175158e2548f3e83bb04540ee819c86fb0d7c18f437388fe0dca090c0a90ac60df409049bd897626f24eec49d09b5276e25c80871cb210ca4ecc4991c5d274e1b889d188f21c7c39b86f319ad273e25582a10181271e24f80fb0d1111ae02484a508d5271601d844f0839270e020841c937f11a42848fc0937b1d846f3806d1f02032c28d8f929377126c26b498b8986115c26c498780ce0c5a4a2c1a51d19250e27a8fa291f7171c30648d182060cb2418c45718091ec60f588de8c67104c22887b089ff104c3d844fb89fe18cc27d47cd869a30d23b5c49f011d1cc603d87cc8e0f01e46d14701894a109a37bce0b0e15197626184c50a55190e2a984c90b090bbe17788d089db3bdc0584477889e018425a870b0e1e379c1bc80cd019602247d9814907b6092c1ab84ec874b05d409e43a186f23eca1c1c731015d091e12f870083f301dc265843e832727d44fb841b13f1054e11383a4824323ec0d0408f809202f2041c4510849019622784d48007020c0b080650d661abc6d586710cde19b40478bf50006054c6e781210952128462d8dbd006a0e0c0588cb90e161c3c6f2837903f23eca090c19318b600d41c180b119721c2c3878de506f207e40438fb3088e04820fcc00700ce372446f81df1a7206ac38341939c1a071c7548cf7017a15640298d391aca06a4188894a82a71abc33386b30cda19bc33880650106023c001864308de054a095c4c509b1000e5fa812b0005) (q (ReplayFast.packedGroup 6 0x96631082588f2701dc3dc419d833a3a42116d04310d209643c9906b00a60674680822d1a151e4e43480e104b2410c835801300a63354310840d1b0634fc25e8792a0df0dc47b0506d82ea06fc09c4259a08621a4835819d1a660384009805119e204240298d5f00922fb40198d85081a0acc10a8ec10eae1bb403382591b8141ae42c8869a086314c3108c2c822b05bc0ef9059036a00ac08a820b0696393c201835d10d141a630f8bcaa0cf01243e847938a9a1e4a821c61f0c4e410a0cec013002e03840ef81b10339096612c8e02a0cb1a143408588a0c70acc830c2151d69417e23a87d0a0bb06d473c8fec8f271e4c700505b838604ea703c4cb1c0d41660ef8f82a0af3ca419186710ad9056e13884751c8a056c82ac67f0a89414e2b68fd502793b4e073806f02f63b4a828c3df0591413e25e9010a09b107c3e1c7c30c05412e352856ca09312e4375504787c6249a49ec50d1279411634785f28d43146c39543858d420e12821c6231b1941060d48920a07f08742d0436f89ea0dba0a0c1410056091281ec11f0dd128362658a0c84b3132c7c782591c0d1d4e3a98ec0845b38041168786a0770f041214e6b809a11d473550398a9a3b8a81bce430319408611a835f07820c7a152c1d1054905b6025816d021e04ea7dec2af1d81277e0a8834a927b0c747de477389964082116c0470b561bcc3a2822d05ae3b023a3c7470c051dc63918770836f24f40db84a90ab22c743b989dea06b2f1c2258d7c9d5b12a47564e4f84da393a819c6251b9d40c608881b7027540be2ac819e9f1f237c7c78e02a05b40ac2b586b31c8d40ae2b7856d0a16391a78ec5591e393c4600b8f10a05310141e7502788fe1244308502580ea39d2811c0eb00ee237c0f28e74a0431a0c34280770889407e0ef819e80e70a4c2e382771efe08fc1838072a03b06ac0d68b8a9c47077c2ac81b51c46067c00f89f10fa5219e05a88670839406e02081ab19bf0dc466f80b493e303ac16281e901a901ce0758ed700e60b0c1628eed05eb101c13e82fa80e703ac70280db05ea01cc4f85019852e36a2457c4a7115d405e253860b092215a280ac4b90e55404e25890118a9a1baa7d3c2731f4d403e18383090799403618683090341402e3bb81a0a00b168c7824a6d808210345364fed836a077c711801f01ad0a166d082849f1303a47c44fdd80de039c3e54fd788fe12443094fab899a07ac06d4fa7863208fa776c7f51dd9056e342815b06953dfe3418f7e8fdf1fbc2114f9b894e1ad40e4890a9f13131c23989dc9f0f0c7411f4ea1807e3a825fcc4bf17f1140e23485028a6f01c429b4f1f8a9a3c7a10dc29304353e0625d8f809e9701147e14f2d867a3e6a76cc2931db1212625588489d23038474840bb81ee02ea2b9c4bb0ae53a3e2548f86869f0d3c7474cd98ab6336273bc4a91e95399e02c8f2c83df13340f783ed01b938be2548e2e9bd30ee47eb470180aa1c026d5c3611f550f1633883c49b531ad43064da5852e367e2538fa69b331ba438180888437129c13f804d1db2171c120821b043a122423a80210bea17e429b85dc9b2f010405887130de60c04181828a9b2306e46c84d71820609226b5c4c50491351e0d984a71a8d352e2ac81b50add351e2ac86b50add34761ef82ce88b703fc22d4cdf93d21c4a050c27b0141327607f87ca987b078447fc4010419116e261845b11fd2f664e189450d311ff620687fc963f12943444b1d80a2073425480c2825f04bc0964b1b8de63f72233c4671a8d2c660338fb2920f12bc2268986913b126c7c4437b83660dec0f0819a90930a8405f47cb80961f2a41bc76b1b4a06245ec80ff03122f643b58e191b49205e0c48bd90ed63694080c47302020cb20bcc1791ad51f4603780e710851e6e0f48e4488db013c23687d08ed706245ec8e552019164e2248e008b1b03d43b5419d833a121c06b41d589c21d5a0c4c1d5187a06246d584ab038e163464e80e10b263694345c4c709b9164e0ea8c3d031236ac767900c8313400c0ea8c3d01f2127c24581891b2e075461e840d095a131c2628c9d1b52018444e81b117f234720eac1891b2e00ec0ea844f1b4a164c0768103193a13b46b845938312365c0ea844f1b4a111c2258d9f098623fa124c49d09b9075612481d501b236940c48d97034a070c0da869919be34743858de71bca0e9464e80611b323fb40e984c50aa626f441b43a5893a11bc79f424981b236940ea849d0312365c01d840d074a337c1248d1d034e1a643fe870b0e1e13d46f283790ad615242a9881703a6241c424424981b236940ea849d0312365c2ac856b09ea09244e143a581b236940ea849d0312365c01d850d1cf215ac2a985591b52347448e80ed193a0e860588de91d5109263c4871503123f8c6cb41d581b236940c48d97007636ac3de8d4b03aa337c12481a50936250c02b856d0ad6155c35b866d0ce204f40a081610056090c12e80b1011b38d4046437780c2399a124c1d519be03646d281891b2e10343fe84f50936070c2b6856b0aae1adc33883a483ab06246cb8dab0f7a03646d2803b16322c7424d81d50d321c2c3878de706f211bc79f8c9d00c2130474c80cb0faa1e6c04383db049605243d341d5834a069c68e8559128615aa06cc1891b2e00ec34581891b2e103458f8b1b01b2) (ReplayFast.packedGroup 6 0x272610a901a8ecb16443b2442f8aa610ba3d4c46f098a30121f3c4a71e3a3aac1f387488f4f0dc47bd4749a0320e043bb85fd0c151bee2488570845b1764457406980d208b47d144fd808202c4273c1470e1508b613f84f50279051e6f38761063904f602580fd1cc101a6034813d028e09dc160804101621c3c7d18785083e168c75b8bd709ea015c02081750ba241e41168bad0d4a0c3c388414785820b4c0208b4b1f461034423870b00c2088438783791f3e1e1420f83570cc2085c37484e70e261bcc08d84fd06ae085c3d4874f1636099a09ec2c100d209dc02080b10e1e1e1420f85a31d6e326c02080b10e1e1e147d184f500ae070c0ba907f045a1744352830f0e2231da034cb4f21360b040a38bed05a60b043d38fa309ea0104058870b1bce1c4c3a28bbd038605d483b813d03a60c3c3a48f53001201ac0348be704521bec22e89c08f4f3e8c27a804101621c2c6f387130e8a2ef420c81a51f2205d483b813d03a60c3c3a48de91ea60024035806917ce08a437d845d04ba1e9c4e483c32085051e16080411696211c030870f1f460de47cf870f0f0a107c330835709ea1c2c0b0811b081a070c09e87491abe088c37484e7028e1be23a4c70b1bce12d47c880cb1bd21d2284dcb4f213132c684b8cb0a1330b0465882c1212f188c65c509588de143473c89ba9ad7040c6b54a9f86e62a7a849c47502f1424641684b513f327e4065508f8d6a129c3094583898215340ec8582a1171b3465945739bc20a2211ec307061608f20a0c41f083a168c27a8140863b37ac30c85728283015c147831d039e0502829c04116f60afc5bd84c10fd540d62378fc4923b131c48e4793860e1e4a7d3c45909ad2c6e12582868d9b010457946b98c522e22178c6b913361b3436989b28583395416080eb12620b040758b1b1c060bc430e8f879f0e370c2258bee9f0f11242278be89637395416080eb12622c6c13b82c1055e0bc430e80eb00821f4441b861f17de3e1c22581df11be370a58dc2c1055e0bc430e80eb126201047d38b1b1d813e9e5df844f1ac1205e3b0872a85e30b040758931058203ac8298fab1c06240c81a827705e20b040758fab0c3a205c7d381df2116036a7d3c40d0c3e37347d38d34a06b0b0407590531f5640d2843c617142940d630e82c1081a40d48438e010c3e1e045a88dcd209e154469a50878c3e2d32829c2c101d624c4829827705820abc30e80eb0fa2421c846cfed211711ec7115089a0b234d2843c8170082187c7c350538582414c842c0eb1261414e1578753209b187481ac61f1ac13e9e2a681ab13a53d661478fa694d72cdc2258a50858b03ac7d582c503d6419466a8075099a05bc776840714d53c4e2d5904c85e3101417842c1969e0b0257bc1e31cf51e9e347817d0bf21e9c33a836a85833d6402082c11e26187c5798af717093c4e3ca8f129eb3187c81a8e551eb140d602090350c3a32cc10a82bf1de2211a81acaf318fd3d6630e8bee8d671ab43598e470caa14042908e7909e63b4e00f843e969f040c4984ae5893615ba3b1c0610ec52b8663a81a718d10f6e0e9818c8583187c16083db02063b4a160c04107b6040c07e87bd05a60b021edc931206a3d6430e82d3008239545a780b1096a1c2c38787bd1bce0de45df8ae515c201845a580891d3211dc065816307b5412e0e99080a08705d40e1850d20a540d64988e5504423d6416980410583187430f82c0a017005c80550338aa626f27c3c0ad1a6939860e18e609eb324c478940a382e2028a789c61f1da718746594b4f8f7a35825a5c8471c6a20b2160cbef16962d3c16088469d6f0a3c7c347d1880a1f42703c5a31e252bde22380fd04ea3ada160c4c100c21c2c3878de706f2032c06682c1010d054610881510419186e35c861a95e7130415f87ea90cf12d43f5c7eb01611f4614782fa8f4f17e42fb859d0ba51d260e9820a87b70f6c7ac42c182920f6c16087a6815b0dc40d580ac8c37175430d46c19c661e0c5ec44dd890a11f426e45d78ad216a628586c08b4b01042b4856f09ea0694433454b8ab206f42b744e589363c3a1b7c1a7015d08b6020841f1386168c1b7410b834e413c085408d84c2023415c411589ca410c8198d85045a0104055840d1df6360c05887130e161c3c08a87c5209e1e1469f8d0b1eaa16ac0da84f52096180a08acefb1b0612f403b8e070bb62be457a870b209e1bac685854903be41640da8e95002e067c1f2811489cb410c8198d7d1b0a08b4020840d01621c2c2728d3f0f7a111c81a87d110c2005c6c18fb720b2342a272c22d008202c43878379208640cc6c28d7d0e1608847699035178e1bbc7d1806720e216a42d2808706ae1d845798af7081a12e482489f5202a13942eb851b04ce39bc3a48d830a961f3a819c6212065420e286813ca10306d48175033a08640ca83fc50d0ad941f61ee83ab0eed1be60b386f90e5141ee2869079838615b283bc175038615b41058de90279407e0da8559203d41d600f905a821f043c29550738d1e0daa82dc1750a1a416a838c44b0f1540f681e808682b70a040bd815aa0d71c5415c5067882e08740184fb7896e40422a5c54b0dd53a4615c88698e261bcc7db47b9839215b23c9c35d069515162d186ee84b31a3c2a2422d90d2038411684472086419c12c87932069))) (q (q (ReplayFast.packedGroup 6 0xa0c01c826101121c1471982b914f203842528eb112d238540e2894f06222c5a52ac1f908220c2c18680a7006201dc59e8c7914ae017c5308ec514f1062e0fc841106160c340c580a71caa03ac018805f00ee290452b8b3d14aa2b7c58f8a7f94f2298601a8ffe94ab07e4208830b061a029c018807714822cf472a8a5700be03ac19e833b06620cfc01c8fff14f202ec0ce84a5162e2b2c70a909f129d29062518a3d8b8a39c20c5c1f91522062c8548a808317062c52f841106160c345238a85147a00c41898896947b00fc05887130de602a43d38a7e912f128c19e833f00fa219e2e28efe83f300cc02a805b03f2225c4338a5f152202c438986f3147a2904523c297149529061598a82947b3b0454049a5880a0f22433c9a5057e00cc43349a580aa269244bc055112e26967fb8a78912f26940fc805900b628f45408a9b15a612d40d688971d4d28f60fc8a3d1fee2a42096c009025928f601990a5016126960fc805b009e01540198a3d148e02c438986f305d228fa0fcc04f03f2295c027805b148e015451e80130066016452089a51d2229220cdc1b30335292e18483070d6a07241e649a581d633546368a551486292c0858297101107e602c8b53155629844d28447089a07e45524a6180aa0164530803300b62a6c05887130de608546f98a9c96a73fdc5a9509f86120c1c84f4c6d86120c3463641f981d6380c0fc85c51e5e14bc2fc82df12f5269600980eb19aa2694701845112f207e416f85c51e5e14bc2fc49a58c9a0cec3618651067a17744d24f918b8a3e425a9c05500261944326833d067629e48598afd01d633545a986c321622cf42ee844d134b11a44d28617134d42c607588df03a6077c85850b38c5e2d62858ce9f159531e60538c7895b7128c2e2860a933b11d440d498f86e22af24c1c983131e0e4c4ce4a4f949e098456d50ab814a42aa857c0a50822015440150ad8892018a800d0010c65279610a804313c942ae0248ebe847b0a44029823ca01f073c80750a985260c2c18385cf0489429e02a8dda9bdb0c2c1838deca14b1c4c851c6f305d11e2e13a878a961f2c3c3c650a19c9229342268b209c93113c724500f8d6a403a7adc307061a3d6a525c309060e290c5238a4b213f0c441b88980a13b0c445844383807a0e0a75fc30b061a104c75f509b8376426263cc06f18f106f60de90998ab24032848c1d10d6a0a848075079822a38e45764e93894e3a4c357860c843f017410f4ecb8b8622ba38fcecb0ad1169e1718e94831b14840c6454f80760dc47bd87570de61e1438f89c50a9e107a11ec2770479153e2d685a70a9d415e27a8fce9c830854720503981c640ce2548688831b045c0c6501d86c2415a7f8c4890a3e1d2a6d4c44704ee0a4c2e388fb1b5208fc2fc86af1fa13eb601a80871c6a3d9a274ce4709d1172e2e589be9f4f1a5c32a4f9188d217d279dc6191d813cde0848ea097eb188c5fa4f2f88d23cba769c2970b8a36a275bc62317c139862558f369c8304241b886ed0eae3dea660c3711a410a36005828c990b3c348474c798822013c4014c6d83be035c5ecc48703452ab60d58aa9807e02d254bce41124129660e98e9e9153226411388a893d715340d48371042a27ac49049e5862208ba4f0c03f007a33024ebc2150e8706b418887430169253e5578aab069524f6311888b8c3e316a403c1a920711e2e026823c8a87150c2aa852a8ef31a142a1454b8d6a152a356c6ad1f590f0632388068227141c089813a85d740745d181a717210b460e086b520fd0aee1e0813e84d3126c1f3870b03271e045ec418d8a0213ca0c4c1751279054e24d8559111501a62578f3a80c739545a786cd00c60104058870f0f0a107c2d1872306f21c4c3a28fa309ea1c2c0c98069058210341698c69170a2a3c5469019011606b40c48ca902a60a4c4a78c7e82a7129c76b860d0d5e054a0c4c66100ce1e2c81e8087042a39820a9c60f1e1a11742908ed3153d018e36680630c462e22031c2d104d2064c0c6819304d20b44175829305a6062402080b10e1e1e1420f85a306f21c4c3ba86f30e8a3e8c27a870b1b2e10343118a97190a08541888ec1202e40f411482bb0d4a018c131877902a5253e10a8311207a04b61148007010204b2175c1ad031106360c481ad094e0104058870f0f0a107c2d1860f0c1a1abc1b98fa30e16379427a840d0966188c54c8a951e1a15ac0da8c79021240e41b8818d196e074c28f87f285a301a43118c6c84d30104058870f0f0a107c2d1901903250626311818883e70cd416841939caa2d3c03490990582010420682d301623e8c385870f06f21e1420f866103262fb46788b4b00c23e7c1ab8aac83270104058870f0f0a107c2d18e330f423e8c27a82c105a613f47ef8aa917362f9c22e8a59032606d45d68f1f17e2154c73d81f31fe1064e4f0894f05da0b8c175819313ca275c373826894b3117452b8a59034a06b42b68bd70d662fd42ec85911a922fc2554c04101623e8c3878785083e19841bc870b081a2d2c0308f9f06ae2aa4556c21920792aa65548aad08ed39860b282169c0f01843c087891bce1c248484b1b89863e9a1f3c4c520650b4619982d080d30104703806907ce070c58d84a71f4613d4217856b09223b64821833720ed2c6e2538297039e1ad481389430ae1) (ReplayFast.packedGroup 6 0x234404543519316022a07acc9b0ed6022c66d8d9d1a3203044fb8bd701ea023c0d283511c1a346c6b68cdc93ef1dac04580f909b2121c7958d950896346406081c70ade20dc47389f69adb0afc7734d198ed6022c07c812a99b71dac04584c31d39021613080350572377438780090109335e15f8f649933077c07588de98db3ff47534c3d834a3a1261cc4f5030d2f562c8883696b312d40308f6d00c92d4e029884a967b15ec0604817889a12dc2a6836f0f7e1c2c2bd8816964303ec4984b1f88ae127c79f4b17881e4122571c44909f902860bd847501412b7e079903295a700e413080888b6f16dc7654acd8ed6022a060c8370182188c0454acb838e2c524d2c0e3022923a6160811491ab0a7c307448981ea235222dc4890c1503064d28bd5018204046b640c191d2336c4d28bd51cbe30e40608d19034e116c6cd849b016632642398f3e934b23a466d80c11a3200dc49880ed020603e464c8d6d1872269438c87d4955711941964aa5986e1f52474c8e91ede3262474c4c11cb230e40e1850d1fde39e46c98aa51ada2aac4748bd4955701843b38ebd0e152a961608d711b4d158e2608e8686a303d42b140c1836a3a140da849b154a30e407c8e8d0182005c1a84aa5836a2a2c5ea8d93093615642b584f50ade19bc0548a9b1b362a862258fa29537126c20984c308b21a5c60286b6951703fc70c4a859a0e35dc0ec8c88950340ec120409d802e007c04e4a398dc628e2514c6c90da21b1c5144a398dba28e2172c2e506ca3c62412c4ab0131152e0bd84a721023e0c0da854b002e2094104809f07ba0bba1a8c5591f06068457281e106a1100e201821094ff15640dc856a813306c404c4a799c4e070c0d98de920fd298601b903c8b3b16742204a5f86da3d8252bc2b10fd5295608a8104949f388480f4a3785422822513c517085d1e46157879085ff0d3409382fe944b289c5278a250da228da527c6cf0dce28aa513c6e30dc21b245134a4b8bf61682520ce0507d6035a503c1bf0131263e265902282af13c40ab811892d7014c550496983761564254884b01ee15bc61e900a92cf25ac16c8966920f1cec3ae8cd6912f016c13b8dec912713d4098485380ee132c22041b3838605d4841418f8e66063a05dc0bb0366214c449862715da39543138aed120e29c41838a4d214200d41858ad701621c4c38586f31bce223c7608a87055e03ac701489390a606cc05d889314e212ac4838aed112e293407880991c2210a470a81b115ae2c24551909f1579241e1848207053203dc0e281b112ea263c584489780fe0cf4198830705a602dc56b8f99050609847f48a8701c225a425280e1154610a484e40b78b8e02da449c0bb0366214c44b8907150e3d9c44990a515ad241e4498ad7112e3d9c38587610e261bcc08d80ab140e293402e83c916423cec4834a079caa281a44bcaa3112e015c186905a9127224c503c62715d9225e56b8aa3140e225c5764a3f896a3a62503c307061a070c5038a3d809637fa503c307149a02340b09082912f2a8c1988a472085214e0d98853148e225c183830b0ed605fc02080b10e261bcc3118ae30f4e2b323b5c6230ed526960d38e56929f12d40308f38912f3b3c3118a7a91270c1c185c29304ee171c11f40b786160c1c708829f162a02dc12248538c4e188c580480f8d6a1ee23c5c307061a014483644a58956038470a446d853a292a214c1c5139d0f26053830b061a104c7c942a988ea15020fcc371140d070672a81148367188c5ac418b86120c1c14a89a4830f071c2548e2a81770cf419f818b018a12d421480bb15fa0ac40c38aab0366295c03080cd0e3238cc0e090af094a399c03e41c1908e29e20d9c429030e0f245554187831610a405d8afd056212d406281f9067a0cfc250818714ae018406687191bb61424719807d1e5a15ac85781a51d4e29e20c3c18b085202ec57e82b1018a07e472f818714f23e5c01e8e7e830f2bf4062833d067642ac75f8a7901520b1c56582b11126069c15481c910a502ee05d81f91bb502ee21480bb159605fe0da9098817707e40d9830702fe0c244c08429030e29e405d81c0830f10a40d98307061205fc4c0833d067e062c06281f908220c2c186880f006201f42368adf167a01b420784b5007e3e546f380cb0302061c750446d8f160a3c0e0c371162d06ce0c58429167a01b407e80f714fe295a0bfc18b08522cf4036840f096a03140fc8411067a0c2c19f8309061a11b4018807d0366225c05d828f14f22b7c10a803f01621c2c6f386e90196074c0cd8acb0212061c0bf8aab038225320cdc309061a066a44bc429162e07e419e833b06620cfc1e4894f06222b7c13a8dec879307e40b88f5a836710a40c58307061a38243c58a7915be06cc58b83111f6a2aaa0d9c06d081e0cf419d8331067e0c241838405079206940e081b3129e3cdc565446d88522cf421480a514f200740c5806d14c211b452b4429894607e451e418b83f2062c5208a9108520c4c51f442980fe10a452f8897215d10a62148a4f10cf128c4334a4f80fe2a2c5274a4183f2290452a4a4f9e1609745408a85149e2bc2542c03504ba02c43858761120e17547c84a8186160c1c2e7824294ab07e4208830b061a029c018807700be31e419e833b06620cfc1838a57167a2bf42268a5515be)) (q (ReplayFast.packedGroup 6 0x12bc225803b00ce103c3c087890e12374464382171f3d11c60778249898e0922217c7310e0e09660b78258874312d43c087851bce1d843d18f5312a215ec26a42a9846a0fe2128c251006108c634e86be845708ac116cecf01e908ae0719003093e1a2a10bc7611bce085c06680cb05ae074c18e8d690dd6152473d42178c4e321a0bcc17b0a1a070c0d9854702f209ec75741d789023dda0e5c231000a08aa07dc0fb1c1906fe10a86030fee0a2a0c9c0471e2505de263872109bd05c620984c3092d05b60e58bd681bf0d0419982828023037c6c38011094e152a008c0111b16064c669842f0326143466940df8326334c24d80111b16012e286842e8023037c6c0804b0022031e26188308023012c0c98cd301be360458080c7160a0044265841308ba14340d981750a82151c506866b0a4208b2008c04b0326334c06f8d81002205b40828fa902e201c4230809f02ee09ec168904282db064c66981c30b3d012e6c6804b0c3e361a025c011009630ca008c0df1b02064c669816d0326334c72f8bcd037e324c0308e591b0e12c415480cb0e360de438c878300a2070c206844f007627147d98fbb11da107c3308357020e00440eb861f042d0aa60c98cd303a60764154416d9d0235ea06fc19319a6103c0b68c3301be38340728c9300da2fe41d040df82da30cc0c98cd301be384c6bd40df9b0e11240c98cd302da30cc25b840f0a1a06dc68880df192601b45fc40df8326334c28681b71a222c74706805116062bfc06f81c5179a28dc14f88370a9e350a1d0cd1105cb14340db42a99d5634420dfc19319a606fc72c84a501c204547588d7a82db05b46c3804b80962f340c98cd30a1a126c53f8d111fde35ec02081c30b3e03b41d08c928097064c669804b08e241d464e416d885a15d40c98cd302ea0b945e6804b0a1a070c0b681130a560aa2172c4e51af6010405582e5192613440c98cd316062bfc03f84771d4e04140d2859f82ea06cc83d8e2704120ee41ae855f87c21022272c19319a60b94649817500b214442e88d1103b23d4c38c8e331c72211c5e642e58326334c1728f471af50b96268811505ca2f3401a819319a606cc3d5907b05a20c3c68886a50e2220da172c19319a6012c82f4193832635ec71c81931af614242af82e5032635ec2508f3f19262f3420880c70e023f045348c331a2215dc6c584c50aa6139477086050cda1a5c44345779bf6378c754455f832635ec6c385091e5e152a1d5c5090942154c2668f0f19b219b42cf432f8abe2bda172c19308d235ea127c4c509ad075e2068f3c8327064c6c387bf1fce30ca0c9c7bf18660b945e6844f03ae34440c990571f49064e3df8c3303ae34440dd855905ca2f340c98c9300c212d425487810f12379c38480cb1f66074c0b090810412082c2b783ab07ba1f4a0ebc2e5179a064c6498061089e12d4022840d16062bfc0848807138a15dc3c0878502c605946f386e90f463aa40658fb11fbe075c127832e900f0b945e6844f0326324c08484b50f7e30cc02284f5030e362c0ec8ea90ec61c64092873301911efe0c986cd19251d2e04386c10e0915de2278fa51d123eca0c9cf6f05ca2f342068d87022a1d2c6c584b1032630cc0e3819d01c234444e78109100e20da0c9cd8705ca2f343a58d8b09620454253844f081a1efc24384cb0d8236043c687a10e5601942bb879d0dd61c540c947bf9b0e0b945e6874b1b1612c408a844f008a2c040638b05022e34440d3854d07061f9c3fe87bf102e168c27a81d31b023a5415790170d6a02b441b4117894e156482c8a69005a045c2858ef88e9704542538d87089e031c2a984cd1cde37443a5851b186636043608067095e1e34219474b8826148c24b85fd0e9527064e08125139527064e0812713cd0b961728d11036a30ec64980e703be05ec1044c3b85ca34445458d8716022c1461d8447089236040c6854b8c3e36320c6c071031a05ec2ac81b503ba129c2a58ee914d215bc0f0815b0a161aa404f8655003217645254c3b9cbe30cc1728d1118763604038817b19b636342538d4714d220dc27a8f9c99b71ef47358d429877397c27e8c3294b3011427380ae85cb397c6198a8b1b0e01140d382e5192602bc3858e0b1b1630ec7a284e71b010b964308d8b1cbe30cc52c80e700de05ec06a820f041207241728f4e8ac311c42b04c3b889230ea64dc50b1e1d167e20884a11dc215a42cf8fa6987b11fc2088f570a0530ee7a28d8097af12ac1508fea87fb161c2c4855d1e010fe61af8fd486530ff419483f88fa707f410187d3033d2d262078067089a3662513c4a1144d122624f848892d333dc4b4436f807a0dba4d2c40f1f6d263e28690768ccb1dcc4c741c581ca26920c5c1c5031518d6088863485ff199417f49f789523f2a2b0c49b025506362b0818c93c301044f0489d852623ea3b5c0bb1691091e25d8e6c844b19e412341598086089207fc04502b103d63b5808b01ea03fc076889c81ff1dac237808a81eb1dac045846f0ed6022c24d8c9b01ea27dc66d80c1187635bc07f8d9517ae36740368c3d0e323d0a61ec76b01163fbc66e803d1c661ccc05a8dfb187a346a5ebc76b1636022a07fc04101621dac045870b1bce3bdc5eb80ff13161f7c6ce4cdb81ea30ec64d89f71ade1dac045812b01fe2c4c5eb49f78ed6) (ReplayFast.packedGroup 6 0x8e4502434989362bf41a48aed0f7a111c79f434988ca3cfa14dc4cd03d6229212bc17f158906661648faa82ef039424f84c7014e1944326833d0676014c14d82c90bfe3e3c7c68ae901b605dc57881a50a92066420784b913a62ada0edc03503b602c211cc2b3057e2a0a0fdca8315da1b3453341db9c6a41c20c6c307061a28f20c1cde11f61053e72a907880cb26341c5899680b3063402c8065076a0edc1d383b9071215b46d58531040a07ec840856d0a0208e433a830703b616ec32a869112b225d44a4818103061dbc3ee814f136626d44b783590cb210da0a7c3d9029e25b44d689af06b21b5c2b3425180821fba11bc47d0add08ce35188d883b71a0422b41c184a2367a0c6c065076e0ee429e856c829f053c2bd81db0e7e1cf43d7876d0a3a18dc0c1413581d2070208cc4b5089e1d8a037c3e107be01ba08bc1151af1016603283b7074e0ee41b083070ada36ac09a85010a7a14ec298820503f60ffc84081190bf208cc11b8257022e0d241d580590b4240aa08bc1170f2616240c64457a0ca06320abc157023213bc29f418d8cfe1a140c68ac916aa11dc22b447f8692409223bc47708fe06044a986d712ad11fe4cb86d7132511de4af86d712c5115e4aa899503022582217c47d091e184a03ac07501ad0166241847d00b10eae24a848f00b10e0e40682d71009060e1ec81828063217442f803080df01bc06a437d81162f3c2268d8e863b11ec23f858a831b063418e89650af225721a8c83701821644045431d8af615f44d842ad857e278a12acca700c62ffa0f4c47d091a15aa032c36100ca07a4100901c83d33ca433881e884a3120437d41e9826615b20c6c9b7135616044af41298b8e17e208bc68107c61e4a032c1750645016612a8250809f01940948d671cba04a46b381170182013c5e08c27006a016466481e9011612c47fc8d050aee15340d38c87031a35a410bc8170d7d07a602c8cc90252359c2508c27022e03040278bc11ff2118c79f8d050aee321a02cc1291ace1fe402c84650115016609480591acd06360278bc100ca237c0e981df1d1634120bcc0531d1904a602780650252309c18e84a91ad20d4408b80c102f2321c25f8129184e01944fb80531a76071c0278bc10076113c1bb8783083a380427a870101e905e60948c2700ca27dc0298d3b009e0c746b4840d022e0304701819d055e34142a68179011612c4830417980ca013c0948c27063a2c7c6b44129809e2f0408b80c100ca04a404582170962113c6b486cd190e045446f84ff03a6077c0bc8cc8825302ac0278bc10a9e019448e4117822e013c5758ae90252359c10b8d6902b7154c22e842e82532bac57481291ad218cc2288013085e11fc2ae85028253013c5e08117011611340328469025214242e58f2f055a25e2094c117011609bc302411780ca131423b8065009e115c18e8d68809f38e40278065022e158404541179cbe309c6b3804f10c23d146b4844909f9013e0278065012705ec7a7404f84f611d40498065022e013c421411780ca024c3e58cc91cbe309c08b808b018204a46b4815b190e237c0e981df02f33a7c682415b9cbe01940bc82ad12f504a66b3806501261f2c1be8cc91cbe309c08b808b018211240ad8c8714b20e844c281291385056e08b808b00ca024c6b3844915d2063406a81e903ca056a0c6c0c1106e1cbc2c886bb145d024e0498065065a2b3208bce1900cb045c61380651ace015438880651ace045c6138ff3085a045c61383830952043408b80f1184d019608b8c2701e20e0c0458117184e2f040708c8700ca061c7e7818d018101965e08117184e038464381c70706085c6b4803b0116113c25984f5138a1e1470387a303fa019473e84e48707045c07c8c26822f045c71c8528822f2f0408b87211ace0e0c6438ff91a0a118c24d87f9199215dc12780c0870703b408bcbc101562bac574808b020a0eac0538d67042e2954259844f1ad213fc2658cc91df6030408b8d05034e2f541c14721978202ac076854e8a53359c56680e90d9a321a1d5c08b00b238e4664808b15d62ba45e081050a5239bc390815707561284800810c8e43154c26681eb149d0eae053850907563f02294c0c117aa309c294844d1ad214247ae86058c3e03d2294c0c109620e0c0d38ff91a0913fe5758ae90c0a129c0e184cb0826029c2a98e6f0a32125c2948f0c89fb321c27e8d6680b338e402c84ff0e23376c6b444ff89a21fe4250842d021910be29184ff085e39ea380c4a714d2063668281d917aa2d620bccf45018211745758ae91cbe05e46138cc9031a3c7c68246bf889a0e0a302c0c10eca20da2cfc49d1c79153e61386050a9e167c68246059fc6309a2cfcc870e16379c75480c107ce115c6b443e788960f9a2a7c49b036a1c3c3c280a914d2156457284f50cde270c2258a9b1ad1115e22b84c309ae130c291845709fe2bac574847f0b0e10be0f6842e8a970a7c12042698aa609a223bc9291acd0c764988217811612bc5e0844b08ee135418e8c270116085c272cbd5018111de5e0831d184e12a404584af089600ec033842d0f421e7c3d187830ec20de420e872b010e13d428d8161021a150218ecffb011612bc225803b09aa1c3438c878d0e56146c18e8c87106e39bc2c880c0842f022c2258e771992085c61c8fa4842f))))) (q (q (q (ReplayFast.packedGroup 6 0x17642438a4b0043008422042a7834e00f41538f9b08b2348c258875b0b22349a22cc6b512861ee2153c457034e00f40d284d100fe02ac22c8105016238cc153862718dd116626881150c3e349222bc1a7007a046c0d282d3080a01f422b80b10e161c3c6f3837908b2119423380eb105205840be80870cca019c30f8d2c88cf018c639446581621c2c6f384b500c227e45a54459889e113455f8d1f1e0e223c6394457880a0a5c35a842fa0523ee414b8da5203217f47e98fd885f7101414780eb05f50aee15d813a8853155424984870b6d0fae09f830f03950f9e1ec829d085d0f6635586b111b10f263388322876f0384214433f88a614147e0430d8266368a125c24b05aa099a17fc67905fe1d343ec856685ff097c3bd83fa85fb03ac82c81df003e0352153c4b506ed060e25a82bf0fd600140008183050d0a96129828281a7034c165418f9d5207642a68109031e1c62134c449137a1e0212bc4631d8508f624885191e4508e677a8780843f01847cf87171e8507e615f8c371f6106c61f589de832f0bfc44187cc831719ac7e84171832e0dfa0aec15d1f5d053e071868881d338241528eb080fb01740748239164a01f45958629166101f602e80e9060e01f40d98aa280fb03a402e80b7060e01f41858ad680fb0174074814f14e202dc30080bb164a35ac5948171149a088403e8abd0aee3dbc543407d82360174074814f016e180405d8b25093a040c0b88651067a0cfc18680a9131611c426e807d043d053e02e80e90c0202ec59280b701f6271c0c58299040e2a8c56b8b09036207e455e405d829e02ec206817101d202dc183823d007608e43b5830b15ba085413482a714ea0bf404583b7154e01740d683c9016a2cdc38580670dd2042412b43b7860e0c2c56e83091e3a272456243ab8896261a196c4b90f390bf60a782390ed6291c05b42a784d2053c05d82390ed602dc183830b15ba0a640718e6100a22a9c84d8ac503f2424404541f986120c1c18881f884d308e40a780bb016e08f43b58a8d00c20c1c1858add049f130479c423d829e02ec0b880b7169e29420a7c14f04732d3c05b41fb89821e720a7c61f03f6022c05b818b029d07ee30f860101d219443228309060e07ec11c85d315ba16ac3c58aa70622285c1b8909b158908e611e80b683f7187c0a74193842a16ac70081931bfa1e1c1c989e8837b0afc01f87ea82e3395405b414f81d202dc59282c114e903a671c80e9026a02da074c0b7029e0e9c0748a51006a02c40758257112e2b7438986f31f7a0854528870b01d200d47018b37081e019c37481091e8e2a9a0a7c17f016e0e9c5468ac5112e2b7452880e9006a0c1c1868fb5154e069c2bb8109168e154c057870f0e463fdc0a781c91155053e183830d1f6a2a9c250864d0c8a022c188813109ea1adc2b4413582062aaa074c3a71cc629d423183a71cc629d408183a71cc60cb453a40b7875602dc5458a48816f05c409a8aed089603a4568814f15fa02dc533803b1ede05fc2368a83156e2ba413481ab15f605de37b80b082e340d4578414f81d22b440b88057153a053c533813515da00ec24d8f6f02fe2a0c55b81a70aee02bc57d870b049e0f9c22c8af082e311bc24d813515da3f14578844b01d201fc0a78a67007628ec17e8f3f15063cb43608246829f03a45688053014a180403f813515da0cf419d833f029e2bc42258171059e08e403e880308de22f20b8c0e902ee2b420a7c49f01d22b4402980a5026a2bb4300840d0ca2193420983c910062a0c11c805f098217fc0b885490ed23aea09ac0e913b22b42074c22101d206f409a90ab029e0c4c153414f837a04d40a790ab076e2bf47c481fa876f06f409a90ab01d2088430a414f837a04d485580e904420edc57a413595e206f41ec8719026a2bb463c8456826b119430083d90e322bc40de8457029e04d470c446587b21c6457881bd01762bf457a8f8908af3b9454143d98fae2a0c5788783037a31e4576845715ea131c71982b907b2299a22bc59301750f6624481bc876f185405d41bd837a0eae57a83a78c3e02ea0dec33d04420cc41418a4901d2194423781bd093a0eac1d38b1b0bb90eae57690350c9a0cec3d486c315f6194419e8af10bba112c2fa860900221aec51a86db145d0d265148a39145906f611080e9037a11bc0748221054e0d2426380e509b50d2619e833105061944322833f1636177403e85f5215e174a0dec49f093a0a9a074c1bd042a0d2453380e90756292430080bb15ea12743ca868b15050eae30080bb15ea12744c58af1081e0cf419d8653067e11cc7c489dd15060b1c11c84ad0cba13140368ec91d6a280c2bf8afa81d30d240de860101762bd41d580e9062607ea1d5c34914ce06f430080bb15ea29243ca80ed15050e9e23285c50be90d260de860101762bd44f68a490692180405d8af51bbe004c19e833b0592137c11c897086930394541823900c213046fb41bd95fa06f430f8af4837b2bf411086510c8a06f453383490ba62bb42d583a701ca25f21d3caed0b560cf419d82c7074d0d264f6849f067a0cfc2328e09215e03944d0807c837b0d2454183ab037a168c2338795149106f610a8a8308ca126401f824f0ff22bec54e8f1f0e862adc0de804e87570cf419d8349058e2bf411086510c8a174c57685ab074f) (q (ReplayFast.packedGroup 6 0xc84545841117c2104c6d882ff08fa3a9c3858de706510c56016801b20b60a9c41b82ff151611f42098041169e004418a80b517d21c2c3878de70f0a270c2238f3f0fbe2e2217fc1a505fd0a9e2468417082a072457286b506560a9c008807d05822d7435642a7891a0724572832b1516105c20a8413054e1ab45a28aa114b90a9e24681c915ca0cac545909914b62ac415383148657105c208841516622cd4356432988de3cfc3ef8ca686432d3c008431588fa104c3fe8699088e112c3858f3f1dea32b2180c44b0ff90bfe016848d035a06ac17f81a1201a11f400d8ae50d3615ac33788d920b62aca17fc01b005a416c65f42e390b6236c1ca890085ab06b455440838942142404142bb925e234c1c988e0856b129c354856e826f15a409b856e854b004c00b852109e6121c21f428597fe313c5ba85e31f01092e33f853e812b136c04a85f6844b04fc15d8eae82e310343ce41598d2a38fa099c3f105b6259a069c8c50db2230a040ca3314420d540698a19044a1f843a7808114260ad41c48159146a0e6c1c789fb143a04cc3d29021061a18fc500822104963c9c50a415986c20e241aa83c5040a3f544fd8a0104420e3418a408194260ad41528a01145e28844e68a3301a6286411287e50dfe1f8c37e86e506aa0b8c1f98159142a02040a489ff02e228741c782d5146905c61d98171146a0e6c4fd408186aa24540b48167006e0bfc040830306020c1414242e387f600441ea8a1505c6269a16ac35507e6056450a89a707662874180838d13f60b5417f816885ab05240fa89fe856b28bc5108a3301a6286411287e50dfe1b941aa83f707a6287450983ad106d0a960698a19054a08d450942a581a628641af8a2f1442273451982250fca1bfc3f186fd0dca0d541528389064219dc2a342a587ee0ca419583d505a605a450a807f054908965108a2f0dca0d4a069ca33145e28843728f411466288451782250dca0d543f286ff07ae0ca41fb89ff07aa28544d382d301a50896372835507120e5c1cc838b142627ec51a8a1d07663e2c50a89ff1e821f9437f82d91bb108161e182a882e30ec40b8415986b20b4c16a8a13134e28841da835d1e9228c432d815907a20f741f08205143a27fc4e683010292089415a4315849628741d98a1485bb1bf40b34227909a215c1138862856b213c21b416b8722197c0918315069d05661ae83b5081101660b5805880d72f9c59f8b3b04ba09ec6ac8159029601ac0b487270e9a0ad416e80ce82a706e40a94481856211de52b800500020a1c6f08df888e716cc31885b488db1a1482a41a7810a06945c581a7212a2ea2233c6a7175d070635a81c088af0a74642442f8082107c8358788847b155c34b85708383367c11e81c0834f2ebc0d3862f1741069e0d384a7148a290c0428b8b034a05d40d9907b0c720b44286804b0ce23bcc1908337131d069e0428b8b175a119c5d082c11e8e2e92042c1a50236069c04282a708ae0bac5d4842f0c4e2e82233c62d175910be21786b5175e18a45d6442f885e2eb41608ba508cb14243dc442f880a0a5c2174457854e069c0d681a501b2022c72a8e391a4210346858ac7158a11d422b84a70d6a3e6c77484650ade34c47eb8d290a9212dc14e90631a01115e6858d330c5634d206cce550c4e069c06c8d0f0c523442220c623002110e60f2879a81b3069c0d681a501b210e471c8d12887306940d681a701b21ad421c8e3908822afc30080bb094e15bc7748fd68883069c01e829d016221a467e4439834e06940d680d91c72341a06cc601017603640278459088e11242208d0881b303640bd8475087234540388e6b1d2233ea21cc4491f46046c27a89c10316151a06cc40d0c0202ec25386b51f3611d422c856f0892121c249848d0922152421c84411586036414e8cff0962418a220c4a70d6a15bc243842708c910e656484651a550a9e04281a7007a0a9c545843901da02c45bc87e90e1510e624d898b174e11bc79f872516f10a9e21c81a7010a06945458ba102060b041538ba488732a2c24d81a7010a046c0d28a4305d629145d686b5080710a477485fb0c1505462438ae4810b069c0d681a50f2a02140a88f6f18e105460a88f6f18ee18846378103058231cc153c8ab090e24a20beceed02de100a0a8c6b515ca121c3dc84f50a123dbc6398fa3088e3012042c795010a069c0d6811b034a2b145708ac70116054435a87b909ea14246908aa11a523e8c223846482a32b1c5628d33054e03ac20282c1105208340a88d2102fa22ac3fa848708fd0a9e5638ac5022a0a9c6904429a05640b428086ac884f1a14341843c874f0b0407a40d9894e125c214908e810b069c0d681a5010a0e9c689844f0c4603621d3cab915760a9e45585550aae109a042c1a7007a06941538085115614242a985550aae1ee41d386b5087234dc69c84b10b221d6a21cc629159e109e73989be884b143c56d4085854e111c2268084804312842aa85571ce6109428a8020810b069c0d288ab090e154c2aa85091f8206942b685b9010a2b0456186ac810b14247e085b90b46128421380131ca2069421f84410d0a149c2ef902d087201f455a816101090a9e0d381a508ae0a9c223844f089a2af455f8d071a3e11943168d248043121c2488e470bb200842d04465894e1ad4774902b0ade) (ReplayFast.packedGroup 6 0x104c02280ab018a000c082807f01ae010400d80231ab60ae4389870f0e8a1c8c3c2808d088e05ec04f825d050204e4676806b03ea080c06c8325023a151c2f581210836072c093884482432104467886f11e20c4417c411d800607d40d2841319da00b427a81c91f0620dc3bf8d2e81b3123c23e84130d1a151c27a86730cde3d543058dc880d7104c09c8ced015600240628003008a041400d808d088e008c6e180d702f6027c25a8b45168601fc020848d005a01ac46c86570d1a04740d680d9106e0dec0ee8e44823b20cc432835b0d0e1f8c37e81690292052c64b406b882604e467680ab001203140018045020a370c00880d7096a356c00d808d088e008c0bd809f05020ae438787850e461c2c6f387130ebe01fc205863f064a04844198857024e0d3408e8f5504a20ad40354121891e11f424281ad01b2048441b41af907221440918898827302ac00480c500060114082841301ae356c00d808d088e008c0bd809f04ba0ae438987450e162d145a180410472089428988d90272000c2468485082606940fa81af1a5e382c6e382550b0d04e600d802d02720c3c7e4425588262d145a18003091a12140d281f5035e34bc7058dc70a4a162c35e8e44844b006c01688a3044a151a11cc01b005a13d420d83ea811b104c0228dc30022035c5a28b43091e105c01484850c5a1bbc8028dc88013035c0208003008a006c016841304d2095400882391ab632b415c80e70e261c3c7c38be90e8a0de47d18261011a2b4c27a8161001208a41878127027e33b211cc255002209a402282390c4e358211cc413008a035c001823901ce3e1c12a8115002209a4055848f08fa3b6c52e8a5b0dde0a162d1860f0c160f64151423984aa035c022848f082e00a42428cb3152a08e212ac0ab01ae000c022841108260952134c0d70156000c0228411082609a412ac0fd01d63e1c12a4269828a09a211cca9908920bfc11c42698022035c0208003008a00b42098b51169a32cc073811501623e1c5f790090e26168c37983e7106e41bc8444239802204543168cb881af01142088db701ae0516313801081af104c2088db1008a36dc00180f701fa03ac6238be1194e113406b8d550822104c6d884e70571035e1108045082236dc2098db1000603f45f0844d01ee311c01a80eb194e0b4c11c4003808a123c23e8411028a00440018db701ae355476c823b8c3e36f211ccb33165e085e386824681af104400180d717c20ca462382b90e16379c10b888f194d085e0228411000636dc11c84131b62035c5f08067095e0ca462382b90e161d8421980350eb6008c2428cd5148236ec4938579105d035e0a28e550021000e0018239028a0044247847d0036035c031823b1cc23b645ff8c25008e09a410b841c84d30514008807d0476000c11c80d700c6006c73084f514fa123c246847d082e00a42428f050b8638c42b4423b803627dc0a28011000608e406b80631115085e2098c4f091a12141d0826918b1035e10b8023090a381415781450022035c0f28003047201f411d828506a62d743a98ae686a7008c2428e050586105c20985dd148239d46e99044850b008c2428e050586105c20985dd005e006c13b8f7f048617cc1b18e748477085c0a2807d002211f420b8411050a174c344823b14fa0b045ae423b8046121406b82771c0a0b0c0f28a411cea101c17a823b05bf05bc83942858046121470282c301ae0794520863d0cea19a473a8dd3080e05bc1b54217808a0514008802308263354481848501ae077c0f28e55000608e403e848f08fa006c7308ed9050a085c02382df0b4610bc20f8c15189e31644d2878085bf008c2428e050586105c20985dd091e11f430782df1efe17cc3478e74842f356c6638d03184a2efc6b1803d010a085a195d05b19e5000e022814500220ca462a82c11b9e01f400186a90826123423e832b0b49000e0228b51091a11f420b88d90006175a15ac48d05690cae72a8f86828b011400d81450c4e27dc62a409b82f611d404d4329803627da18ac21504c22d2211cc0450822104c11c8f871b6211345f041458c4e051217fc5451e090a1600d802d20b505161428045082200bc00d8023005a104c6db8dc317de3e1c76d881b1ac20bfc18a8329028a207a194c25d03b5051608d87fb082a104c40282650652209c2b387e30dfa1edc7ed81670b2a20740a285750a550ca640282d3005e006c016868f0a7217a409d838315020b6c78c8818862b206c17f87fb082601146e184111b6e123423e802f0036008c0168cf302ca1b0440f87050b2e41c43da825d0fba159c41385390bd215ac1218a8103150bfe20980451b86019c2088db70082123423e82a782c21d2a142c99d0473006c0118edc808b11f4242848b054e08e4545841301da040c07c801105fe01145ba8c4f0896019c5ff87d5056e1c6c142846f06f2396a17fc46f151608e415380ed020600440208413062a0ca4033844b05fe1c143c689da865313b4656431580822fa43928b8885ff123423e86c0854f2a2c2088be108fa12145a7846f00223cfc26c8ca701f22c4c623423986422a2c15382ff008a13d423e8485082611bc79f84d901f2313c5ba8bff089608e420e4045807601145ba8e5917390bfe153847d0822121462380f909150a9e27a801b005a416c1538837062a))) (q (q (ReplayFast.packedGroup 6 0x114001806b110202cc069c88d0dbe2212059c003001201140358881016619fc43c84110cce1b4416c889115da085a059c88111121b94442406b808a000c03580b31176037c06b80d281bf000c36888c70d020f6406ec33b1c9902ce03580450012000c20880b301ba08e433f83d905662bb206ec0090822008c2428681017e0f6406e8aed05622a1a05fc3ef1c9902ce0228003012b035c0b4406b808a00240018411012a02cc03580d701a602fc04c40d7891e11f42f5860a817f008c24280e11c09026615f82b3191101ae0018009008a0254059847d00d61ddc70f809901bd01ae04a800300120114059847d003601ac06b80bf03ea030a06bc0090006123c23e8417082200a424280e5035e035a072c0030822359c08688bb0c5e0ac4045881901ca3252086c0030dce0b64460406b87f212342088023090a00b40d180dd00d604346b38c951a260ac445b886b0302215405c880c821b00b424681a30822035c1fa810d1a0e17941b888e30c3222da086c41107ea341c1b886e311c901ae2088895113601ac6b382b1192902ce151809b113e22b437288a6812b02542e3848f08fa182c184848f08fa105c01484850eee0d14781409584f2171c0228009000600bc00d809501660a7c1228671163a0c8a059c09504f209b413d85c70c02123c23e84850c1e0aa40598255021a179c6024255891e11f420b84110052121409081af87ea2bb45778f02824318946b3410d9176186447c40b38822008c24282ff021a03743fa856515de2c341fa80b2821b10440828819101a205440882d90716359a04ac5c7091e11f430540458012123c246847d082a0b8c1b28045012a10241a2833b07c60f7435183690c15025602280950012000c208829d021a189469e410d805a0b8c0228095075212341dd81a100121044209810d1ae6341c10a8121035e0aec64441af897201b415f8ec9116e060442a412187be243a086c2e3008a002400183ff091e11f448782b30c1617ac0864095891e11f4308404585c60d940048003008a10241df83b9077a026c300848f08fa104400d84850c1e171c2f685e102420f6419e877d15460bfc1418095035d048634082548137123c23e85eb0c1d01160048003082e008c242841306820f7c1f183e101ba177418786090136011413d83250bde30140828120864b000c2f8846f020a209c364882e81370cec1a283d9000600241b2834107c6008c187828301360a8a187c48f08fa183c2f5825485c70b8c44880030d9e221217fc0bb16490b8e17f82e300120f8c20483bd10ed0bfe001836711121b8444242e38006223436d88848577008c2428e0503fa037214cc3351c1d089634082178d2a2362069c0d31175043646186d5118900262478da50006104409c80090c462c9a004c41105a604e403e848f08fa105c0148485021a085c62082990011085e3118002821b04e40018217091e11f4169807d082e00a42428f030822104c23e82d31caa0df408682b4842f0b4c09c807d091e11f476c822504a21844305841105a6353c56c8ad50826353400182bb18fa085c1718bb4842f00d42268216857710442098d4d1caa0aec5da8169089a3abc2f488cd12220e644774251891e11f412842f9891e11f420a860f04aa1a541b442e38006123423e801b004609fc17181690bd2027c29e856885c709fc00d802305da38b215dc023090a0b841768e0484d30b8c49586d5125d0896169813900fa123c23e8ed900061054134860b0b860da41128e550b4600fc208801b005a0aec10a874320b62e4a15dc5a30576104423e8417003600b482d902b036a0be46908ce306e20c4419388c885f300fc2088413089a275c67042bb850a070c19382b50bd20aec171c6db0dc224ea15ac9090db62442142c48d046d089611281a50569089611287750e262aa2112c0031c2e08941b6803f0822008c1cf831120f60ad40da8e1d016a27c438990a318c909a6242847d05a601f420b848f00523c0a12ac8b30d9222b2128c4170052121478142398d961b44371893e844b1b4436e894082d305a448086d511f905a637186dd1275052e371892a827312145e941219046185c41740d9989e36c43668cac8013183c004861081af37c4059c8db10b60b8c1c882a9119501fe79288f080d7227c1c58898808b123c23e85c711a900262e18e308007104c022800301ae00240358011016601fc06c80e10c4e32ca06cc04500d6035c2098003001202cc03f8bff022a123c06c85c714f629f401484851a2d036606b80090006104c02280b300fe2ffc0738b75007601ac08a8c4f14fa29ec008848f08fa30946fa87050f060a1420f40b39f0e03c462a8449189d01fe062806b0022035c0018045016601fc01d8143020a087c12e86271ac2036408ec6211b9d0366017801b0b8e152a059c06b0022002400180450c4e2fbc0788c5480d700240018045091e11f420980f701d631546278bff0c3e316c76c8f311849002606b8003008a104c00480c500d603f47c3806280d70024008806b01b2069405940d9801201ac00880b3008a03645a68b5108fa105c08e84290115047606c8045003600b40d6832a81b301ac00480d7091a11f4046894508923e8a046c44909ce1a62035c0ab001203140018045020a05ec03580ab001203140018045020a008c735406b8012) (ReplayFast.packedGroup 6 0x256313844080ff090411f821d0cee1952035c205054500c618183050dd100be01d8422805b09546be844f1789008e0dc855902222c447fa401b807a021405a40098d0a092a001c00901a604e400d80230242000a011c023040604da011c02303d100a619c83450811008e00d80230a72066a00dc02d0052008c09b801b005e00c4333822500ba2824169847514a900c6001802d01bd00be016802902b2037c001402d8052008c0168159078e14e40f4402d859a0432014c681091e11f420b8029090a00b4169805d1e0500b60118137091e11f401680970bda183c017868104a100be12e860108260cc419e80bb166e2944141829f03b629d2016c023005a11d4011853b0c020aa405d8413166e1a0434a818100d600bc02e8417082a19bc71b813714a200c429c8edb04c2026c53a887d10f620d444480b9069a05ac113402d80461234242802d0a6a239c05f858680631804018860900ba02ec528826110ed00b630086810d2a060400d802d027e01fc018860901762a9c4518899024e20e203fc6810c02123c23e84170052121403f80bb1e0501fe3408695030201fc016801b027e123c20b8029090a3c1435a83310676017455380030116102418883f5119501fe3408695030201ac300848f08fa105c01484851e0600be05d8adc8047035c04a8413005e008c03f8f87026e027c123812103fa052c29781e8813f04dc24684850b1607f40904023826e123424280030242008c0fe858a8047025400d802302f6027c09b80fd01ce199c33f80bd11b21a6c246802d00fe09c40d08003024207f468e86250c46094a05ec02f026e104c02e80bd00fe039c0c6817b05a60cf419d8307059e0acc41d8855116a189c0918aa681af0254069866701ba089203fc09501a6199c01781370036008c209820303fe000c03f85eb013e048405e822480ff04dc0fa820301a6000c04a8667005e12342428121044a0cec60785870a5e01fa069c0d7091a04dc101823680ff034c373807e848f091c224844f17c9091e1428dbe812b02540cdc003056209b449f414b829624cc12388748297052c439857910e1052e2be8581123d02f67248a6a812b02f404a41498292112c2248bec82932f9c2278dc0817b052c0a480bc8303105c20a82ba817b02f4247847d090a0b1c47e82a907c60cc402e800305a606020a4c0bd005e052415480030dc2034a0a4c05d05a60cec19880bd091e11f424280030292060620483bd0c1e135c315876a821b052400140bd812a00c4001805d0c5611f424284d70ed6182406f40318cda0892017c02f11de0434484402f921204dc23e802f0036008c242802d017a0b6413483e30006135c17183090662017446e84090c5e07f4101819b158a21b40c0803084d3245c134890885b30b6409b42e3844a000c33386e1121902f605e891085b30bb445042c79236243420d893485770c1c3388654856b19fc3bc4137826e000a0cbc3711a1505260a488f50dc223f209bc137104104860908196826f04dc373881885631b3c364892a855319bc112428588962faa136c6c90dc224ca09bc137059a20bc41082698d9e000a12ac44b08922f1a129cd0b191a360c0ec886b01cb0acc15f8c8c81af039406b42478af6248a0d1c5550345091624889128473103c19642338da228e210bc041083d08162dd8f1683ef014481841e780f6389205ec6a5017906be01a8246825b0004096410b807a042a0d1c64b1fe105fe253874882d305fc2a84137817a20aa069c169123102f607280d3012a068c2468415090a104c05e834306760f8c1f083dd035e0ffc49988eb10ea162c335852b11ae248c1c98b3c817b02f404a83670812123423e81c90add02f609b81c7017904de00181a3040a0024169805d080a100404a83670cfe392c493863f03ce374c1e081f7042e0d9c246847d005e006c01182e10556096c2ef81370485085e247847d005e008c308860b05c2177c12d41e7891a12140f38fe0840b1b6c4994137826e0c8a0fbc0950346123424288b3050a07dc102852f0b0e411a102c48d08fa15a20d7c48f091a0d141ee82328347000c36386cf125d05a620d8924824305a4090419791ea05a637386d11265039600186dd01c9052e00181498dce052a090c6cf12090436373800281cb000c373892e801312145e980090006104406140df914e1b8445640c38c3a188c6da40bd88fa006c05e82ed018502ce0a48196813722a443b409584d2000a004c0090c4a000a022ccc101150026247847d008a182c208800915de2bb41284045882200245778aed008a0974001809b0c120be42f480951141026e059809a81af2404069c0030db623d2059c009008a097404a409b80060ad400185e904d102562088485088e02546028d74812b10442098d73089a2f0c00d8023107d01ae017801b0b8e090a022c009000601ac04a80b3008a19fc347841101a617bc04d80d70242104424283f5180a188c6ba40d784a6180420883d9053a0cec17f82831f120b1a069c8850da637544484045812a01ac6ea80450472000a059c045113e01144408003016608e448285e50c2e23e2059c045012a220410288cb0c1223dc331806b0c02105c20884130d02375c1f6869511f2303c2cc85af0f2e1f6c1a788fd0cce23643d482fe812b000c0228095008a000c069888080d7)) (q (ReplayFast.packedGroup 6 0x3ac20287d104aa20a410682f704d62abc0d8416b80fe092c268811502d6045a04ac1a3012a09b4113826d012a2e0402e8073012a09b43138bc2812b01fc571807f04da02540fa821b85822fd20fac4d103ea086a04ac44900fe017404a807300c50a1603f805d0442098c34c41f58c5a07d210dc115170d068e0c1807e828f189c027413d8a1a04f203fc07f011e24f2061c61f188901fe14286010176017425785c7094e030c226807f012a0a4c44e82770d5e3c447bf82a30346051c3c08ee5138a1c6c27a878f0d422a7a0d1c08f051901fe02e85c70c0202ec02d81a304ee3dfc03f41a38832023c0d140c380ba023c04a821b01850a1602e80730129068e31381a2844717ec81f4205894e143453f8204820f168c10b405d811e017408386231849041e111809500ba041c03381f9011e0b4c03e82c5053908de07582bc8447088c083806703f1088e14282a700ba023c111862318b1088e04a805d01d6041c53c86230072019c226808f095e103c53e8c0902d230542a681090fda1c0c3c08089083e088c11b42a780ba0a8e047829d8c462ffa142c28500ba023c7fb828d8c46311a142c05d011e187c6228bfd00ba023c04a80eb18ae041c226808f18b6164423489a2820f0174136810685070b4c137c07d0589041e04780c38c462dd2034c1071f05017604a82d301860b04034805d0ece098e22484af0e161c3c3b083790f0a261c8388b191386085c12683570b321984275406981860174034876684ab06940338041089202140ef8fed0ab2082423d82a680d32c3c22484af00ce10cc207870b0e1e0de43c290711632270c10b82630446053427185ad14c21be202ec0c30ece030c224809500c63954169805d0e161c3c71987850f42270c03484f501d64174162825504de188c5f9426f881e404a12acbab0b222eba061c0c304aa0254169807d04de3fdc71c861f177909c60e4842884df113401a826e84db395404a42558186188c6aa423b852e3e12061c18301863fdc04a80c304da08ec12a82d300fa03ac01f84af058a29e43ad8623166a05a4134cce71b76205c69342559caa3ada11dcff70c46329a061c26d04d20254169807d007e103c12a826f09a2030c11d425581d629e4169807d058a395412a426984da0254169807d007e3954134826f03030604652426f80ce12bc4df850908d217242dc80091c8e22ac0d28c6c84db0254226826d1caa3fdc75b426d889a0254136809501d6395422682d300fa103c1628a7904ab188c12a426d9caa09a635c8b8684ab2f845f98b9d1ff2042c5d7424b8892116208cc0851e6d043e6c884a705a23f74102409b9fee2dca047c09516a6071c04a84a9011e092c08784d1085a03dc67b89690136113471d844906fa2e9408c8b928497398c04a42278c3e2f7a05cc5890a62082a04dc61f0172026c76786231a7102e604d8627044e31bc6e880b91a19089e313809b1a1e089c03381c7162a07e467c40b98136189c113810f1976343c0e38b1519f2019c207826f0022341c2c880b900d1089e313809b040f397c0e38ba1040e2eb208cc1a90622252c6d1831f06ba084204dc61f1e56089c0e38e5f0c4e12a4087805312d62c5442c8bcb19a235e464881191b12061c27a809b1f49089e1138095045b33dc11642278496089a08bc1171921092e12a81a90712071c136824b01ee0dc4134424b8c4e09c41258c7b1ba23502138ce5f179237445be426d8352153408484af081e3b8a12ac1a90712071c72f862709520dc412a80f704d325341bf88ff1c3909561b881a90212335c03680c5071209541258d411216387c16582ac84ab07e45d842278c4e043c113825504d237446308ecf18d5095608786270a9a11047678cc50f4e1d7411c4227821e189c136810f0c4e09541138269030e13d404d89c4844f01b4113426d99ca3b3c6654269999e3b3c67a42559cbe2e3c7678b9a84a70dc43c88faa84a30384708424b806e019c084840f042a0c54378804f0de60dc4145424184562dfa11ec0f11c2108de37a823882b306a4084821506e21bb439a89208233042401d8cd7074207644e281250231043e2168159088e07342548051009614340ba905b0a82044c087415985ca187c0ac4227881e2fe2112cb1d095206cc83d83c30409056611286270046014408d884b1a1e056402888590c4e008c4258c9100ce12bc207803b1cee36240ec8ea907421d8c7dd8719138a107c1ab905b0cc208647b4422580a2397c425862720d2008e0e68051162a28dc01184a910b20816025898f066e410a0ffc62f194d06860d08c8083eb2df408a8bc283d3041c376418d899a06320dcc62f1b79068e7fb8c28831b154c41e84a7026e03ce253818f0319023e079808e8343064c060419b808639020c7c6af193506360d18f0c830318a4653416b8c5e32e20aec67b0cfa10c20acccd11c2635e203fc4a105261a4c2e785050a1e184c354807e8007000c11e4155800605520a5c00302b904fe00188ae8273000c34b41378006125a093c18b0be5048e14e88fa82430abc0564111920e05c2086c3710a9a076478d87190e661d54146819481bf0c9c757830d0a16151a06ec371021240da06bc73707b5034e3a389e4817b241c11c40b980721e843cf87a30f060de420f841d0112088c530409f8352063a04dc1470f01) (ReplayFast.packedGroup 6 0x188c156406b83921ad4253840280b33b3c72a82d300fa009c032820505a601f4013806500b2188c5fd8b6f00c2307c6038c41008e1034045821503360ba4608875703d2050202cc06505a601f4013862300d6024472a808700b22faa043c0650116129c169807d004e025c35d820518d20c440d689c918ea352c4738086812f0194169807d004e081404b8795172d025e04590a505a9021e0da8559010d024603184471aba31fc0488bb901fa09fc051809d19863c7c0a08d00812331fc045820519863bac7a54087810e27ba035ce550c4632843ca8bdc80cb129c35a81c9052e409c2b740598f2a32ba026cea90f66160a014cf0d1e29009e565806b004e013413d8313028e00c412a80d8804f01ac050806b04f6009c0e1909300d5009e03286b50d5201ac02c88e7004e026404b8091144a41f410181fd00520bbc81786c506860134135815720cd026601380650d6a01ac026805911ce171c09485f308c2289414c88bf04d21772013c0650d6a01ac0c5827b0cfe01ac02680650b8e02641218607004e08747828255099d026613d847504cd01ae02c810500ca1ad403581c3036605d418d815e80d7115402c806b028a051a035c5c700ca1ad402c8099016600a430386af0d6a1aa417382bd00d6117432a85a91e0a14840998e78816701944738059020a07c412540998b8e019435a86a9094e016408288e71dae183c2fd81a3117e00a4749823320fa08fc13c840907c242040148105044217bc2f285a90226075c10080b306a2189404c8263005a00c40cb8990834707fc33f818b0b52092c53483511c3e068a059c95f128e26a40598988828f36dc8458c54826708042a041138a4210f202cc29300ca171c13b830b1efe3a4c09988bf0386015c02c811282670a4c2e386b5094e09dc1b9830b05e607cc1e481c30a0e15aa032c5c711f62274091829f094e182c2fe806506261a4c7528e830a1e041419c834500520c8c1c0814680cb23ec14f889d03720044142889d0372004409188370b8e129c30585fb0bfa124447d82cb053e0a8c1548105056204cc11a80651a960e120dcc5c7094e182c11885fb0bfa124447d889d053e0a8c09181b905520af631282bb00620ab215dcd7318561b3464541b983720ac601485d6837304140dc824a855b35d461682a78d9a3232142c2a701b104ce4b38133050902661658099150a256a154c461009a09ec29b8128854f00c462a8cb31e4236da151c47b08b50a7628f8800846708cc4db86c91365070680781c08297005c0a541b98db606e2147c33d051d063e253818e844716fc11141cf894e3c0a0e0c1cf038100862298020851f0d1c23f428d89823cd2142c2d712fd07c637386cf133d05560aa81f084d705ec2d4854684d308741214267809a24dc71442639afa16446bf414b89e2052c295425580e2117c714424d884e085a125c9990da226da119c6e10d9e26e210bc7071ea20d2a0a3c065028d07fe4cd86e30da226e20a3c147011507d65078a0b071628420dcc6e70d9e28b20afc2090abe084203cc07902bd01964c18065071e0e644c041b18a46163a0d7ca29069208cc36a8a2a834b06941c381a506660f7445c83ce834b0f341e5835d117104b63a287230259068e4b98975071625da0b5c0771dbd03460ca800701a1059e5d282af015a2f3a0aecd211b663a7c671414d8d6a11920a0c4a7036a3b32093cd3f199a066c685411b96be2de45bd8b7f05d6085401f8cde822f2d7c0318b80812b019c0cd408f8b461082025c4a70095021e25383270cee1abc2b8407f810a06ac65e405d807a3f0a001c1c302ea016c25085170226202c15a8e7900061702018c05d0b96187c03f8095010e211c03f803500ce113402e8221095e103c385870f1c66379c3b0803106f237ac0ae881305ae06ba043c08f00fe025401a8067089a017411084af02821c2c3878e330ec20de43d0872b130e204c04384d50a3609341ab814d02363294596811705a6099c3a88e6f02d21bf46dc8d25102e059a08bc4d10372045a08dc05d00fe02540478035028211342578e330f42135438587610e56146c4c380670e1e0de4409808702d605341ab824d04ba175411081a305a6099c3a886fd02ce046c2e381270615068e02e807f012a023c01a8141089a12bc71987a109aa1c2c3b0872b0a36261c033870f06f2204c043816b029a0d5c126825d0baa05742078031044206940d1811b02ce1c9c39687290b8e1d343cc874f11e617d42f983d108e6099c27d85390d1e102416d8a22834b07fc64441a3812a1134257870b0ec21cac28d8e6f094e01fc71987a109aa261c033870f06f2204c12e85d5006a023c02e86230b8e17d42f9853914d209a20b5c16b194a39bc5ab416b8d6a048a0a0c095108e01fa047c61f012a113403f8141018a018c03f8141011a06940628095006a1134136808f095e134408281a306ed050604a844d00fe017411084af02820b4c14281a30e0a1e348388b190e56261c1ab824d00c60534075826704aa05aa0d1ce6900fd05060a0809500fe39a4226807f00ba088425787050f1a41c458c872b130e05341ab824d0c4e013c13182671e9605ae16e8750828301fc04a805d02d642b40a087890e1241c412e82fa828302541698285034a01fc01a805d051e092c85680bb089a085c0a085a31eb2)))) (q (q (ReplayFast.packedGroup 6 0x5600a807101863cac30f84a9029e038c7068ecf033a08b46d78d5319ca349404ac40f012903563d3854d1d65030e038801500fa038c2658e03058601dc52087730cca071c203816f042101c600a80711e56030c0188c9e818700c403084a919ee03dc0e389691ed6363c08286890ffe347c670819b1a9901c600a90a700e212a467b80f71096071c4b48f6b192a1a240198c7318ca06a463e80c3021205843d383710412035c3ac4071895233dc07b884b12d21a2400980d50d3e01c206ac061057e07e467e810d1a89030e63284a919ee03dc4b48c950d1231cc63e81a902120c4409787a680df000c53c401580fa005406a806f006a00c406184d101b6187c6d780451b61036e01a8031018603ac2688c991c060abc06d8097008a02ec0568d2681b703ac70182af0cca0cd403b89f11932132c01880e701b6043e0e4817c81b700d430f80f5015a3492061c0eb099a1ec406d8fab1fda363c15780ad1a3d01be26880c3058a01ba078c405052e072480c86b505ea0f3c0e088b881b70724202823681ab01f400a80d50062134406d87951512327c653815b0089037e6f787a681b706040c180d480f701ec0ad40d5806230fc26880c314e6056c037401580fa00547fb85cb01d614244df84690b7217240048e4711560724155897a819700c4626402188a6214c2ec85db0996029c3b980211dc23a0480384a100ee19944f8840704fa17fc09c84650ade037c16f408383c6420200ac0150c3e00c40418ff71955020e3ca861f00623fdc626401580fa187c00a40798a12376c2288083054a036a00ac0d50029016e342811c802b12cc25085091d02376c2288083002e004c00a80330032016c1528ff701ea24f4078870b0e1e379c1bc909700c228fc08780cb055e134c0e98009105a3e7c739802102c209742b48e650a8e01e409c843b0d1e096c15583c108020bca087c0f51d02376c02d80830b920c9c2288509054a12840048e73004222ac2b4869b055625ec10181f481e33a9c15c81ad198903560e485091bb6114404180d508c9036e2de85cd0a12128c0048a6f1e6500a6354802881b317147ae845315b60a8c213850e81ab002473c80130b3a1aca00fcaa91bde007a068c1bd177901ee3418d48803b114c26486330a46109c03d801d03da096410b401f9d823dec157836d01aa036c00f8bd8817713440348836803b132431985231cf6004c00e87f3187901c6651894f1aa101be0228c4680d7060c5c040498a9a07640684007800e0c4c0374007809201bc0038f4500890126037831300d601bc0038045009201c411e886100620aea038c06f0092001c022806b1aea35f4037886101ca323403684bb047a30b40668e690e310126003862300de001c022886100d635d46be8c8d081a01b40248c2d10c20a9a024c06f009203c425588251092281c093804e80df01bc311800680df01ac6c2861d000d01ae31280079cbe00440358007006221847a28c4f195a12d4240406b9cbe004462a800710c201ac65940079cbe001a035c2b7098211da003c129062605ec05d807108be004473580070c4e3152003c17b08da04a408780110c4e278409484a7002237345a68d6119e601ac41b806f035a01741888cb30e161c3c78f8de70e4634d47a18a69000e224a05dc1290c0204b405d8031168a01ac096812900622d1430080bb00de0362096c1290022370c6db8b5118aa2d34035806f1e4232ca094c0b30021047634184428227113c1bb41059a3e363c0d48ce081cf1dcc59140bd8a9a02760ec809c8167189c08e40a382621dc41d140a18056052a04ec5630e3a07ea04cc401051e3bb2034cff70089011e2d388de808b0114311804700d1024e0d580b50e261bcc8374047808a188c6d984a7008e01947678e230182314469889c900e63572045c4a71c4501163128623008e011420680990116024c051808b094e103472a80eb1d9e388c5b78c11007601cc60f805914f2301a049c0470c46011404e80990116103435d804101660282037c0e7012605ec140843900de083a050cd7d097a029c05081b520b2077c3d5901f0056052c66683e9035a02d44fe89d51d2e1c2a050cd0b032e153405040b3808e129c71180eb1caa188c039808b008202cc4e48ba91a52112c05e80b514f201fa05ec7130e161bcc3b08f3b13e902ce6ab8d010a9a0dc4050c1ab0179027604c808b081a01f435d809d0142028e61680e1033a129470889f71cbe342c6668d3f006601645e340a180ee022c3328c991d9e27c42038c11124e38741b88a1b0dce287a04ec09900fa027426584a7081a12f405387670e161bac80885491a1604dc80f85fd07020f940b5409d80ee12f4075866513e2101c49382f50996129c0538a6d0a9204dc303868f035d026603e806515f201aa04bc0eb0cca0a5c17a40458c461aec0238d7500e60194767808b188201146d6840f1caa2f746a7803901d62c9c53c816919c601646904045811603ac64c8e0311be3484022872f03a60dfc0d5815d038627ca048c2af20c1021e0758e551932059c701406f80de102202cc3110a9a05641b881a912421ce40968734808f188c023805900d318946c140478c4a021c311805900fa35d46468027081a34fc0238e5f178e018464684bd01ca08541748ec90eae074c0ec86ed00d2342a043c62500b2) (q (ReplayFast.packedGroup 6 0x53e00a8d82829700546904149802a32f20a3c01518e9051600a8d3282830054680413d802a34c209dc0151a6904e600a8ba8826700546944131802a342a097c0151b7d04b600a8ce8824f00545f14121802a355a08ec0151891046e00a8d7c8227005459c4111802a370a086c01517dd041600a8bc681ff00546a740f5802a3572078c0151a7d039e00a8d6081bf00545dc40db802a330a06cc015183d035e00a8c4081ab005461640d3802a29da068c01518d1032e00a8cae817f005463f40bb802a2a32051c0151951026e00a8b84812f00545fd408d802a32ca045c0151919021e26082bf06e215cc066408184ea04f203dc4c90aa604da032c0bf0b09018e72a8006809b0fb418e401584da0052015c371120d00a60e18e270a1a05d453c80570a6604ec10485d100560f840aa402781c63a3a00ac627004e110467b8027088200a400a8065009a019410d405985d201260ea80318b562792013c4410052005403e8031009225a40258027009a0b043668b86809703ac84640278832129c71184d10116134420c804b004e13442598045037a2efa025c0451711012601884410052005402480f7038e3b54706804b17460304116824117662e442a684b100b1012e2208049109600cc07b8e0d038e3b54767803100520054031804b00f62e7c5c585ab08ce034a03dc4b1081a15341b889d30dd606a43a08b8d0b56085400f81be8097110407b8e0d038e3b5476780290096081a031cbf101aa1a9c5f9404b97e22ef44f58b9a809300c42208029002a012405d80d0809300c42208029002a01f40258b6316e20dc40318b5f0a9a12c415f81710e3a1cec024406380c601360268b7280c72dc42588419081a1344043404b80820b0403c8063009601ec5d68bf102ee2e1a03dc0630096134401380790082023405a87130de627241748b7880970b0402084d101d6012c5d680cb0291012e268804b00e60232031c06300f20b04268807b011a01cc5d6808117e1023603c8bbb173e0206258809680f70b0402589c9175901e60d581a68097106402289c9175d00c6018804b036a078c0418e17063a16245348d4b0a6241f41054031888200c430f822c80631104014801500fa2da4162803117a2018c223807a8097187c025404d8c522dd2025c4410052012c76780f70952212c0e38187040e38343448033121613d45cd8bbd0d4a06a4084831106e2028a025c4410052005403e804b175a2dcc02080ad055e013415f8b868097012c1628079013636a40404079858a036c162804b01b2103408d809b096a035c03c808d00da066c5b140dba0a62d9206cc2eb16c606a45b040d796c22ddc0468b9481ab2e645dd85ab01a503461d38b688197048470140978a9a0dc4088408b808a2dd2040c03100c62db202cc1d901fd00a622080591d9e01f400a802900b237440718e8f0952053c42581c7033a004c4f889270c3e022c7028e7909ea27143c386f30c4603d404087a71ac9022e425801313e2038c7df82c305c2022c33f8a2516b9022e0e38fbf02de0b8410840818c3e34e202cc029002a01f402c806b0102025c01880eb09a2106403980451ab62d1410a80f1011602ec80d8d2e812f1344035840d08320204481808781d601cc0228c59184a29f4078808b106e035460a4081810200ec22780eb0cca0bd47d1876709ea1c3c3c28f0909961dcc05390170c0e3c142ec8a0c810301ac2688419081a01142598c5901d6326404b8e03182a02ec15780c280d7029c0c640598052005403e8059010201ac30f840d127a00c46e28b4119d605a40438d2c81333fb40da81df08f608342028e2280d7070c075806b0a1a05d40d98e271cf20ad418d80988103187c040408789621534777836e8103132c03b803b089e03ac7f6866513e2380c19a8407124e0abc49e845d0d1e021c04082f101ea02b469c40878392132c3b9817c80df19940e18173080e0842035c0eb14f101661378028809b03ac7d5402980523b3c026808700520054254803b089e103461a829505223dac4b4806b00de187c1168c8300b231da037c1a1196901ae0378c6a809b00a400a84b5095200ec22780f7038e01ac026841d09ea15ac2a48f4c810f00a400a8ecf01ee071c0c38ed509ea25a44e287870f061bcc026861f045a31dc3d38c82809b00ec25a8112805300542278063010e005402684190c3e2ff42688028818715347af404d810e005403e804d09a210640228027129e3092026c087002a113c30f80cb18ae117462d86bb0b2201345178b5918261fc48254087802a113c0318031010e188c62740878aa601f4043409b8aa6021e264883d02b501be62f819318c501ae25a803b0f06044a01fc2151de21d9a014c04517fd007e1ce822e802b00542204019839238aa00ac019002a007c7678226803f005400c801f00622f6a00fc019002a01f400f861f17be00a40398bb48053007c5b5803f012e021a00fc06b16d5006679580150032187c014807d006203ac5b68be708aa2edc0378b95003e05345e8401f804206b45d381df003d01e65b68b83037a2eda014c0310051016e10a82e900863682014cb6d03062e0a010c0df15590066853807d002a006403c8021170e18745c4401980fa005425a861f0136114c80380d10b8a3d74433833f0a2a004c00c80d900b600a2038cec70199) (ReplayFast.packedGroup 6 0xdc02d813103763f3c45584f5034600b47b1805e80b70004717805a80cb00045a98005209a3cc402940618952071c0c380b31215014e000806100ca2c84088806100ca00045908f2b02f6154c002807b000200147e3812100a638bc1488adf1d5a2b340938203026501ee25486a50d4e15bc0e88acc80cb000425480a50992148c321807b026e0912030c0b7007206840ad811a80730194000c0010072035400180fd185d016e0438acc807713d410340398072000406180048073000c00080fd007240d4625403980da000c00080fd0072310c4ec8216807303f4001800108de040401d8b708053042402d40038106022400080290072000c7a380d6807300a40448001013a000c11f81e880072d3c014800300c2022400080d51fde054c6148039181900a60448e5900060184044850d036e00a406c8039026100a65ad808880070204014800301e50206014800301123fbc07d81cd02a616345d08bc3081a2fe481a8fa08053022404080030aea00040628a8b00522d9a04ec54d081a07ec38e82bf1e3502060018089000207b404080d480070224000809d1fde000c71c81ec800714447f780c508d607f400182e5044902760448001013a03240a98a8b16d62d8c20680bc819302741698001019d027604480c90a1a05d40fb809c8193396404440b9800a1874190408981720222059c4f50d4a083a044c0d3011202cc07980c901b2398c11740d99e56068a064c0d3016603cc03080d9081a03245fc81308193001406981c709520364044857519ee25ac5668059019103ce72f821d0209027616982310aea04e4108854d081a027206cc0f301b202ce0028601016503ce4b480d281b3004430e800481a7001400080b9018718740f140b9969e001430e80830021022605c80890002001405c8621180502e67f3808302aa3cac0b7840d097e33dc4b48acd01860522044c001169e0562041c621000b020c7f38083169e00140008c5b0c4a30c2002c083169e02240418a8b1fee18940418005044200040a18c468113020c545800116ce11bc7fb80c7185230ac01dc03b1dc9020e0028001011207cc00081e30106027e10681968107027c0e984a701a606d46a58a6901060fa483e80b881a7000404f81d31cfa04742078221131e05647cd8acd01a6066c0f4409f813e0804069c00100c201b4120409f8002065c10681e2811300140448ecf018a1304072809f043601846fb409f9cbe2a9403f4089800a30dc72f888f03a9001604480050002027c0f98053109602cc0d340cd819a09c2067c23103d9027e5658001013e035431281e2813f2b2c00080d303ea078c047c455094e3b640798044811300140bc809e80771c6c3c7806d0976112c18b8f810baa146c01d87190e361e0c1bc882d01120584047409f8002027c0678b4f1861033e04f80010c4a316a04fca8b013d033632786410b7e115a04fc001019a027c5b3862516e9033606780c5000213040308257013e0afc165846f0f52031c47380cd0e361e3c06c8c47189e112c84383aa81b318946148c2f18561aec2258a14813f0a4c0d840058002001404f80d90f52308a06cc005013e01962a9849f098a03e409581c7030e242c2968064813f0704000809f01b10016000800501b2070404fcecf01e21894073400580023f9c6118c21000203145a78c17000a0b44102400580022a2c5b28005180212fc5328a630faa1c6c3c78ff708de031c0a88c1b183a306422583ab013e087c2ea8c0b04ba17d40da8ee8811f150412e84f5011e17d2061c2bf018504de2ae869d026d06c6237823c828700045ba8c250286112c0638c4e819f11bc2e382a31809017e38c82bf09823a6415f84c10e321f240668ee5019e017c09381d30992148c222861b036109060f68f45023906c626481b081fb13145e9408181fa020453c415183921ad40a88c04847f06d42ac8f1d036641ec31a83af0eed00a60818028831f063c786400988d212844df85090b4616e42e4800909d2180a11ec49d180a171c75142399caa08c211bc54d06e2390c0c8404783a6011a11ac6f314bd08ce11c81be84632a2c003409d8306041404e8138845f25a467b814b013e2b32116c44b032505e60e38178843b25a410e8138819303d40648140844f18ac094421d8952397c67b8f6b159a03240ae421b800e0412064c3710a9a12fc08481a90192274c39c800f13d101c60cd8acc807310345fc4005807200dc600400189820afc5798005000201c210bc24f1841081e1038f548423001c0c0420f8b561f0c7aa40b38c4a02ca106c57500d1082e2ad829c81430cd41474025804a0282104c6c10f19081e8518786840701840434201842a0a3203fc625021901960328586802b005403f41ff802a24e2072c01501c907f600a8a5083f3005452941f5802a29d20f9c01518a507c600a8b4c83db00545b741e9802a30420f1c01518a9077e00a8b5083b3005454741d5802a2fb20e0c0151abd06fe00a8dc0837b00546e541b9802a373a0d7c01519e1069e00a8d84834700546ba41a1802a2be20cbc01518a1062e00a8dcc830700545f54181802a2f720bec0151b6905ee00a8dac82ef00546d94173802a36da0b8c015194105be00a8ce282d700545924167802a2c9a0afc01519dd057600a8b9682b300546034157802a33ca0aac0151999))) (q (q (ReplayFast.packedGroup 6 0x168c1308aa90e261d140e58311002618944dd8e79039220da00bc005026a004a002c005169e004a002c005011a189404d40058026009c00280c90026000c045840d0936042c0608a6909ea08e40008fa308962c6c0404005805200143108003002603ec08080870082103424d84bd003a211c16587130e1e3a6c15986f30f0a15242a6803f05120a1c051806506da084c05481b503ba29a46a5819f161611bc27a850b03c2005c75c802f1c9e03cc2d182430986079c54d83190499007600e8012800b00a401d80610c4a0012014c02d0062000401b8013005200ec3008039018e020201cc44b00ce01042068f6703b63eb47d1870b02ca049408f84f90fce086437440378062000401680290076365c0208601081a00dc033844b1db6211c0ed8fad1f464024389870b04be09940b1811f09ee13e437987610dd2166c2d887bb0f5a10d433d874d0f9e0dd47b04037806e031c00940378c4a01ea018ca8b002500b60098a8b00260324014803b0082126c00080c7017a112c07886b5018a02c47d1871309ea1bcc534906f0195009e7f3803a8027000c0098089041a00da009c0130071006630e807a8003000401380f90032034c315805e804f3dbc00c8001020a011c0ea4019800200640ea908501f1006600c861d01250066842802d004e00ec000813500310006000809300961894018404b8002000c05984bd009e037c0268455004e07b45668003016600b404b804b081a04e403c81ff0a9a2742026c053009e01341d280ba809b014c0268031020610147ba4053894e07e40fe804f019a037a027c04f0062000403f404f8002000c059802d009e025c7bc85c51da6057456689eb0272407c17e83e502fd013e0008003083201140494001809e11c40278ff7004e000422388d0809f00c4026c49d08de3cfc312805e8063041406980ed01a6092408240279fce009c02181d4804f3cac04b804d004e00a430081c5123a0412013c0290c02025c0e2804d1c1a40e4013804f1fce025c206802902ba037c0188003033a1d04059904f0271013e115804e809b00a407084a91f9a013406f891d01750136014804d04420b4c074804d05a6025c48e8114809b02ac05c8249008500b60318052803303e416080968007000c00c80290075006607e8018803b2a2c07c40198006018c01b8053003200e47cd84a7159a0074068802d017e2c1c534832f013a13d402c81ad060100b6001801d01a23e6c566806300a600d44e480ad00da039402d80f7011d00760018ff9017e000c513809d1f362b34031805300b6007422a8059012a01b200cc0030027187401b40038506004c0768fab03d601d4026800280270a6c34084cd014e00b42a98ee10d3a392c0f780130942154c26680a71dc203bc10585091e1e063c21580191ca500b601681eb099a21fc0f182830c4a0352016c29b03d600b403b81ef1c96157473d402d80d6043443085531cde146c141811b034604540168108821b03bc162821a8213129c104901480d70b4c0358115021101ae03580ef86761934725829a80eb07ac26680750331020e0c5849d0106131c077848a8127018c086403d807a024a083c4c71259025e0c08f6f012d03c63b385a50e1e12443c281070c1502e601480b8816f022447481bc8167018c0c1404380521294003c02904a202dc00380a5016605041b881a90052374476780f501e2153454b8f60800f02dc02180a5062202cc0148dd11cbe3b3c00382151be61d5c270822904c201fa05bcecf02aa18940ab40b3833a00a2052c0b30c9218fc326864b0c8e00a4052813f098e0edc56640b39fce2b3415081d11c5e05b46a38acd0d6a183456686b5034900a67f3806100723b3c0148625006d01867f380610c4200a2030cfe700c22d4c03640619fce18840148f2b01a202cc04e80b7017e33dc56689eb00c2022205bcfe70c4225a401440b39fce18845ad8028807700ec0598625016d00ee5a7803a81af1dcc089400d81ae00340d181098c4a05ca023c601044d0036084814b01a203ac08b8acd035622c4385800d04a605da006cde501a2413c4d2800d101205ec023863a822f034407581090296018c0c0803502d610141628177097a15340e48117010a389c0b74117815e1ffc777410982ce05a406840018002045a080c001152103ee0008a9281f300045c340f780020762079c001195503660008c9081a700045be40d1800205c2067c00118d5032e0008c5c8193000463040c58002318a060c00118dd02fe0008146817b000463340bb80022dea05cc00116bd02de0008bfe816700045fb40a3800231da04ec00101a1026e0008ca6812f00045c0408d80023222045c001191d022600080ca810f000465a4083800232da040c001191501ee0008cac80db000405f40658002320a02fc0011711016e00080ba80b3000405140538002026a01dc001012d00e60008cb0806f000404640298002022a003c13113d6053a002c0011971000e26381eb02563eac03a83fd0592414429a8f708003020c0038003000202e40a74001800203dc003800300023cac5908177000a38348198e8f02be03d402c80c0800f00e4000806501b2019400380f100020014014813100763f3a014c065000e03c40008e7702aa014c036840f0051001e0328007000239dc032815500a601b42168553020a) (ReplayFast.packedGroup 5 0x3e083800480172d3c00280eb001e132c050807713e21dcc169807d021e0014075800f11be074c70182af0006002c00c8acd003a005400d80dd00ba1c4c3798ec10282007c0a282c1200e052a00fc00505a601f43328273080e03ac7b9401d800a03ac00782d300fa01ba00dc00b0032057c0a48015046d003e0028003001e007400d80730242103c00f804501cd007e002800b00e600640a08f79003d006e002801d0036003c075800b003205140e0854d04ee1f4456681ab005608ca00ec01b0042006400e8ff70289008600d8003003200740a280450275007672a8001003a019c207801b001e000c481800b0a9a00a40108acc80533954000800b006a085401482330e2a1d7437a80b5030a3dea014c00501d6024411d401d8036003c00181bf003a0114088401d803204cc7bc8ed3025a27ac566401b85a601f4005801905820074207817b1e8e002409687c70e2a006a00ec00b0582003c001890300320074014814b0b960502014c00b0582395400080350a9a00a407f8e1b021606ac0b78189159900a600584691ca23d1c00fc10b01b5007600582c1001e006400e813302f6042c23487f90259007600582c1001e0b4c03e8019003a006c38987c5021600240a5401d801e00140058221058203ac00e8a7902dd007600c801d1e8e052200ec2d300fa26943e08008801f000c72a8001025e103c033800f0016000c05b8177003a172c07a401d800a002c0018019027a03ac0108acd080a0074713815e803b002c00c8118801f39540008003025e019c207800f008a020a007c005000601cc07a8019027a3de4769807102bd002e0029085000a009c0719033000a00740138859000a000c0718e8f00a20064566801f0016240c566805100aa3954000802d005e003c07a802902ed00be00c8e5500020504099822d0295003e1b8854d001e4102016c0db02de08b4096400f8e721cdc379828b001e11e200fc145037a07044f581ae801700140718e03055e237c0e98acd00a201540198019005a002c0a0814902960124760400b86e2153414487570eb2138439b8191032a06a400580db02de3b442d5801e805b04f40af81a901b900a61238192804f007406181f2803b010c0f180430006027a00cc00501d6026200bc013000a06340344013814e0016002801303864252002c017000a142400e8f2f003203ca00ed0350025005e002801308c6005c0028509003a03247978621019d00762848fc10b4638e40098fe50076000401a8ff90936021400e80af0e261c2c3e28b170a921c7a00ec0131fca00ec7fc80851c7214247e0800113b2009c00e8f2f01b1009e7978064803b)) (q (ReplayFast.packedGroup 4 0x16018802c800700340028003071202940038027002205340224011800a1ad4091801103be07c407382b3007e10940b94007901e00160068015000a001c5668011000600640cb8017006a06b401e80b5027a1c4c11a802e802b0034566820d000a001c0f18011012600540d68ea70e261bcc01e8f6102760db4017400b9fce002c7f38f2b0065000611c8000802718940094019800602ca00bc00502bd005600281568023004c016807d002e0042009c013001e00540108ff700250056009800f0017180430e800a8027007c00e8931003d003600a859e800b006c002800d1e8e05ea006c0630002006c0028003025e003408e840d120608fc099854d1d350036002801b0046384c016817a800b3a040148005005a0032002c1c30032006c002802b036641ec28685d903ae0c1c009401b803600a47be800d0386006c02b8003085a00b4286817520f6416c3be81d71cf20ad400980251dfa088a00dc42d1e8e00dc01684a70386000c28681750366263c168856b00363abc2a14037801a00a60288028806700b40be400581ae0012005c00b0251004e00981ce80633dbc002401180160042017d01f000900b6002800b022900ae50680048053216400240218016069a00fc00b0345007607680048037079400240198996001200ac4c70009) (ReplayFast.packedGroup 1 0x6001400980010006002c007800703c606e40f888470e261f14004400b8016000c002400b806205ca003c0030015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25794 : (runProg 6 (evenMask 217) (s25794,get4 s25794 0) p25794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h55 h56 h80 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u80 Z2474 80) 108) 110)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3982 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z815 80),Z5381,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1640 80),Z6903,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2753⟩,⟨⟨Z149,Z4272,Z149,Z149⟩,⟨(R u116 Z1035 116),Z6114,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1892 101),Z7090,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z398,Z4548,Z398,Z398⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6490 u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7312,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3341⟩,⟨⟨Z621,(R Z4826 u8 8),Z621,Z621⟩,⟨(R Z1495 u85 85),Z6738,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,(R Z7659 u128 128),Z2401,Z2401⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4024 u8 8) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z5716,Z883,Z883⟩,⟨Z1736,Z6954,Z1736,Z1736⟩,(R u56 (R u55 Z2863 55) 56)⟩,⟨⟨Z192,(R Z4332 u22 22),Z192,Z192⟩,⟨Z1141,Z6191,Z1141,Z1141⟩,⟨(R u110 (R u101 Z1936 101) 110),Z7129,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z3149 121)⟩,⟨⟨Z469,Z4646,Z469,Z469⟩,⟨Z1355,Z6534,Z1355,Z1355⟩,⟨(R u108 Z2198 108),Z7354,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3413⟩,⟨⟨Z669,(R Z4859 u8 8),Z669,Z669⟩,⟨(R Z1524 u22 22),Z6767,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2537,Z7707,Z2537,Z2537⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,Z5962,Z932,Z932⟩,⟨Z1814,Z6993,Z1814,Z1814⟩,(R u121 Z2932 121)⟩,⟨⟨Z297,(R Z4396 u112 112),Z297,Z297⟩,⟨(R u55 Z1167 55),Z6258,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z7205,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z510,Z4732,Z510,Z510⟩,⟨(R u91 Z1387 91),Z6592,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7507,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3488⟩,⟨⟨(R u80 Z709 80),Z4911,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1543,Z6818,Z1543,Z1543⟩,⟨Z2577,Z7773,Z2577,Z2577⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4162 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,Z6034,Z1001,Z1001⟩,⟨(R u116 Z1854 116),Z7041,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u80 Z381 80),(R Z4488 u112 112),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1229,(R Z6397 u128 128),Z1229,Z1229⟩,⟨(R (R Z2063 u112 112) u120 120),Z7248,(R (R Z2063 u112 112) u120 120),(R (R Z2063 u112 112) u120 120)⟩,(R u56 Z3281 56)⟩,⟨⟨Z565,(R Z4781 u8 8),Z565,Z565⟩,⟨(R u91 Z1423 91),Z6714,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),(R Z7545 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3563⟩,⟨⟨(R u80 Z753 80),(R Z5092 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1585 91),(R Z6847 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2677 116),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3991 u8 8) u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u80 Z825 80) u112 112),(R Z5432 u22 22),(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨(R Z1654 u128 128),(R Z6916 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2797⟩,⟨⟨(R Z164 u8 8),Z4304,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z6132,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1896 101),Z7108,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u1 Z411 1),(R Z4564 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6494,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7334,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3359⟩,⟨⟨Z634,(R (R Z4831 u8 8) u112 112),Z634,Z634⟩,⟨Z1500,(R Z6747 u128 128),Z1500,Z1500⟩,⟨(R Z2431 u112 112),Z7679,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z904 u22 22),Z5750,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1761,Z6972,Z1761,Z1761⟩,(R u56 Z2873 56)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4348 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u85 85),Z6221,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z7137,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u110 Z3192 110)⟩,⟨⟨Z478,(R Z4662 u112 112),Z478,Z478⟩,⟨(R u27 Z1363 27),Z6550,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2207,Z7362,Z2207,Z2207⟩,Z3433⟩,⟨⟨Z677,(R (R Z4869 u8 8) u112 112),Z677,Z677⟩,⟨Z1528,Z6771,Z1528,Z1528⟩,⟨Z2558,(R Z7726 u128 128),Z2558,Z2558⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z938 27),Z5982,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1819,Z7001,Z1819,Z1819⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4424,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1196 u85 85) u119 119),Z6276,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1995 101),Z7227,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u27 Z518 27),(R (R Z4753 u8 8) u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),Z6618,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,Z7514,Z2276,Z2276⟩,Z3508⟩,⟨⟨(R u110 (R u80 Z713 80) 110),(R Z4956 u22 22),(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,⟨Z1547,Z6824,Z1547,Z1547⟩,⟨(R u116 Z2581 116),(R Z7795 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4198,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1014 u52 52),Z6057,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7045,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2974 121)⟩,⟨⟨Z386,Z4510,Z386,Z386⟩,⟨Z1238,Z6450,Z1238,Z1238⟩,⟨(R u57 Z2076 57),Z7257,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3317⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4786 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),Z6720,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u110 Z2376 110) u112 112),Z7634,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3575⟩,⟨⟨(R u80 Z758 80),Z5118,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1592 91),(R Z6855 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2687 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4000 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u80 Z829 80) u112 112),(R (R Z5457 u22 22) u112 112),(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6924,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2803 u120 120)⟩,⟨⟨Z173,Z4312,Z173,Z173⟩,⟨Z1133,Z6158,Z1133,Z1133⟩,⟨(R u101 Z1901 101),Z7115,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3105⟩,⟨⟨(R u65 Z437 65),Z4584,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,Z6502,Z1324,Z1324⟩,⟨(R u108 Z2158 108),(R Z7342 u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3376⟩,⟨⟨(R Z642 u5 5),(R Z4839 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1506,Z6753,Z1506,Z1506⟩,⟨Z2443,Z7689,Z2443,Z2443⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4051,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z909 u22 22),Z5778,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1786,Z6979,Z1786,Z1786⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4366 u22 22),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1151 21),(R Z6230 u128 128),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1960 37),Z7149,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3202⟩,⟨⟨Z484,(R Z4670 u112 112),Z484,Z484⟩,⟨(R u91 Z1378 91),(R Z6566 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),Z7372,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3441⟩,⟨⟨(R u80 Z699 80),(R Z4882 u8 8),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1534,Z6794,Z1534,Z1534⟩,⟨(R Z2563 u52 52),(R Z7740 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4132 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z964 91),Z5998,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1846 108),Z7011,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z326 u5 5),(R Z4442 u112 112),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1200 u85 85) u119 119),Z6354,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2011,Z7235,Z2011,Z2011⟩,(R u56 Z3273 56)⟩,⟨⟨(R u91 Z544 91),(R Z4759 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R Z6628 u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),Z7526,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3514⟩,⟨⟨(R u110 Z717 110),Z5060,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1553,Z6830,Z1553,Z1553⟩,⟨Z2587,(R Z7847 u128 128),Z2587,Z2587⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4224,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1025 116),Z6062,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1862 108),Z7057,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u80 Z390 80),Z4520,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1248,Z6458,Z1248,Z1248⟩,⟨(R u121 Z2106 121),Z7269,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3325⟩,⟨⟨(R u80 Z602 80),(R (R Z4799 u8 8) u22 22),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u21 Z1455 21),Z6726,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u110 Z2380 110),(R Z7642 u128 128),(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3601⟩,⟨⟨Z776,Z5129,Z776,Z776⟩,⟨Z1606,Z6875,Z1606,Z1606⟩,(R (R u116 Z2694 116) u120 120),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4008 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5616,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1712,Z6948,Z1712,Z1712⟩,(R u56 (R u55 Z2813 55) 56)⟩,⟨⟨Z188,(R Z4320 u22 22),Z188,Z188⟩,⟨Z1137,(R Z6168 u128 128),Z1137,Z1137⟩,⟨(R u101 Z1932 101),Z7123,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z455,(R Z4596 u112 112),Z455,Z455⟩,⟨Z1344,(R Z6529 u128 128),Z1344,Z1344⟩,⟨(R u110 Z2162 110),Z7348,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3384⟩,⟨⟨Z648,(R (R Z4852 u8 8) u112 112),Z648,Z648⟩,⟨Z1513,Z6759,Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z7697,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4064 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z5872,Z924,Z924⟩,⟨Z1799,Z6987,Z1799,Z1799⟩,(R u57 Z2928 57)⟩,⟨⟨Z287,Z4378,Z287,Z287⟩,⟨(R u21 Z1160 21),Z6250,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R Z7171 u128 128),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,Z3211⟩,⟨⟨Z506,Z4722,Z506,Z506⟩,⟨(R u91 Z1382 91),Z6572,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),(R Z7396 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3447⟩,⟨⟨(R u110 Z704 110),(R Z4902 u8 8),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1539,Z6798,Z1539,Z1539⟩,⟨(R u116 Z2570 116),Z7760,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z980 91),Z6020,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1850 116),(R Z7030 u128 128),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2947 57)⟩,⟨⟨Z349,Z4470,Z349,Z349⟩,⟨(R u56 Z1210 56),Z6363,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2059 u112 112),Z7240,(R Z2059 u112 112),(R Z2059 u112 112)⟩,Z3277⟩,⟨⟨(R u91 Z555 91),(R (R Z4769 u8 8) u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),(R Z6706 u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7536,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3522⟩,⟨⟨Z739,Z5079,Z739,Z739⟩,⟨(R u27 Z1565 27),(R Z6838 u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2623 116),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4260,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1030 116),Z6090,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R Z7067 u128 128),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u80 Z394 80),Z4536,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1252 u120 120),Z6464,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2137,Z7308,Z2137,Z2137⟩,Z3331⟩,⟨⟨(R u108 Z606 108),(R (R Z4803 u8 8) u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1470,Z6732,Z1470,Z1470⟩,⟨Z2388,Z7649,Z2388,Z2388⟩,Z3614⟩,⟨⟨(R u80 Z808 80),Z5142,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1630 u16 16),Z6890,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R (R u116 Z2699 116) u120 120),(R Z3974 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3986 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z817 80),(R Z5423 u22 22),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u80 Z1644 80),Z6905,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R (R Z2778 u22 22) u38 38) u53 53)⟩,⟨⟨Z161,(R Z4286 u112 112),Z161,Z161⟩,⟨Z1036,Z6122,Z1036,Z1036⟩,⟨(R u101 Z1893 101),Z7092,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u80 Z399 80),Z4550,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6491 u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2145 108),(R Z7319 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3351⟩,⟨⟨Z622,(R Z4827 u8 8),Z622,Z622⟩,⟨Z1496,Z6739,Z1496,Z1496⟩,⟨Z2406,Z7662,Z2406,Z2406⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4032 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,Z5719,Z887,Z887⟩,⟨(R Z1737 u38 38),Z6956,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u56 (R u55 Z2867 55) 56)⟩,⟨⟨Z193,(R Z4336 u22 22),Z193,Z193⟩,⟨(R Z1142 u85 85),Z6194,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1937 101),Z7132,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z3155⟩,⟨⟨Z471,Z4648,Z471,Z471⟩,⟨Z1356,Z6536,Z1356,Z1356⟩,⟨(R u108 Z2201 108),Z7357,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3415⟩,⟨⟨Z670,(R (R Z4861 u8 8) u112 112),Z670,Z670⟩,⟨(R Z1525 u22 22),Z6768,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2541,Z7709,Z2541,Z2541⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4094 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,Z5966,Z933,Z933⟩,⟨Z1815,Z6996,Z1815,Z1815⟩,(R u121 Z2933 121)⟩,⟨⟨Z298,Z4412,Z298,Z298⟩,⟨Z1180,Z6260,Z1180,Z1180⟩,⟨(R u101 Z1985 101),Z7207,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R Z3260 u128 128)⟩,⟨⟨Z511,(R Z4733 u8 8),Z511,Z511⟩,⟨(R u91 Z1388 91),(R Z6598 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z7511 u128 128),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3491⟩,⟨⟨(R u110 (R u80 Z710 80) 110),Z4912,(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,⟨Z1544,Z6819,Z1544,Z1544⟩,⟨(R u116 Z2578 116),(R Z7775 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4168,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1003,Z6046,Z1003,Z1003⟩,⟨(R u108 Z1855 108),Z7042,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z382,Z4496,Z382,Z382⟩,⟨Z1230,(R Z6398 u128 128),Z1230,Z1230⟩,⟨(R u57 Z2067 57),Z7249,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 Z3282 56)⟩,⟨⟨Z567,(R Z4782 u8 8),Z567,Z567⟩,⟨(R u91 Z1424 91),Z6715,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),(R Z7560 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3564⟩,⟨⟨(R u80 Z754 80),Z5103,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1586 91),Z6848,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2681 116),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3994 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u80 Z826 80) u112 112),(R (R Z5436 u22 22) u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1659,Z6918,Z1659,Z1659⟩,(R Z2800 u120 120)⟩,⟨⟨Z165,Z4306,Z165,Z165⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z6134,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1897 101),Z7109,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u1 Z417 1),Z4578,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6495,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7335,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3372⟩,⟨⟨Z637,(R Z4835 u8 8),Z637,Z637⟩,⟨Z1501,Z6748,Z1501,Z1501⟩,⟨(R Z2432 u112 112),(R Z7681 u128 128),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4044 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z905 u22 22),Z5751,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1763,Z6973,Z1763,Z1763⟩,(R u56 Z2874 56)⟩,⟨⟨Z247,(R Z4358 u22 22),Z247,Z247⟩,⟨(R Z1146 u85 85),Z6222,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1941 101),Z7142,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z3193⟩,⟨⟨Z479,(R Z4664 u112 112),Z479,Z479⟩,⟨(R u27 Z1365 27),Z6558,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2222,Z7365,Z2222,Z2222⟩,Z3434⟩,⟨⟨Z679,(R (R Z4876 u8 8) u112 112),Z679,Z679⟩,⟨Z1530,Z6774,Z1530,Z1530⟩,⟨Z2560,(R Z7731 u128 128),Z2560,Z2560⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z941 27),Z5986,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1822,Z7004,Z1822,Z1822⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4428,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6282,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1997 101),Z7228,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3270⟩,⟨⟨(R u27 Z520 27),(R Z4755 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1393 91),(R Z6625 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),(R Z7521 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3509⟩,⟨⟨Z714,Z4981,Z714,Z714⟩,⟨Z1550,Z6826,Z1550,Z1550⟩,⟨(R u116 Z2583 116),Z7809,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4200,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,Z6058,Z1016,Z1016⟩,⟨(R u108 Z1859 108),Z7050,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u80 Z387 80),Z4512,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1239,Z6452,Z1239,Z1239⟩,⟨(R u57 Z2080 57),Z7262,(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z3319⟩,⟨⟨(R u80 Z592 80),(R Z4788 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1446,Z6721,Z1446,Z1446⟩,⟨(R (R u110 Z2377 110) u112 112),Z7635,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3579⟩,⟨⟨(R u80 Z759 80),(R Z5120 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1596 91),Z6858,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2688 116),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z830,(R Z5472 u22 22),Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6929,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2804⟩,⟨⟨Z177,(R Z4314 u22 22),Z177,Z177⟩,⟨Z1134,Z6160,Z1134,Z1134⟩,⟨(R u101 Z1902 101),(R Z7117 u128 128),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z441 65),Z4586,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z6503,Z1329,Z1329⟩,⟨(R u108 Z2159 108),Z7343,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3378⟩,⟨⟨(R Z643 u5 5),(R (R Z4842 u8 8) u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1507,Z6754,Z1507,Z1507⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z7692,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,Z3661⟩⟩,⟨⟨⟨Z35,Z4052,Z35,Z35⟩,⟨Z911,Z5787,Z911,Z911⟩,⟨Z1787,(R Z6981 u128 128),Z1787,Z1787⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4368 u22 22),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z6232 u128 128),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 (R u37 Z1961 37) 55),(R Z7151 u128 128),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u110 Z3203 110)⟩,⟨⟨Z497,(R Z4672 u112 112),Z497,Z497⟩,⟨(R u91 Z1379 91),(R Z6567 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2257 108),Z7374,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3443⟩,⟨⟨(R u80 Z700 80),(R (R Z4886 u8 8) u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1535,Z6795,Z1535,Z1535⟩,⟨(R Z2564 u52 52),Z7743,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),Z6000,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 Z1847 116),Z7013,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2944 121)⟩,⟨⟨Z334,(R Z4444 u112 112),Z334,Z334⟩,⟨Z1201,Z6358,Z1201,Z1201⟩,⟨(R u56 Z2028 56),(R Z7237 u128 128),(R u56 Z2028 56),(R u56 Z2028 56)⟩,Z3274⟩,⟨⟨(R u91 Z548 91),(R (R Z4761 u8 8) u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),Z6678,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z7528,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3517⟩,⟨⟨Z724,Z5062,Z724,Z724⟩,⟨(R u27 Z1554 27),Z6831,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2592,Z3839⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4228 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z6064,Z1026,Z1026⟩,⟨(R u116 Z1863 116),Z7058,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2980 121)⟩,⟨⟨Z391,(R Z4526 u112 112),Z391,Z391⟩,⟨(R Z1249 u120 120),Z6461,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2112,(R Z7271 u128 128),Z2112,Z2112⟩,Z3326⟩,⟨⟨(R u80 Z603 80),(R (R Z4800 u8 8) u22 22),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u21 Z1461 21),Z6728,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R u110 Z2381 110) u112 112),Z7643,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,Z3602⟩,⟨⟨(R u80 Z804 80),Z5137,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1608,(R Z6877 u128 128),Z1608,Z1608⟩,(R (R u116 Z2695 116) u120 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z859 65),Z5662,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1726,Z6949,Z1726,Z1726⟩,(R u55 (R Z2832 u53 53) 55)⟩,⟨⟨Z189,(R Z4324 u22 22),Z189,Z189⟩,⟨Z1138,Z6178,Z1138,Z1138⟩,⟨(R u110 (R u101 Z1933 101) 110),Z7125,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u121 Z3138 121)⟩,⟨⟨Z459,Z4612,Z459,Z459⟩,⟨Z1347,(R Z6530 u128 128),Z1347,Z1347⟩,⟨Z2170,Z7350,Z2170,Z2170⟩,Z3385⟩,⟨⟨Z665,(R Z4856 u8 8),Z665,Z665⟩,⟨Z1516,Z6761,Z1516,Z1516⟩,⟨(R u57 Z2497 57),Z7700,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z5907,Z927,Z927⟩,⟨Z1808,Z6989,Z1808,Z1808⟩,(R u57 Z2929 57)⟩,⟨⟨Z294,Z4380,Z294,Z294⟩,⟨(R u55 (R u21 Z1161 21) 55),Z6252,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u37 Z1971 37),Z7176,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u55 Z3219 55)⟩,⟨⟨Z507,Z4724,Z507,Z507⟩,⟨(R u91 Z1383 91),Z6589,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),Z7501,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3449⟩,⟨⟨(R u110 Z706 110),Z4905,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1540,Z6801,Z1540,Z1540⟩,⟨(R u116 Z2571 116),(R Z7762 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,(R Z6026 u128 128),Z985,Z985⟩,⟨Z1851,(R Z7035 u128 128),Z1851,Z1851⟩,(R u57 Z2948 57)⟩,⟨⟨Z350,Z4472,Z350,Z350⟩,⟨(R u56 Z1219 56),Z6366,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2060 u120 120),Z7243,(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u91 Z557 91),(R Z4770 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),(R Z6707 u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),(R Z7538 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3524⟩,⟨⟨(R Z747 u16 16),(R Z5089 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1570 27),Z6839,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2630 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4264,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1031 116),(R Z6098 u128 128),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1889 101),Z7083,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z395,Z4542,Z395,Z395⟩,⟨(R Z1253 u120 120),Z6474,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2139 u44 44) u46 46),Z7309,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,Z3335⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R (R Z4806 u8 8) u22 22) u112 112),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1476,Z6734,Z1476,Z1476⟩,⟨Z2389,(R Z7651 u128 128),Z2389,Z2389⟩,Z3616⟩,⟨⟨(R u80 Z809 80),Z5156,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1631 u16 16),Z6893,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u101 Z2732 101),(R Z3976 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3988 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z820 80),(R Z5425 u22 22),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u80 Z1646 80),Z6906,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2784⟩,⟨⟨(R Z162 u8 8),(R Z4288 u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6126,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1894 101),(R Z7094 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z402,Z4552,Z402,Z402⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6492 u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2148 110),Z7332,(R u110 Z2148 110),(R u110 Z2148 110)⟩,Z3352⟩,⟨⟨Z624,(R Z4828 u8 8),Z624,Z624⟩,⟨(R Z1498 u85 85),Z6740,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2429 u112 112),Z7664,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4038 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z892,(R Z5735 u112 112),Z892,Z892⟩,⟨Z1759,(R Z6958 u128 128),Z1759,Z1759⟩,(R u56 (R u55 Z2868 55) 56)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4342 u22 22) u112 112),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1143 u85 85),Z6198,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1938 101),Z7134,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3158⟩,⟨⟨Z472,(R Z4652 u112 112),Z472,Z472⟩,⟨Z1357,Z6538,Z1357,Z1357⟩,⟨(R u108 Z2203 108),Z7359,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3418⟩,⟨⟨Z671,(R Z4863 u8 8),Z671,Z671⟩,⟨(R Z1526 u22 22),Z6769,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2547,(R Z7711 u128 128),Z2547,Z2547⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z5968,Z934,Z934⟩,⟨Z1817,Z6998,Z1817,Z1817⟩,(R u121 Z2934 121)⟩,⟨⟨Z300,Z4416,Z300,Z300⟩,⟨Z1182,Z6262,Z1182,Z1182⟩,⟨(R u101 Z1986 101),Z7212,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z512,(R Z4738 u8 8),Z512,Z512⟩,⟨(R u91 Z1389 91),(R Z6600 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z7512,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3495⟩,⟨⟨(R u80 Z711 80),Z4915,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1545,Z6820,Z1545,Z1545⟩,⟨(R u116 Z2579 116),Z7788,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4180,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1006,Z6048,Z1006,Z1006⟩,⟨(R u116 Z1856 116),Z7043,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2956 57)⟩,⟨⟨Z383,Z4504,Z383,Z383⟩,⟨Z1232,(R Z6399 u128 128),Z1232,Z1232⟩,⟨(R u57 Z2070 57),Z7254,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3283⟩,⟨⟨Z579,(R Z4783 u8 8),Z579,Z579⟩,⟨(R u91 Z1425 91),Z6717,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2365 110),(R Z7565 u128 128),(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3572⟩,⟨⟨(R u80 Z755 80),Z5105,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1590 91),Z6851,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2682 116),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3996 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u80 Z827 80) u112 112),(R Z5443 u22 22),(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6920,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2801 u120 120)⟩,⟨⟨(R Z166 u8 8),Z4308,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z6138,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1898 101),Z7110,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z429,Z4580,Z429,Z429⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6496,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z7338,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3373⟩,⟨⟨(R Z639 u5 5),(R Z4836 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1503,Z6750,Z1503,Z1503⟩,⟨(R Z2433 u112 112),(R Z7686 u128 128),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4046 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u22 22),Z5752,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1765,Z6974,Z1765,Z1765⟩,(R u56 Z2875 56)⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R Z4360 u22 22),(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨Z1147,Z6223,Z1147,Z1147⟩,⟨Z1958,(R Z7144 u128 128),Z1958,Z1958⟩,(R u110 Z3194 110)⟩,⟨⟨Z480,(R Z4666 u112 112),Z480,Z480⟩,⟨(R u27 Z1372 27),Z6560,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2251 108),Z7367,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3436⟩,⟨⟨Z688,(R Z4880 u8 8),Z688,Z688⟩,⟨Z1531,Z6776,Z1531,Z1531⟩,⟨Z2561,Z7733,Z2561,Z2561⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),Z5990,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1825,Z7006,Z1825,Z1825⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4432,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z6290 u128 128),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z1999 101),Z7230,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3271⟩,⟨⟨(R u27 Z522 27),(R Z4756 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),(R Z6626 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z7522,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3510⟩,⟨⟨(R u110 Z715 110),Z5020,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1551,(R Z6828 u128 128),Z1551,Z1551⟩,⟨Z2584,(R Z7811 u128 128),Z2584,Z2584⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4216,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1019 116),Z6059,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1860 116),(R Z7052 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u80 Z388 80),Z4514,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1241,Z6454,Z1241,Z1241⟩,⟨(R u121 Z2093 121),(R Z7264 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3321⟩,⟨⟨Z593,(R Z4791 u8 8),Z593,Z593⟩,⟨Z1447,Z6722,Z1447,Z1447⟩,⟨(R (R u110 Z2378 110) u112 112),Z7638,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,Z3591⟩,⟨⟨(R u80 Z760 80),Z5124,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1597 91),Z6860,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2689 116),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5550,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6931 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2805 u120 120)⟩,⟨⟨Z184,(R Z4316 u22 22),Z184,Z184⟩,⟨Z1135,(R Z6166 u128 128),Z1135,Z1135⟩,⟨(R u101 Z1903 101),Z7118,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z443 65),Z4587,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,Z6504,Z1330,Z1330⟩,⟨(R u110 Z2160 110),Z7344,(R u110 Z2160 110),(R u110 Z2160 110)⟩,Z3380⟩,⟨⟨(R Z644 u5 5),(R Z4846 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1510,Z6755,Z1510,Z1510⟩,⟨(R (R Z2460 u16 16) u44 44),Z7694,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4060,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z5788,Z920,Z920⟩,⟨Z1788,Z6982,Z1788,Z1788⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4372,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1156,Z6238,Z1156,Z1156⟩,⟨(R u37 Z1962 37),Z7164,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u110 Z3204 110)⟩,⟨⟨Z501,Z4684,Z501,Z501⟩,⟨(R u91 Z1380 91),(R Z6568 u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2258 108),(R Z7376 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3445⟩,⟨⟨(R u110 (R u80 Z701 80) 110),(R (R Z4887 u8 8) u112 112),(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,⟨Z1537,Z6796,Z1537,Z1537⟩,⟨(R Z2567 u52 52),Z7745,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z970 91),Z6010,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1848,(R Z7015 u128 128),Z1848,Z1848⟩,(R u121 Z2945 121)⟩,⟨⟨Z347,Z4466,Z347,Z347⟩,⟨Z1206,Z6361,Z1206,Z1206⟩,⟨(R (R Z2033 u8 8) u38 38),Z7238,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u91 Z550 91),(R Z4765 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),(R Z6688 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z7530 u128 128),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3519⟩,⟨⟨Z735,Z5072,Z735,Z735⟩,⟨(R u27 Z1558 27),Z6834,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2594,Z3840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4252,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z6070,Z1027,Z1027⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7060,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2981 121)⟩,⟨⟨Z392,(R Z4528 u112 112),Z392,Z392⟩,⟨(R Z1250 u120 120),Z6462,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2117,Z7284,Z2117,Z2117⟩,Z3327⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z4801 u8 8) u22 22),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u21 Z1462 21),(R Z6730 u128 128),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2382,Z7644,Z2382,Z2382⟩,Z3603⟩,⟨⟨(R u80 Z805 80),Z5138,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1621,(R Z6882 u128 128),Z1621,Z1621⟩,(R (R u116 Z2696 116) u120 120),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z866 65),Z5671,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1734 u38 38),Z6950,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u56 (R u55 Z2861 55) 56)⟩,⟨⟨Z190,(R Z4326 u22 22),Z190,Z190⟩,⟨Z1139,Z6186,Z1139,Z1139⟩,⟨(R u101 Z1934 101),(R Z7127 u128 128),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z462,(R Z4622 u112 112),Z462,Z462⟩,⟨Z1350,(R Z6531 u128 128),Z1350,Z1350⟩,⟨(R Z2193 u44 44),(R Z7352 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3390⟩,⟨⟨Z666,(R Z4857 u8 8),Z666,Z666⟩,⟨Z1519,(R Z6763 u128 128),Z1519,Z1519⟩,⟨(R u121 Z2516 121),Z7702,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4074,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z5954,Z930,Z930⟩,⟨Z1812,(R Z6991 u128 128),Z1812,Z1812⟩,(R u121 Z2930 121)⟩,⟨⟨Z295,Z4384,Z295,Z295⟩,⟨(R u21 Z1162 21),Z6254,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z7180,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,Z3253⟩,⟨⟨Z508,Z4726,Z508,Z508⟩,⟨(R u91 Z1384 91),Z6590,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),Z7502,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3462⟩,⟨⟨(R u110 Z707 110),Z4908,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1541,Z6803,Z1541,Z1541⟩,⟨Z2573,(R Z7767 u128 128),Z2573,Z2573⟩,Z3776⟩⟩,⟨⟨⟨Z87,Z4150,Z87,Z87⟩,⟨Z989,(R Z6028 u128 128),Z989,Z989⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7037,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2949 57)⟩,⟨⟨Z352,Z4476,Z352,Z352⟩,⟨(R (R Z1222 u8 8) u22 22),Z6370,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2061 u112 112) u120 120),Z7245,(R (R Z2061 u112 112) u120 120),(R (R Z2061 u112 112) u120 120)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u91 Z558 91),(R Z4776 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),(R Z6708 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z7541,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3525⟩,⟨⟨(R u80 Z751 80),(R Z5090 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1580 91),Z6840,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2646 u119 119),Z3860⟩⟩,⟨⟨⟨Z139,Z4268,Z139,Z139⟩,⟨(R u116 Z1033 116),(R Z6100 u128 128),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1890 101),Z7085,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u80 Z396 80),Z4544,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1254,Z6482,Z1254,Z1254⟩,⟨(R (R Z2140 u44 44) u46 46),Z7310,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3337⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z4807 u8 8) u22 22),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1483,Z6736,Z1483,Z1483⟩,⟨Z2392,Z7652,Z2392,Z2392⟩,Z3619⟩,⟨⟨(R u80 Z811 80),Z5171,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1632 u16 16),Z6898,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u101 Z2734 101),(R Z3978 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3990 u8 8) u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z824 80),(R Z5431 u22 22),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u80 Z1649 80),Z6909,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2788⟩,⟨⟨(R Z163 u8 8),Z4302,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z6130,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1895 101),Z7107,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z406,(R Z4562 u112 112),Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6493,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2150 110),Z7333,(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3353⟩,⟨⟨Z630,(R Z4829 u8 8),Z630,Z630⟩,⟨(R Z1499 u85 85),Z6745,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2430 u112 112),(R Z7666 u128 128),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4040 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z898,(R Z5737 u112 112),Z898,Z898⟩,⟨Z1760,Z6971,Z1760,Z1760⟩,(R u56 (R u55 Z2869 55) 56)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4344 u22 22) u112 112),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1144 u85 85),Z6202,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z7136 u128 128),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,Z3173⟩,⟨⟨Z475,(R Z4654 u112 112),Z475,Z475⟩,⟨Z1358,Z6540,Z1358,Z1358⟩,⟨(R u108 Z2205 108),(R Z7361 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3432⟩,⟨⟨Z676,(R Z4867 u8 8),Z676,Z676⟩,⟨Z1527,Z6770,Z1527,Z1527⟩,⟨Z2551,Z7724,Z2551,Z2551⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4110,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,Z5974,Z935,Z935⟩,⟨Z1818,(R Z7000 u128 128),Z1818,Z1818⟩,(R u121 Z2935 121)⟩,⟨⟨Z320,Z4420,Z320,Z320⟩,⟨(R Z1195 u85 85),Z6264,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1988 101),(R Z7214 u128 128),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u27 Z515 27),(R (R Z4744 u8 8) u112 112),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1390 91),Z6610,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z7513,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3496⟩,⟨⟨(R u110 (R u80 Z712 80) 110),Z4918,(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,⟨Z1546,Z6821,Z1546,Z1546⟩,⟨(R u116 Z2580 116),(R Z7790 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4186,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1011 u52 52),Z6054,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1857,Z7044,Z1857,Z1857⟩,(R u121 Z2973 121)⟩,⟨⟨(R u80 Z384 80),Z4506,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1235,(R Z6400 u128 128),Z1235,Z1235⟩,⟨(R u57 Z2074 57),(R Z7256 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u56 Z3284 56)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4785 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),Z6719,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2374 110),Z7633,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3574⟩,⟨⟨(R u80 Z757 80),Z5117,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1591 91),Z6853,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2683 116),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3998 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u80 Z828 80) u112 112),(R (R Z5447 u22 22) u112 112),(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6921,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2802 u120 120)⟩,⟨⟨(R Z167 u8 8),Z4310,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1132,Z6140,Z1132,Z1132⟩,⟨(R u101 Z1899 101),Z7113,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u65 Z434 65),Z4582,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z6501,Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z7340,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3375⟩,⟨⟨(R Z640 u5 5),(R Z4838 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1504,Z6752,Z1504,Z1504⟩,⟨Z2434,Z7688,Z2434,Z2434⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4048 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z908 u22 22),(R Z5773 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1773,Z6977,Z1773,Z1773⟩,(R u56 Z2879 56)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4362 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1148,Z6224,Z1148,Z1148⟩,⟨(R u37 Z1959 37),Z7147,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u110 Z3201 110)⟩,⟨⟨Z481,(R Z4668 u112 112),Z481,Z481⟩,⟨(R u27 Z1377 27),(R Z6565 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),(R Z7369 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3437⟩,⟨⟨(R u80 Z698 80),(R Z4881 u8 8),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1533,(R Z6778 u128 128),Z1533,Z1533⟩,⟨(R Z2562 u52 52),Z7738,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4130 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z947 27),Z5994,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1831,(R Z7008 u128 128),Z1831,Z1831⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4436,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1199 u119 119),(R Z6292 u128 128),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2009 u119 119),Z7233,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u27 Z531 27),(R Z4758 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),(R Z6627 u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z7523,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3512⟩,⟨⟨(R u110 Z716 110),Z5057,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1552,Z6829,Z1552,Z1552⟩,⟨Z2586,(R Z7816 u128 128),Z2586,Z2586⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4220,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1022 116),Z6060,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7056,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2978 121)⟩,⟨⟨Z389,Z4516,Z389,Z389⟩,⟨Z1244,Z6456,Z1244,Z1244⟩,⟨(R u121 Z2100 121),Z7267,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3322⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4792 u8 8) u112 112),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1450,Z6723,Z1450,Z1450⟩,⟨(R (R u110 Z2379 110) u112 112),Z7640,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,Z3593⟩,⟨⟨Z770,Z5126,Z770,Z770⟩,⟨(R u91 Z1598 91),(R Z6862 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2693 116),(R Z3895 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5592,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6947,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 (R u55 Z2811 55) 56)⟩,⟨⟨Z186,(R Z4318 u22 22),Z186,Z186⟩,⟨Z1136,(R Z6167 u128 128),Z1136,Z1136⟩,⟨(R u101 Z1904 101),Z7120,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z450 65),Z4588,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1331,Z6522,Z1331,Z1331⟩,⟨(R u110 Z2161 110),Z7345,(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3382⟩,⟨⟨Z647,(R Z4847 u8 8),Z647,Z647⟩,⟨Z1512,Z6756,Z1512,Z1512⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),(R Z7696 u128 128),(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4062 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,(R Z5851 u112 112),Z923,Z923⟩,⟨Z1789,Z6984,Z1789,Z1789⟩,(R u57 Z2924 57)⟩,⟨⟨Z284,Z4376,Z284,Z284⟩,⟨(R u55 Z1158 55),Z6246,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u37 Z1969 37),(R Z7166 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z3206 u128 128)⟩,⟨⟨Z504,Z4706,Z504,Z504⟩,⟨(R u91 Z1381 91),Z6570,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2259 108),Z7389,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3446⟩,⟨⟨Z702,(R (R Z4888 u8 8) u112 112),Z702,Z702⟩,⟨Z1538,Z6797,Z1538,Z1538⟩,⟨(R u116 Z2568 116),(R Z7747 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z971 91),Z6018,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1849 108),Z7028,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2946⟩,⟨⟨Z348,Z4468,Z348,Z348⟩,⟨(R u56 Z1208 56),Z6362,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2058 u112 112) u120 120),Z7239,(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,Z3276⟩,⟨⟨(R u91 Z554 91),(R Z4766 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),(R Z6705 u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7531,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3521⟩,⟨⟨Z738,Z5078,Z738,Z738⟩,⟨(R u27 Z1559 27),Z6836,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u55 Z2613 55),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4256 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1028 116),Z6072,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1879 37),Z7065,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u80 Z393 80),Z4532,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1251 u120 120),Z6463,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2126,(R Z7291 u128 128),Z2126,Z2126⟩,Z3328⟩,⟨⟨Z605,(R (R Z4802 u8 8) u22 22),Z605,Z605⟩,⟨(R u21 Z1467 21),Z6731,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2383,Z7647,Z2383,Z2383⟩,Z3613⟩,⟨⟨(R u80 Z806 80),Z5139,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1629 u16 16),Z6889,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R u116 Z2698 116) u120 120),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4022 u8 8) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z878 u85 85),(R Z5692 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1735 u38 38),Z6951,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u56 (R u55 Z2862 55) 56)⟩,⟨⟨Z191,(R Z4328 u22 22),Z191,Z191⟩,⟨Z1140,Z6189,Z1140,Z1140⟩,⟨(R u101 Z1935 101),Z7128,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z463,(R Z4624 u112 112),Z463,Z463⟩,⟨Z1354,(R Z6532 u128 128),Z1354,Z1354⟩,⟨(R u108 Z2197 108),Z7353,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3401⟩,⟨⟨Z668,(R Z4858 u8 8),Z668,Z668⟩,⟨(R Z1521 u22 22),Z6765,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2519 121),(R Z7704 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4078,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,Z5958,Z931,Z931⟩,⟨Z1813,Z6992,Z1813,Z1813⟩,(R u121 Z2931 121)⟩,⟨⟨Z296,(R Z4394 u112 112),Z296,Z296⟩,⟨(R u55 (R u21 Z1164 21) 55),Z6256,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u37 Z1973 37),(R Z7187 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z509,Z4728,Z509,Z509⟩,⟨(R u91 Z1385 91),Z6591,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z7504,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3463⟩,⟨⟨(R u80 Z708 80),Z4909,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1542,(R Z6805 u128 128),Z1542,Z1542⟩,⟨Z2574,Z7771,Z2574,Z2574⟩,Z3780⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,⟨Z995,Z6030,Z995,Z995⟩,⟨(R u108 Z1853 108),Z7039,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z380,(R Z4486 u112 112),Z380,Z380⟩,⟨Z1228,Z6390,Z1228,Z1228⟩,⟨(R (R Z2062 u112 112) u120 120),(R Z7247 u128 128),(R (R Z2062 u112 112) u120 120),(R (R Z2062 u112 112) u120 120)⟩,Z3280⟩,⟨⟨Z560,(R (R Z4777 u8 8) u112 112),Z560,Z560⟩,⟨(R u91 Z1422 91),Z6713,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),Z7543,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3550⟩,⟨⟨(R u80 Z752 80),(R Z5091 u22 22),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1584 91),Z6845,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2675 116),Z3861⟩⟩,⟨⟨⟨Z141,Z4270,Z141,Z141⟩,⟨(R u116 Z1034 116),Z6106,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1891 101),Z7087,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u80 Z397 80),Z4546,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6489 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2143 u44 44) u46 46),Z7311,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,Z3339⟩,⟨⟨Z619,(R Z4815 u8 8),Z619,Z619⟩,⟨(R Z1494 u85 85),Z6737,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2395,Z7655,Z2395,Z2395⟩,Z3620⟩,⟨⟨(R u80 Z814 80),Z5276,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u80 Z1635 80),(R Z6900 u128 128),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R (R Z2748 u85 85) u119 119),(R Z3979 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25794 ok25794)
