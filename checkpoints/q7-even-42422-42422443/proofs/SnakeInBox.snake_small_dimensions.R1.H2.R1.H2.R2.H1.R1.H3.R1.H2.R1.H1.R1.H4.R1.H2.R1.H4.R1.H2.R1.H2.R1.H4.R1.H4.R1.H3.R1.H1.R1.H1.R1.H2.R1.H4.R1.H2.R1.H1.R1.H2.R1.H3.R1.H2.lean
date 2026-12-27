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
private def s21701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927927625547800) (lf 57349) (lf 57349)) (node (lf 11611185293) (lf 1080973874214535226) (lf 11611185293) (lf 11611185293)) (lf 52232641372183) (lf 8658034745)) (node (node (lf 147337511018500) (lf 954870335466537012) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515699) (lf 16577511494) (lf 1515699) (lf 1515699)) (lf 121510330736797) (lf 9445881521099734106334)) (node (node (lf 120407194837147) (lf 1144040762276560998) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557187741) (lf 130851279847436) (lf 106115557187741) (lf 106115557187741)) (lf 134156258156770) (lf 3195163)) (node (node (lf 15235063971) (lf 1144040758854008934) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093634) (lf 1153042459476590672) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13503516619794991923246) (lf 3195229))) (node (node (node (lf 1597575) (lf 1135014318951071772) (lf 1597575) (lf 1597575)) (node (lf 1958063) (lf 1135039062526099552) (lf 1958063) (lf 1958063)) (lf 14430052505) (lf 17114816699)) (node (node (lf 113261375897734) (lf 1144021520219095098) (lf 113261375897734) (lf 113261375897734)) (node (lf 3825639465) (lf 16577839214) (lf 3825639465) (lf 3825639465)) (lf 69825364451359) (lf 14167680482238421467232)) (node (node (lf 51131384569883) (lf 1008889889079164952) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401697964) (lf 129752707727386) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1108016365720617126) (lf 3195179)) (node (node (lf 125906229436549) (lf 6641602571436743295004) (lf 125906229436549) (lf 125906229436549)) (lf 1486246157188972610) (lf 141303419363565) (lf 3342701))) (node (node (node (lf 1543577607) (lf 900827139132686376) (lf 1543577607) (lf 1543577607)) (node (lf 16174817453) (lf 1062947927477813256) (lf 16174817453) (lf 16174817453)) (lf 1117015867118911640) (lf 141304224768189)) (node (node (lf 5704687645) (lf 131954818703432) (lf 5704687645) (lf 5704687645)) (node (lf 4228341787) (lf 8781343808202534502408) (lf 4228341787) (lf 4228341787)) (lf 9371950412022486253726) (lf 141303956250817)) (node (node (lf 120956816408716) (lf 1008900884195442732) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114341567) (lf 8191345250811324891172) (lf 17114341567) (lf 17114341567)) (lf 7449976939) (lf 3359035)) (node (node (lf 1384489) (lf 1117024659453181980) (lf 1384489) (lf 1384489)) (lf 5436465223) (lf 1859763) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 1008900880973979692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482931) (lf 1153019920293822476) (lf 1482931) (lf 1482931)) (lf 68725987057749) (lf 9445872513900345000124)) (node (node (lf 7895918115861830975622) (lf 1144031966183538774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 8781713103371979554824) (lf 68723570860085) (lf 68723570860085)) (lf 140752589668572) (lf 3211529)) (node (node (lf 999903581552459926) (lf 1026930675867746376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559293) (lf 15838576720) (lf 17248559293) (lf 17248559293)) (lf 132507057823949) (lf 3342667)) (node (node (lf 1342104577880981538) (lf 9297969755648862617644) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 184724396580936) (lf 16712114357) (lf 107214867136570)))) (node (node (node (node (lf 286727) (lf 1135014318682636312) (lf 286727) (lf 286727)) (node (lf 15906218125) (lf 1080973874617188416) (lf 15906218125) (lf 15906218125)) (lf 14967038163) (lf 17249018041)) (node (node (lf 112711552966797) (lf 131954483036212) (lf 112711552966797) (lf 112711552966797)) (node (lf 2023609) (lf 2023504) (lf 2023609) (lf 2023609)) (lf 8265136760400524181660) (lf 9408965512754617893054)) (node (node (lf 981886983818403986) (lf 1135043458626453624) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399599773) (lf 1071933684510752780) (lf 103916399599773) (lf 103916399599773)) (lf 134156258156708) (lf 3326235)) (node (node (lf 55528894308389) (lf 6641530511643681980440) (lf 55528894308389) (lf 55528894308389)) (lf 1646665) (lf 132507192058063) (lf 3342685))) (node (node (node (lf 873787397950718084) (lf 900827138461597726) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745468561) (lf 1117024664419237990) (lf 11745468561) (lf 11745468561)) (lf 15101239449) (lf 2072701)) (node (node (lf 9731940489) (lf 1008913531800387648) (lf 9731940489) (lf 9731940489)) (node (lf 8120705081) (lf 990900781685899334) (lf 8120705081) (lf 8120705081)) (lf 105785658228184424664186910) (lf 141304359002305)) (node (node (lf 4093878285) (lf 1116976280136253464) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808193998979228) (lf 103365099356196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6913040425) (lf 3326251)) (node (node (lf 8412526037914533249156) (lf 1080958479038251036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1925325) (lf 140753663541484) (lf 3260783))) (node (node (node (lf 1122439) (lf 1026927928699289640) (lf 1122439) (lf 1122439)) (node (lf 16174620817) (lf 806229005090111500) (lf 16174620817) (lf 16174620817)) (lf 6376087579) (lf 141304224719085)) (node (node (lf 10182981059645553180676) (lf 963886881576763476) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 855787295844221082) (lf 8781388844198808289288) (lf 855787295844221082) (lf 855787295844221082)) (lf 6510338141) (lf 9482770506747171569856)) (node (node (lf 120958896808076) (lf 1116988374764159022) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819226783) (lf 122058407919676) (lf 12819226783) (lf 12819226783)) (lf 15906726115) (lf 3309885)) (node (node (lf 3825541129) (lf 8264979101420431556638) (lf 3825541129) (lf 3825541129)) (lf 7449731143) (lf 8389599349) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 131952938606636) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 891811142845382682) (lf 1482805) (lf 1482805)) (lf 12839492374438441861204) (lf 2089087)) (node (node (lf 12416393353) (lf 131956429316192) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 8117261023746805940236) (lf 35738221977629) (lf 35738221977629)) (lf 15772475619) (lf 3178765)) (node (node (lf 6510092319) (lf 1035944472192270420) (lf 6510092319) (lf 6510092319)) (node (lf 680003) (lf 129757136912476) (lf 680003) (lf 680003)) (lf 139104127590605) (lf 3260753)) (node (node (lf 1342130966965370914) (lf 8265042159511796252716) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 14698586323) (lf 16443547861) (lf 123154966773827)))) (node (node (node (node (lf 548899) (lf 878307490923020316) (lf 548899) (lf 548899)) (node (lf 130304812884109) (lf 1080989268317077576) (lf 130304812884109) (lf 130304812884109)) (lf 122609976631495) (lf 8389615675)) (node (node (lf 918828892453732493) (lf 878307492936286266) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564839) (lf 14899634270) (lf 1564839) (lf 1564839)) (lf 9298167940976408625308) (lf 70927023841345)) (node (node (lf 1946378253) (lf 711652313672171544) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472885) (lf 7305649328194964455450) (lf 139101174472885) (lf 139101174472885)) (lf 7449927751) (lf 3277089)) (node (node (lf 125905424130211) (lf 6862963498122637312024) (lf 125905424130211) (lf 125905424130211)) (lf 5436416009) (lf 140203773452495) (lf 3318163))) (node (node (node (lf 2483101701) (lf 1116999920575774750) (lf 2483101701) (lf 2483101701)) (node (lf 16174669993) (lf 806221308240166920) (lf 16174669993) (lf 16174669993)) (lf 16711950537) (lf 70926889492573)) (node (node (lf 5570256915) (lf 1116999922857476160) (lf 5570256915) (lf 5570256915)) (node (lf 12953526425) (lf 135804584968272) (lf 12953526425) (lf 12953526425)) (lf 123710025097375) (lf 141304358904033)) (node (node (lf 6241361933) (lf 1008892088102420508) (lf 6241361933) (lf 6241361933)) (node (lf 8523358271) (lf 120957285662756) (lf 8523358271) (lf 8523358271)) (lf 8121000009) (lf 3375413)) (node (node (lf 3154436131) (lf 9297969746852769595420) (lf 3154436131) (lf 3154436131)) (lf 1794243) (lf 2007267) (lf 3482023))) (node (node (node (lf 1368199) (lf 1135014319756378152) (lf 1368199) (lf 1368199)) (node (lf 1080959579624636560) (lf 9395658764) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 16846135515) (lf 141304224653501)) (node (node (lf 10671562903) (lf 131955624009812) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 9127460872) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 70925010313297) (lf 3162371)) (node (node (lf 6375596059) (lf 1008905282241953844) (lf 6375596059) (lf 6375596059)) (node (lf 4362592317) (lf 13288210502) (lf 4362592317) (lf 4362592317)) (lf 1941613) (lf 3547567)) (node (node (lf 12416524453) (lf 1080987067146305576) (lf 12416524453) (lf 12416524453)) (lf 1695943) (lf 8389566549) (lf 3211649))) (node (node (node (lf 6198790635083801870468) (lf 1144021519279570988) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103916265447589) (lf 12013830180) (lf 103916265447589) (lf 103916265447589)) (lf 12839492374438441811996) (lf 141304358985967)) (node (node (lf 50031738724379) (lf 1035953271707844708) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311901) (lf 103363488743436) (lf 68723839311901) (lf 68723839311901)) (lf 7315693667) (lf 3293453)) (node (node (lf 1297071879068287000) (lf 131956428898400) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1859779) (lf 130856782774366) (lf 1859779) (lf 1859779)) (lf 9298240007368016167084) (lf 3391829)) (node (node (lf 7315234853) (lf 1080987067548958766) (lf 7315234853) (lf 7315234853)) (lf 1744981) (lf 991351) (lf 138551552508028)))) (node (node (node (node (lf 1335429) (lf 1026927927893983260) (lf 1335429) (lf 1335429)) (node (lf 1433767) (lf 1144046260170244168) (lf 1433767) (lf 1433767)) (lf 16711868629) (lf 16980599003)) (node (node (lf 95668115996806) (lf 1035935129162006586) (lf 95668115996806) (lf 95668115996806)) (node (lf 2023575) (lf 15838666860) (lf 2023575) (lf 2023575)) (lf 69825498701911) (lf 70926889590881)) (node (node (lf 4093878299) (lf 837753103238774808) (lf 4093878299) (lf 4093878299)) (node (lf 139100905971885) (lf 108861986488346) (lf 139100905971885) (lf 139100905971885)) (lf 131407143297191) (lf 3309861)) (node (node (lf 99517145063557) (lf 9150593950447406153752) (lf 99517145063557) (lf 99517145063557)) (lf 876623) (lf 8855513644349823500462) (lf 3178861))) (node (node (node (lf 9463472261) (lf 878297596123529256) (lf 9463472261) (lf 9463472261)) (node (lf 12953428137) (lf 9127780360) (lf 12953428137) (lf 12953428137)) (lf 1117015867253227720) (lf 114852675792889672658419772)) (node (node (lf 945853788618670227) (lf 963880284506996808) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622809) (lf 1112519965682810988) (lf 16711622809) (lf 16711622809)) (lf 140202699579551) (lf 141304224686305)) (node (node (lf 121506572230797) (lf 810742500590780460) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 140748495257636) (lf 8523341855) (lf 8523341855)) (lf 1621351947657871400) (lf 3522869)) (node (node (lf 15503515811) (lf 1080973872201269276) (lf 15503515811) (lf 15503515811)) (lf 15906611405) (lf 2056419) (lf 3252619))) (node (node (node (lf 1122313) (lf 837764093187670060) (lf 1122313) (lf 1122313)) (node (lf 434227) (lf 891811141905858572) (lf 434227) (lf 434227)) (lf 14967070875) (lf 139104664395965)) (node (node (lf 14429642899) (lf 1008923977362178134) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 130851011411976) (lf 35738222026781) (lf 35738222026781)) (lf 15101321437) (lf 3326211)) (node (node (lf 12819095707) (lf 1035933477075992640) (lf 12819095707) (lf 12819095707)) (node (lf 11806492703664705601592) (lf 130855172161606) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1639378441399517228) (lf 3162443)) (node (node (lf 3959808045) (lf 1144046258022760488) (lf 3959808045) (lf 3959808045)) (lf 1513262256791076936) (lf 7852433461) (lf 107213659177000))) (node (node (node (lf 7379454317793767399558) (lf 1135014320159031342) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1098981675520925874) (lf 16577429564) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 123709890928797) (lf 141304358887615)) (node (node (lf 10404369013426501156891) (lf 1144039662764933220) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 95507501207548606221221916) (lf 9395896332) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7315693605) (lf 3227925)) (node (node (lf 1297089473536032792) (lf 1144039659342381156) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 98530627489893313900199942) (lf 140753461313646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9298240007367613317292) (lf 3408215)) (node (node (lf 33538124849165) (lf 8265042163909842763828) (lf 33538124849165) (lf 33538124849165)) (lf 16443482325) (lf 2089207) (lf 878307490654584856))))) (node (node (node (node (node (lf 155653) (lf 1035935126880305176) (lf 155653) (lf 155653)) (node (lf 15906218149) (lf 1080987068354265146) (lf 15906218149) (lf 15906218149)) (lf 12618104422856248672326) (lf 13872528070710259515448)) (node (node (lf 147337511141389) (lf 1008913530995081268) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564857) (lf 655411) (lf 1564857) (lf 1564857)) (lf 139103053717661) (lf 9445881521099734106302)) (node (node (lf 837756402579759250) (lf 136355549569144) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399665325) (lf 140746884644876) (lf 103916399665325) (lf 103916399665325)) (lf 129757741858980) (lf 3244315)) (node (node (lf 1351717) (lf 138554572406908) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 1071978764487606352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13503584176538449985582) (lf 3244381))) (node (node (node (lf 1335443) (lf 1144021518205829148) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1144046261780856928) (lf 16040452263) (lf 16040452263)) (lf 16711868569) (lf 16846250171)) (node (node (lf 9731940489) (lf 900827140743299136) (lf 9731940489) (lf 9731940489)) (node (lf 8120639541) (lf 17181335680) (lf 8120639541) (lf 8120639541)) (lf 69825364418591) (lf 141304359002361)) (node (node (lf 237581) (lf 1026904287588679704) (lf 237581) (lf 237581)) (node (lf 9298023808194401697948) (lf 130852219371546) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9076870067985174806694) (lf 3244331)) (node (node (lf 6641602578041397330052) (lf 6862963500321660567580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1695949) (lf 16175194349) (lf 3162479))) (node (node (node (lf 2617319431) (lf 954870334661230632) (lf 2617319431) (lf 2617319431)) (node (lf 16174653585) (lf 1071931485487259656) (lf 16174653585) (lf 16174653585)) (lf 1794139) (lf 139105067180253)) (node (node (lf 10182836931263069306884) (lf 1117002671837872200) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 8254873627) (lf 90169080578056) (lf 8254873627) (lf 8254873627)) (lf 1843297) (lf 141303956119745)) (node (node (lf 120958896808090) (lf 1035922481959714860) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819325103) (lf 108864268189756) (lf 12819325103) (lf 12819325103)) (lf 893035) (lf 3440955)) (node (node (lf 2751782921) (lf 1135039057962696732) (lf 2751782921) (lf 2751782921)) (lf 6376005711) (lf 1728691) (lf 3219847))) (node (node (node (lf 9740205152083657170950) (lf 1008913530458210348) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1532083) (lf 846775146571595802) (lf 1532083) (lf 1532083)) (lf 53332555767837) (lf 9445872513899808129212)) (node (node (lf 1253401) (lf 1026943873429831776) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 6936669403027247153164) (lf 33539064438813) (lf 33539064438813)) (lf 1859683) (lf 3227913)) (node (node (lf 2080612377) (lf 1035937875122503752) (lf 2080612377) (lf 2080612377)) (node (lf 17248559289) (lf 15972810832) (lf 17248559289) (lf 17248559289)) (lf 132507057823917) (lf 3178833)) (node (node (lf 1342130966160048162) (lf 7084387488397454164012) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 5839167571) (lf 16980549861) (lf 107215269789760)))) (node (node (node (node (lf 548871) (lf 878288799225069596) (lf 548871) (lf 548871)) (node (lf 103915460010125) (lf 1080987068756918336) (lf 103915460010125) (lf 103915460010125)) (lf 14430134471) (lf 1153058410315284664)) (node (node (lf 774704907479523460) (lf 1116999922052169780) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1564851) (lf 14764703795) (lf 1564851) (lf 1564851)) (lf 9298167940976811344028) (lf 2105473)) (node (node (lf 981886983952621714) (lf 1144050657881211000) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 8781650055176219508748) (lf 139100906021037) (lf 139100906021037)) (lf 1892455) (lf 3440927)) (node (node (lf 55528894341157) (lf 6862891440528599253016) (lf 55528894341157) (lf 55528894341157)) (lf 5436416071) (lf 132507192058031) (lf 3162463))) (node (node (node (lf 1089541) (lf 954870333990141982) (lf 1089541) (lf 1089541)) (node (lf 16174669997) (lf 1144046262183510118) (lf 16174669997) (lf 16174669997)) (lf 16711852233) (lf 70926889607277)) (node (node (lf 1204243) (lf 1026927930309902400) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 999907980940656710) (lf 12953526453) (lf 12953526453)) (lf 105785658228184424664121374) (lf 141304358969585)) (node (node (lf 6241361933) (lf 1143997877900525592) (lf 6241361933) (lf 6241361933)) (node (lf 4362592315) (lf 7305757420083579682852) (lf 4362592315) (lf 4362592315)) (lf 8121016393) (lf 3440943)) (node (node (lf 8412526040113556504708) (lf 6862999529118679597084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1695939) (lf 111830139851395718072385586) (lf 3285391))) (node (node (node (lf 10134560903) (lf 1035935127954047016) (lf 10134560903) (lf 10134560903)) (node (lf 16174817425) (lf 1112473779751305228) (lf 16174817425) (lf 16174817425)) (lf 8255135771) (lf 141304224719069)) (node (node (lf 5838675991) (lf 1008922877850550356) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 103363220307976) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 70925010329681) (lf 9482770506746634698944)) (node (node (lf 1302559) (lf 837768496401563700) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 129754989428796) (lf 17114325167) (lf 17114325167)) (lf 16846266603) (lf 3350935)) (node (node (lf 10920724715757726105608) (lf 1080987066475216926) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7449862223) (lf 8121131093) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 131954482970668) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094107701) (lf 1071955127940530202) (lf 4094107701) (lf 4094107701)) (lf 12839366271999406669852) (lf 70927023726687)) (node (node (lf 101165338640520) (lf 1117015865977405536) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311925) (lf 90169349013516) (lf 68723839311925) (lf 68723839311925)) (lf 15504007331) (lf 3195149)) (node (node (lf 4362313753) (lf 1117010364996714582) (lf 4362313753) (lf 4362313753)) (node (lf 811075) (lf 130856648556636) (lf 811075) (lf 811075)) (lf 139104127590573) (lf 3293521)) (node (node (lf 1417261) (lf 8486403088396713525292) (lf 1417261) (lf 1417261)) (lf 14295916691) (lf 16443547829) (lf 126456924602470)))) (node (node (node (node (lf 9518817198302440767492) (lf 900827138327379996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1062952877763625100) (lf 1080990367828721736) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9076798001593970114710) (lf 8523833403)) (node (node (lf 918828892453707908) (lf 900827140340645946) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2023615) (lf 16577708126) (lf 2023615) (lf 2023615)) (lf 1826911) (lf 70927023808609)) (node (node (lf 4093878299) (lf 774702708455473176) (lf 4093878299) (lf 4093878299)) (node (lf 106115557073053) (lf 8707601877799440515098) (lf 106115557073053) (lf 106115557073053)) (lf 7449927719) (lf 3326241)) (node (node (lf 125906229436579) (lf 7084324427007554584600) (lf 125906229436579) (lf 125906229436579)) (lf 13490512009) (lf 140203773452463) (lf 3342687))) (node (node (node (lf 106501) (lf 1135014319085289502) (lf 106501) (lf 106501)) (node (lf 12953444497) (lf 806229004821676040) (lf 12953444497) (lf 12953444497)) (lf 15101141145) (lf 70926889492541)) (node (node (lf 10403111059) (lf 1135014321366990912) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 1071977669606621276) (lf 16711688377) (lf 16711688377)) (lf 140202833862815) (lf 141304224751857)) (node (node (lf 6241624093) (lf 131951865495580) (lf 6241624093) (lf 6241624093)) (node (lf 4228341807) (lf 122056797306916) (lf 4228341807) (lf 4228341807)) (lf 8120999977) (lf 3424565)) (node (node (lf 6912598055) (lf 7084387479601361141788) (lf 6912598055) (lf 6912598055)) (lf 1925315) (lf 2007219) (lf 3359091))) (node (node (node (lf 1630343) (lf 1144021519011135528) (lf 1630343) (lf 1630343)) (node (lf 1080969475363537040) (lf 12013633548) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 14832853147) (lf 141304224522429)) (node (node (lf 10268893319) (lf 1117009268907638868) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 120955406614536) (lf 1548349) (lf 1548349)) (lf 6510321745) (lf 3227907)) (node (node (lf 10551960982613777399830) (lf 864793392700719162) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8657575999) (lf 120959567364166) (lf 8657575999) (lf 8657575999)) (lf 59930565189677) (lf 3162439)) (node (node (lf 11342749833) (lf 1080989266169593896) (lf 11342749833) (lf 11342749833)) (lf 16040845519) (lf 8389566517) (lf 83572547936280))) (node (node (node (lf 7379382255801213173892) (lf 900827139535339566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702859460773) (lf 11006828580) (lf 134702859460773) (lf 134702859460773)) (lf 139103322218715) (lf 141304358985951)) (node (node (lf 50031738740763) (lf 131956697751652) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661785629) (lf 7305757406889440149516) (lf 33538661785629) (lf 33538661785629)) (lf 6778806309) (lf 3326221)) (node (node (lf 1297089471254331416) (lf 1117015862554853472) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1630279) (lf 140752387571806) (lf 1630279) (lf 1630279)) (lf 8855504637150434525356) (lf 3490133)) (node (node (lf 4094009357) (lf 7084387492795500675124) (lf 4094009357) (lf 4094009357)) (lf 7852499029) (lf 1040503) (lf 878287699444989976)))) (node (node (node (node (lf 1597573) (lf 1035935127148740636) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 1080987070099095636) (lf 16040452263) (lf 16040452263)) (lf 15101255881) (lf 16980598971)) (node (node (lf 113260302041222) (lf 131954483085370) (lf 113260302041222) (lf 113260302041222)) (node (lf 9076653869361316282518) (lf 16577822828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332690001951) (lf 70926889590849)) (node (node (lf 6241361947) (lf 900803498022076440) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971869) (lf 10335420442) (lf 139100905971869) (lf 139100905971869)) (lf 1108016365720846534) (lf 3326245)) (node (node (lf 125906229469349) (lf 6346391615862070296604) (lf 125906229469349) (lf 125906229469349)) (lf 745539) (lf 9372026984762365821102) (lf 3195245))) (node (node (node (lf 11074084997) (lf 878300894658461736) (lf 11074084997) (lf 11074084997)) (node (lf 11611218065) (lf 16577003528) (lf 11611218065) (lf 11611218065)) (lf 1008923978503880856) (lf 114852675792889672658288700)) (node (node (lf 3557007385) (lf 1008916280780783688) (lf 3557007385) (lf 3557007385)) (node (lf 1531963) (lf 76974940848136) (lf 1531963) (lf 1531963)) (lf 9371954918371161194702) (lf 141304224686273)) (node (node (lf 121508719730843) (lf 837764098355052588) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575611) (lf 8117459195324550135844) (lf 12953575611) (lf 12953575611)) (lf 1621361843396739112) (lf 3359031)) (node (node (lf 11745419399) (lf 1080987066340999196) (lf 11745419399) (lf 11745419399)) (lf 14832738445) (lf 2056403) (lf 3408249))) (node (node (node (lf 22541666164743) (lf 878304193461829676) (lf 22541666164743) (lf 22541666164743)) (node (lf 483379) (lf 990890333708189708) (lf 483379) (lf 483379)) (lf 14698569883) (lf 139104127525053)) (node (node (lf 10671546503) (lf 1035945575126450262) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311931) (lf 140746616209416) (lf 68723839311931) (lf 68723839311931)) (lf 141302345490653) (lf 3547567)) (node (node (lf 14966579355) (lf 1116998270368809024) (lf 14966579355) (lf 14966579355)) (node (lf 12953575613) (lf 140750776959046) (lf 12953575613) (lf 12953575613)) (lf 13429788191944845590572) (lf 3195211)) (node (node (lf 3959791651) (lf 6862999537914772619308) (lf 3959791651) (lf 3959791651)) (lf 1513262256791076936) (lf 16980582645) (lf 107213927612460))) (node (node (node (lf 7379454317793767399556) (lf 878304193998700596) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1098979476296319140) (lf 1071960077420576828) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 139103322218701) (lf 140204578824415)) (node (node (lf 10404369013426366930962) (lf 131956831969382) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 95509714830349899919622172) (lf 120955675049996) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 7852564517) (lf 3277077)) (node (node (lf 1335331) (lf 131956831551590) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 999907975236288582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 3424599)) (node (node (lf 59926403915789) (lf 1080987067951611956) (lf 59926403915789) (lf 59926403915789)) (lf 134155184283858) (lf 2023655) (lf 900827138058944536))))) (node (node (node (node (node (lf 286725) (lf 131954482806808) (lf 286725) (lf 286725)) (node (lf 12684992653) (lf 1144046259230720058) (lf 12684992653) (lf 12684992653)) (lf 12618104422856248672278) (lf 17249018101)) (node (node (lf 1206988891270258692) (lf 1026927929504596020) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515687) (lf 1466448) (lf 1515687) (lf 1515687)) (lf 139103053652125) (lf 9445881521099733975230)) (node (node (lf 981871590655615122) (lf 138554572824700) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399665309) (lf 8191246158425383026700) (lf 103916399665309) (lf 103916399665309)) (lf 134155788370084) (lf 3277083)) (node (node (lf 29140078370853) (lf 139654084034686) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 9445732885811436437596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13503584176538181550126) (lf 3277149))) (node (node (node (lf 1597587) (lf 878300893987373086) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 1080990369707769956) (lf 16040583343) (lf 16040583343)) (lf 15101239497) (lf 16846119099)) (node (node (lf 1187981) (lf 954870336271843392) (lf 1187981) (lf 1187981)) (node (lf 4362543145) (lf 17181892736) (lf 4362543145) (lf 4362543145)) (lf 105785658228184424664186958) (lf 141304359002353)) (node (node (lf 499741) (lf 1035911486843437080) (lf 499741) (lf 499741)) (node (lf 9298023808194401632412) (lf 140747824168986) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8121016421) (lf 3260715)) (node (node (lf 8412526040113757855906) (lf 7084324429206577840156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1679555) (lf 17248952559) (lf 3211631))) (node (node (node (lf 4764803079) (lf 963877533915988008) (lf 4764803079) (lf 4764803079)) (node (lf 12953395345) (lf 1071955126732570632) (lf 12953395345) (lf 12953395345)) (lf 6376104027) (lf 139105067180221)) (node (node (lf 10182981046451145162756) (lf 1135017070347386952) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 94905178124558541550665754) (lf 7305649318299359805448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332690051153) (lf 9482770506747171700960)) (node (node (lf 990895282651873420) (lf 900815592649981998) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819325087) (lf 12617121852) (lf 12819325087) (lf 12819325087)) (lf 909419) (lf 3195197)) (node (node (lf 31338833158153) (lf 8264916051025648255006) (lf 31338833158153) (lf 31338833158153)) (lf 7449747535) (lf 9224480056518695862450) (lf 3375485))) (node (node (node (lf 9740205152083657170948) (lf 1026927928967725100) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466531) (lf 12013748250) (lf 1466531) (lf 1466531)) (lf 68725987057693) (lf 9335178535360133824700)) (node (node (lf 204809) (lf 1035951072684589152) (lf 204809) (lf 204809)) (node (lf 68723570860077) (lf 84671790792716) (lf 68723570860077) (lf 68723570860077)) (lf 15504023779) (lf 3260681)) (node (node (lf 4362330137) (lf 131954818285640) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231151800) (lf 17180917840) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104396091597) (lf 3211601)) (node (node (lf 1342130966965370924) (lf 9297996777246626889772) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 6107603027) (lf 16980549845) (lf 109960827043907)))) (node (node (node (node (lf 286739) (lf 774704902311346204) (lf 286739) (lf 286739)) (node (lf 130304812884133) (lf 1144046259633373248) (lf 130304812884133) (lf 130304812884133)) (lf 14967038151) (lf 2056315)) (node (node (lf 918820095555379332) (lf 1135014320561684532) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466535) (lf 14765416540) (lf 1466535) (lf 1466535)) (lf 9298167940976811278492) (lf 70927023841401)) (node (node (lf 1286173) (lf 1144052856904466556) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 9445804899425009385484) (lf 139100906021021) (lf 139100906021021)) (lf 7449927779) (lf 3178785)) (node (node (lf 88253503491431971867082756) (lf 1080949682676662296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 44535120453641) (lf 140203907735727) (lf 3211615))) (node (node (node (lf 872488965) (lf 963877533244899358) (lf 872488965) (lf 872488965)) (node (lf 12953444521) (lf 1144050660901109880) (lf 12953444521) (lf 12953444521)) (lf 14295834777) (lf 68727731888189)) (node (node (lf 188435) (lf 1035935129564659776) (lf 188435) (lf 188435)) (node (lf 12416622745) (lf 1112511167039520838) (lf 12416622745) (lf 12416622745)) (lf 105785658228184424395685918) (lf 141304358969569)) (node (node (lf 6241624093) (lf 774704907478728732) (lf 6241624093) (lf 6241624093)) (node (lf 4362592303) (lf 108862657576996) (lf 4362592303) (lf 4362592303)) (lf 8121016361) (lf 3457327)) (node (node (lf 8412526040113757855876) (lf 7084360458003596869660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1794255) (lf 2023669) (lf 3309935))) (node (node (node (lf 13355786375) (lf 131954482937896) (lf 13355786375) (lf 13355786375)) (node (lf 864786797510852752) (lf 806234502648332300) (lf 864786797510852752) (lf 864786797510852752)) (lf 14967087323) (lf 141304224719037)) (node (node (lf 5838725143) (lf 1026937276360065108) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150620029082) (lf 8117414143935113560072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6510338129) (lf 9482770504547611443392)) (node (node (lf 2080595991) (lf 864790094165835828) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 130854501072956) (lf 17114325151) (lf 17114325151)) (lf 16040943843) (lf 3375425)) (node (node (lf 11342766245) (lf 1144046257351671838) (lf 11342766245) (lf 11342766245)) (lf 14966972615) (lf 8121131061) (lf 3408255))) (node (node (node (lf 110512261177481) (lf 1116999921515298860) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094074917) (lf 1112519960179884058) (lf 4094074917) (lf 4094074917)) (lf 12839492374438441861148) (lf 115457138711704186634747966)) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 7305649320498383061004) (lf 35738221912093) (lf 35738221912093)) (lf 8634112179769926238370) (lf 3244301)) (node (node (lf 6510092317) (lf 1026943870007279712) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 140752253354076) (lf 1630403) (lf 1630403)) (lf 130307497500845) (lf 3342673)) (node (node (lf 4094009381) (lf 9298059827641410191404) (lf 4094009381) (lf 4094009381)) (lf 14698602707) (lf 16443416757) (lf 16107724944)))) (node (node (node (node (lf 1106053) (lf 954870333855924252) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1117024662405972040) (lf 1433647) (lf 1433647)) (lf 15101255893) (lf 17114833147)) (node (node (lf 10671497351) (lf 954870335869190202) (lf 10671497351) (lf 10671497351)) (node (lf 1368215) (lf 15838576691) (lf 1368215) (lf 1368215)) (lf 69825498701915) (lf 70927023808577)) (node (node (lf 6241361947) (lf 783709907710230552) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472861) (lf 103364428267546) (lf 139101174472861) (lf 139101174472861)) (lf 6912794663) (lf 3195173)) (node (node (lf 99517413531813) (lf 9297933715856727310360) (lf 99517413531813) (lf 99517413531813)) (lf 13490503816) (lf 9372026984762366017742) (lf 3514795))) (node (node (node (lf 2483134469) (lf 1144021518340046878) (lf 2483134469) (lf 2483134469)) (node (lf 16174817455) (lf 9127223304) (lf 16174817455) (lf 16174817455)) (lf 16711950489) (lf 70926889361469)) (node (node (lf 14161207443) (lf 1144021520621748288) (lf 14161207443) (lf 14161207443)) (node (lf 12416524441) (lf 1071978769118249054) (lf 12416524441) (lf 12416524441)) (lf 140202699612319) (lf 141304224751841)) (node (node (lf 51131384569869) (lf 1026907586123563038) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341883) (lf 129753378816036) (lf 8523341883) (lf 8523341883)) (lf 6778593321) (lf 3473717)) (node (node (lf 11745435815) (lf 8264979100320919928860) (lf 11745435815) (lf 11745435815)) (lf 1925339) (lf 2023651) (lf 3391859))) (node (node (node (lf 13355901063) (lf 810742495423397932) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475363504272) (lf 9396215820) (lf 1080969475363504272) (lf 1080969475363504272)) (lf 14967070931) (lf 139104664527069)) (node (node (lf 14429659287) (lf 1135023667417153620) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 122054918258696) (lf 35738222026805) (lf 35738222026805)) (lf 8657838173) (lf 3293443)) (node (node (lf 10671579287) (lf 900822189719748666) (lf 10671579287) (lf 10671579287)) (node (lf 8657575997) (lf 122059079008326) (lf 8657575997) (lf 8657575997)) (lf 68726792429613) (lf 3211591)) (node (node (lf 12416524425) (lf 1080990365681238056) (lf 12416524425) (lf 12416524425)) (lf 1827023) (lf 7852564565) (lf 85771571191836))) (node (node (node (lf 7379454313395251101828) (lf 131954482987054) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846777897163571364) (lf 16577232932) (lf 846777897163571364) (lf 846777897163571364)) (lf 139103053766869) (lf 141304358985919)) (node (node (lf 10404224882845128286226) (lf 1117018065000661092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570810925) (lf 8117414146134136815628) (lf 68723570810925) (lf 68723570810925)) (lf 59930162520101) (lf 3178773)) (node (node (lf 1297089473536049180) (lf 1035953268285292644) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 56630687899719) (lf 130857722298476) (lf 56630687899719) (lf 56630687899719)) (lf 9298240007368015970476) (lf 3539285)) (node (node (lf 7315365933) (lf 9297996781644673400884) (lf 7315365933) (lf 7315365933)) (lf 1531287651155091538) (lf 974935) (lf 878294296514854936)))) (node (node (node (node (lf 1204359) (lf 131954482839580) (lf 1204359) (lf 1204359)) (node (lf 1564847) (lf 1080987070233313366) (lf 1564847) (lf 1564847)) (lf 16711950551) (lf 17114816747)) (node (node (lf 113261375783046) (lf 1116999922454822970) (lf 113261375783046) (lf 113261375783046)) (node (lf 1515577) (lf 15972810803) (lf 1515577) (lf 1515577)) (lf 69825498701855) (lf 70926889394241)) (node (node (lf 33537051025421) (lf 954846693550620696) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905906333) (lf 120956614574106) (lf 139100905906333) (lf 139100905906333)) (lf 1108016365720846502) (lf 3457321)) (node (node (lf 125905424130181) (lf 1080956280014962716) (lf 125905424130181) (lf 125905424130181)) (lf 876611) (lf 9372026984762097385646) (lf 3260781))) (node (node (node (lf 11074117765) (lf 878304193193394216) (lf 11074117765) (lf 11074117765)) (node (lf 16174653609) (lf 891811141637423112) (lf 16174653609) (lf 16174653609)) (lf 1117015867253227672) (lf 141304224768237)) (node (node (lf 5704491033) (lf 1026930679290298440) (lf 5704491033) (lf 5704491033)) (node (lf 4094124059) (lf 84671522357256) (lf 4094124059) (lf 4094124059)) (lf 8265145767599913156766) (lf 141304224555201)) (node (node (lf 121508719730829) (lf 864785696119324716) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 8191246171619522560036) (lf 12953575599) (lf 12953575599)) (lf 1621361843262521384) (lf 3408183)) (node (node (lf 15503581351) (lf 9298167905236374257692) (lf 15503581351) (lf 15503581351)) (lf 15906480269) (lf 2056371) (lf 3424633))) (node (node (node (lf 9740061028098481635332) (lf 878307491996762156) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417827) (lf 1062947927746248716) (lf 417827) (lf 417827)) (lf 16846119067) (lf 9445872513900345131228)) (node (node (lf 14429708439) (lf 131955758227542) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504365) (lf 8191246156226359771144) (lf 33539064504365) (lf 33539064504365)) (lf 17248821471) (lf 3383707)) (node (node (lf 14966579351) (lf 1135012668878323776) (lf 14966579351) (lf 14966579351)) (node (lf 17248559295) (lf 14764703824) (lf 17248559295) (lf 17248559295)) (lf 139104127639781) (lf 3260747)) (node (node (lf 7181131821) (lf 7084360466799689891884) (lf 7181131821) (lf 7181131821)) (lf 184723389923400) (lf 16712114405) (lf 107214464483380))) (node (node (node (lf 1155085) (lf 878307492533633076) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 13288128563) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 139103322218653) (lf 140204578824383)) (node (node (lf 87421711769747) (lf 1117019164512288870) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557187765) (lf 122055186694156) (lf 106115557187765) (lf 106115557187765)) (lf 130307497681061) (lf 3293461)) (node (node (lf 303139) (lf 1117019161089736806) (lf 303139) (lf 303139)) (node (lf 118211393167559) (lf 8781650087062056714310) (lf 118211393167559) (lf 118211393167559)) (lf 69826438291503) (lf 3473751)) (node (node (lf 59927477723149) (lf 1080990366486544436) (lf 59927477723149) (lf 59927477723149)) (lf 1761367) (lf 2023639) (lf 954870333587488792))))) (node (node (node (node (node (lf 155655) (lf 1116999920173121560) (lf 155655) (lf 155655)) (node (lf 15906349229) (lf 8265042170506912530496) (lf 15906349229) (lf 15906349229)) (lf 12618104419007622332438) (lf 16712114361)) (node (node (lf 95118293082253) (lf 1035935128759353396) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515671) (lf 974928) (lf 1515671) (lf 1515671)) (lf 9298167940976811344076) (lf 9445881518900173848766)) (node (node (lf 981886983952629915) (lf 139654084452478) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021045) (lf 9445624755439914237964) (lf 139100906021045) (lf 139100906021045)) (lf 1099008066820260004) (lf 3293467)) (node (node (lf 55528357437477) (lf 6346382606463792283672) (lf 55528357437477) (lf 55528357437477)) (lf 8486466157489704943750) (lf 140203907735783) (lf 3293533))) (node (node (node (lf 1597603) (lf 878307491057238046) (lf 1597603) (lf 1597603)) (node (lf 12953444525) (lf 1117024664285020260) (lf 12953444525) (lf 12953444525)) (lf 16711950549) (lf 9372081034554964132026)) (node (node (lf 1187977) (lf 963877535526600768) (lf 1187977) (lf 1187977)) (node (lf 4362543129) (lf 108863664291910) (lf 4362543129) (lf 4362543129)) (lf 105784551419033653416149022) (lf 141304359002337)) (node (node (lf 761885) (lf 131951597060120) (lf 761885) (lf 761885)) (node (lf 9298010295745849426076) (lf 999883785980477466) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6913040457) (lf 3309867)) (node (node (lf 8412490009117514285188) (lf 8264916049926136627228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1794253) (lf 17248952557) (lf 3244399))) (node (node (node (lf 4765048839) (lf 1008913530189774888) (lf 4765048839) (lf 4765048839)) (node (lf 16174817449) (lf 1071931486091722760) (lf 16174817449) (lf 16174817449)) (lf 6241869851) (lf 139105067049149)) (node (node (lf 10182981059645553180690) (lf 1144024269602144328) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 138001394393243) (lf 8707601867903835865096) (lf 138001394393243) (lf 138001394393243)) (lf 70925010329693) (lf 9482770506747171700928)) (node (node (lf 990895282651873420) (lf 1035923581471342638) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 120958896275516) (lf 17114325179) (lf 17114325179)) (lf 16040960235) (lf 3277117)) (node (node (lf 2751766537) (lf 8264925058224903012382) (lf 2751766537) (lf 2751766537)) (lf 6375989319) (lf 2007157) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 1035935128222482476) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466515) (lf 16577151002) (lf 1466515) (lf 1466515)) (lf 68725718556701) (lf 9445872510601273245884)) (node (node (lf 10268893321) (lf 131956428505155) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977645) (lf 7305604284502109274124) (lf 35738221977645) (lf 35738221977645)) (lf 15772459235) (lf 3326217)) (node (node (lf 6509813785) (lf 1117002668415320136) (lf 6509813785) (lf 6509813785)) (node (lf 581699) (lf 122060555403356) (lf 581699) (lf 581699)) (lf 139104396091565) (lf 3244369)) (node (node (lf 1342130966965354530) (lf 9298023798844391161900) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 14430150867) (lf 16980549813) (lf 109964250185800)))) (node (node (node (node (lf 548883) (lf 878300893853155356) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 1080987069293789256) (lf 130303739076749) (lf 130303739076749)) (lf 14430036119) (lf 8523849851)) (node (node (lf 918828891648401540) (lf 1144021519816441908) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466519) (lf 16577691740) (lf 1466519) (lf 1466519)) (lf 9298154428528259072156) (lf 70927023841377)) (node (node (lf 237595) (lf 702645114417414168) (lf 237595) (lf 237595)) (node (lf 106115557138589) (lf 90170288537626) (lf 106115557138589) (lf 106115557138589)) (lf 6913024071) (lf 3211553)) (node (node (lf 88255274378863047984037892) (lf 6641602569237720039448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4899528713) (lf 140203773485287) (lf 3277151))) (node (node (node (lf 73733) (lf 1008913529518686238) (lf 73733) (lf 73733)) (node (lf 11745435793) (lf 1144052859924365436) (lf 11745435793) (lf 11745435793)) (lf 16711852185) (lf 70926889558125)) (node (node (lf 221203) (lf 131954483134528) (lf 221203) (lf 221203)) (node (lf 16711622837) (lf 1071965574978715718) (lf 16711622837) (lf 16711622837)) (lf 123710025195735) (lf 141304358969537)) (node (node (lf 4093878285) (lf 810733704497758236) (lf 4093878285) (lf 4093878285)) (node (lf 4362592287) (lf 11006509092) (lf 4362592287) (lf 4362592287)) (lf 6912811049) (lf 3522863)) (node (node (lf 3154452519) (lf 8264952078723155656732) (lf 3154452519) (lf 3154452519)) (lf 1925327) (lf 2056437) (lf 3342703))) (node (node (node (lf 1237127) (lf 1116999921246863400) (lf 1237127) (lf 1237127)) (node (lf 1080969475363537064) (lf 846775145632071692) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 14832853203) (lf 141304224653533)) (node (node (lf 10268893331) (lf 1035944475614822484) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486450842) (lf 108860778528776) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8657838175) (lf 9482761497348356702400)) (node (node (lf 4228112411) (lf 900818891184865332) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 140750105870396) (lf 1581121) (lf 1581121)) (lf 16846282987) (lf 3440961)) (node (node (lf 11342766217) (lf 1080973873006575656) (lf 11342766217) (lf 11342766217)) (lf 16040714439) (lf 8389566565) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 1135014320024813612) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593337380) (lf 11006271524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12839492372788973043740) (lf 115457138711704186634616894)) (node (node (lf 32437673631771) (lf 1144037463741677664) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311917) (lf 8117306059743079727116) (lf 68723839311917) (lf 68723839311917)) (lf 1876069) (lf 3260685)) (node (node (lf 6510092313) (lf 1035951069262037088) (lf 6510092313) (lf 6510092313)) (node (lf 1728707) (lf 129757271130206) (lf 1728707) (lf 1728707)) (lf 9298240007368016167116) (lf 3375445)) (node (node (lf 3020201997) (lf 1144046258291195948) (lf 3020201997) (lf 3020201997)) (lf 8043744303020015894674) (lf 9298276040562678857908) (lf 136352529252472)))) (node (node (node (node (lf 1204357) (lf 1008913529384468508) (lf 1204357) (lf 1204357)) (node (lf 1360147564766552102) (lf 1135039060915486792) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 14430150857) (lf 16980599019)) (node (node (lf 11745353873) (lf 1008913531397734458) (lf 11745353873) (lf 11745353873)) (node (lf 2023591) (lf 15839158380) (lf 2023591) (lf 2023591)) (lf 53332690034719) (lf 70927023611969)) (node (node (lf 1946378253) (lf 810731505474502680) (lf 1946378253) (lf 1946378253)) (node (lf 103915996946589) (lf 8117414153830718210074) (lf 103915996946589) (lf 103915996946589)) (lf 131407143526599) (lf 3227941)) (node (node (lf 125905692598437) (lf 1080987066072563736) (lf 125905692598437) (lf 125905692598437)) (lf 745551) (lf 9372026984762366017710) (lf 3309929))) (node (node (node (lf 303109) (lf 878296496611885096) (lf 303109) (lf 303109)) (node (lf 16174669969) (lf 12013600776) (lf 16174669969) (lf 16174669969)) (lf 16711753881) (lf 68726792364093)) (node (node (lf 14161240211) (lf 954873085252239432) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 1071986465699643500) (lf 16711622825) (lf 16711622825)) (lf 122609976598687) (lf 141304224751809)) (node (node (lf 103914386186381) (lf 900812294115098664) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 130852890460196) (lf 8523341871) (lf 8523341871)) (lf 8120770601) (lf 3506485)) (node (node (lf 15503532199) (lf 9297996768450533867548) (lf 15503532199) (lf 15503532199)) (lf 1053962173398220994) (lf 2023603) (lf 3539315))) (node (node (node (lf 13356032135) (lf 878300894926897196) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475229286544) (lf 16577036300) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 16846151899) (lf 139104664527037)) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 129751499767816) (lf 35738222026797) (lf 35738222026797)) (lf 8657838161) (lf 3318163)) (node (node (lf 122606218076311) (lf 1026926277821235264) (lf 122606218076311) (lf 122606218076311)) (node (lf 8657575993) (lf 129755660517446) (lf 8657575993) (lf 8657575993)) (lf 1639370194860933164) (lf 3227975)) (node (node (lf 828755251310133384) (lf 1117024660258488360) (lf 828755251310133384) (lf 828755251310133384)) (lf 1958095) (lf 7852564533) (lf 107212853870620))) (node (node (node (lf 7379454317793297612932) (lf 1116999921649516590) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424759972) (lf 12617932860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 139103322218709) (lf 141304358887647)) (node (node (lf 10404368998033204142098) (lf 1135032463510175844) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570745373) (lf 108861046964236) (lf 68723570745373) (lf 68723570745373)) (lf 7852630117) (lf 3195157)) (node (node (lf 1297089473536049176) (lf 1135032460087623780) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 98531217821735768226848834) (lf 140753327095916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9298226494919463764140) (lf 3359063)) (node (node (lf 7315234829) (lf 9298023803242437673012) (lf 7315234829) (lf 7315234829)) (lf 14832804051) (lf 2040055) (lf 878300893584719896)))) (node (node (node (node (lf 1335431) (lf 1116999920441557020) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 1117024664016584800) (lf 16040583343) (lf 16040583343)) (lf 16711868617) (lf 17114816731)) (node (node (lf 113261375897744) (lf 1135014320964337722) (lf 113261375897744) (lf 113261375897744)) (node (lf 4362543157) (lf 15973376110) (lf 4362543157) (lf 4362543157)) (lf 69825364451415) (lf 70926620958785)) (node (node (lf 51129237069837) (lf 963853892805378072) (lf 51129237069837) (lf 51129237069837)) (node (lf 7084401006900703232156) (lf 122056126218266) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1108012517094375590) (lf 3162411)) (node (node (lf 125906229502117) (lf 6420241642551826022428) (lf 125906229502117) (lf 125906229502117)) (lf 876635) (lf 9372022478413690945710) (lf 3309933))) (node (node (node (lf 1105927) (lf 878307491728326696) (lf 1105927) (lf 1105927)) (node (lf 12953428113) (lf 990890333439754248) (lf 12953428113) (lf 12953428113)) (lf 1117015867253129368) (lf 141304224768221)) (node (node (lf 5704687641) (lf 1035937878545055816) (lf 5704687641) (lf 5704687641)) (node (lf 8254890043) (lf 8707556831907562078216) (lf 8254890043) (lf 8254890043)) (lf 9371954918371161129118) (lf 141303956250849)) (node (node (lf 103364630364300) (lf 900814493138354220) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953575583) (lf 999889283538616356) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 3424567)) (node (node (lf 8486285992611741450374) (lf 1080990364875931676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695823) (lf 1859795) (lf 3449251))) (node (node (node (lf 9740205143286557491204) (lf 900827139401121836) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 417811) (lf 1071955127001006092) (lf 417811) (lf 417811)) (lf 1810525) (lf 9445872513900345131196)) (node (node (lf 14429642887) (lf 1135024766928781398) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 999873890375827464) (lf 33539064504349) (lf 33539064504349)) (lf 17248821469) (lf 3178761)) (node (node (lf 14966841503) (lf 1008916277358231624) (lf 14966841503) (lf 14966841503)) (node (lf 12953559225) (lf 14898937936) (lf 12953559225) (lf 12953559225)) (lf 139104396091621) (lf 3293515)) (node (node (lf 3959808035) (lf 8264952087519248678956) (lf 3959808035) (lf 3959808035)) (lf 184724396580942) (lf 16712114389) (lf 102264245608506))) (node (node (node (lf 147336437276676) (lf 900827139937992756) (lf 147336437276676) (lf 147336437276676)) (node (lf 93696104730989123072213014) (lf 13289021510) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139103053717709) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 1135033563021803622) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187757) (lf 129751768203276) (lf 106115557187757) (lf 106115557187757)) (lf 134706081079461) (lf 3162395)) (node (node (lf 11208532131) (lf 1135033559599251558) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 999920069864292432) (lf 127008023060679) (lf 127008023060679)) (lf 13503584176538450182222) (lf 3178845)) (node (node (lf 12684992677) (lf 9298023806540972556346) (lf 12684992677) (lf 12684992677)) (lf 52232641470535) (lf 2039929) (lf 1008913529116033048))))))
set_option maxRecDepth 524288 in
private def p21701 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eb263fc4ef18fb150c0fb8c0c98f719ac2c14c798442166263bc1f7010131d60fb808498e713e44b04c71805a31c2373c74b0dcd31c603d8c1f8eca2eb6375807e8e7b0e2c1ee407b871a0f7203cc079002a01ea13fc63708d906b60228c1e834b09fc2d58bad0e7900660d680190349088e0288223013931be0aa829a98db113c2e24c6b81d201c2388c7270e0d1c063e187008dcb1b943884c6188b2056c6304ae398d62b8c08a8af498d704440958b1698d31b84375c7c30dd5319e1b783b698cb2d1c3188b4e9727098c5c94c63915222d434988b098c3041462fc01d0135317630f868498b718dc2ac4061805a018262cc679044a166a574c129022604b4574495d8c6a257262bc4d508d90b3613182cc8dff1bfc06287c10de931561f385c48f6b1ed42d54c5381f600340f34c51803a042a627c4ef0aad1b963d586e48f371e6c3e187648def1b84032c7c30ded018e032800100c531361a6868498971bbc61881788df31ee437c47bf815e03ea3bdc7bf0ef50b2e13182ca98931bfc3e0870c988f0124051809c985f19dc6174c45809200e405180748e271d2c3894c438a9e15342e24c4188321b2261fc2150296028261ec0af018530ee01283b6987319dc2cd4c378c360b2a61ac3710b891d163e187449867131c23647478f561d1a379c74b0de51e7e1cb81110f3d30c63d587108f031f0c3c04c2f89ba12fa616c44d0cee136c25f4c2b8092028c04d4c2987220f82242c02d0909309e0168080890b0e642424c258bfa17e425d4c23851a170428e406180fe1ba437587c10f861bfc37080f7000e01825c2c4d7170911fe26b847e9843045c600447f89a6308423f83c3072e130c1d383a316da2dcc1dd8b03081a12f40a5815b17fe2c92610c47f0782135c5ad4c1f805a018260ac21503c919360fb808288ff193423f83c1078a0e5c26183a707462d6433b84bf0296056c58c84d316a60eec57b8bff82222ffc60847058f561c12326c64d182930762d2859a982b11fc1e284c3074e0e8c60a83bb160219dc20684ba982b11fc2068c1508fd193623f83c5072e130c60e46418c8219342e24c1d874e0e941d1840d097a12ec0a5867700a6056c3cb839315b22c8c016811100fe2ffe37487c10dfe30023cfc7990f3e1f043c886ff0de22ffa242c4850101306e2ac8c0b0f0d30661d28c1784ce0994014498d80fe12165d0855888ff0f041e183c516e22d5423f83a300a60884050447f87860f145b885a508fd1206091808288ff0e8c1e183c116aa306460b83c516e20ea42cc859b0a2e1464338867900a62a4454984c308fe0e941d183830816103c2e2829b0c9618141fc86cf0562110223fc3bb15fa2a4454984c3074e0e941c9837f15aa120424281611836192c23f85c5016e0fba242c0d102aa2c7c08880e5131912061d383a50902121460d80d101ae10f41f786050b89306e14d8bc70c121b3a60cc3c3078a08845b84c178786134c5b34c15878a130c1d383a3097619dc2698b6a9827005c1de8092982300cc091807e981f134c1f04c0d806602145d0855698171e443cf4c09875e0ed425e4bdd8bf20d1c5ee46858bf21a1213cc261055a09e2164c26305911d863b083a0980f0204602c3db18071bcc3a5876c85930d1416446e38f721b8a162c7c30f35096e12d82c4980302bc07b4bff80fe000c07b4bfd81ee2fee5d186e88f971e2c3e087628e671efc39947418f961d025fcc1b70a3d2fde06683e3080d2f6e2fb8bda97eb103425e4bf387ee17125f8c5e30abe19725f7c5f7056e2f6a39fc34b0b31182e2fb82b70c151ce62fb860a8e1709fc39f870a8db71b6c39c4bed8bf2185434047718f921dc25f5c123021e049c5744bdf84c20c4415585e704f11ec62fd8bde8e3b1ec438e474f8e9e1ef63df87bc97d3178c330427d84c209f25f3c6150cbd2f9613082ab04f12f8e2f1855f0a0216e432e4be184c209e23d9c5f70bc20abc30546dd8dba1ecc2d54bdf89ca147a5eec6210d091cee36e873b04fd2f6e2ed860a97b317ac13d4bd781c20a6a5cac26317292f5613185f90c42171213bc26104ed09ee130827a972b18845ca4bd383ee150c2ac47778f961dda5e8c6150d052f3e0bf81be8df71eac37d466788a6041213ac26104e9198e33385af0cc52f36131861b059d2f2e13182c88a1317ec0dc84eb0a39140e28185b10a112f262f48500978f0d8c1ae829a8f2f10341c146d78dae1e5a5e2c20f077a00f40474bc3842e09fc395873f8f7e1cfa1c2c36d07092f06100808e8e5b1ec43964bbf836e14825dec1bd09ca14725ddc09b013a01d403980dd06920ad45cb4baf871e2eba38fc7c10e3d2ee61558364976f1bbc3c2c7ab0f092ed601881c700c11c9e36b87269767151c1db47198f221c625d8c4550b891c863e187208e2f00d438b8080975f01140304bad8f921ed23a9c7c10ea52eae137827f0e621f2c39d4ba983a601d25d3c0e502e52e9638f87c10dd12e6e1a6861517352e8e3e086fe97431e7c3c886f08e2f063c37687b90e2d2e7e27c8556973b11842e8863a880b0f8c2024b9b8bf212cc353868497330f4c2ce4b978bf606dc14d4b95868e0b425c9c3470c420b325c8c3d701412e3e0c8819d0051148e0de8522971b149c50a4b8b836e147206ac41301aa11025c4c08702912e1e14f82d506b1) (ReplayFast.packedGroup 6 0x3072256c14b07fa12b25dbc11f088e03da235cbb708d5361e223846c892311141e1875a8917122c1d384909b0b01cc03a81b519e933fe01c8cfe9b0719ac2554d81827a08140484d7f8de61eba6bec447191535ee60183de9af3150c0f34d77806634fa1bcc04506f130de01c8c37188d35d61eb809c99ff0ef467f45798f66068a2b8c571075215e26b9c1bd0a39185e30b8619076d35c600a801f03552e8601a84f9174135be309825a9adb014c6b5c3d1013919b6307866c8d4b1a941a5858d177935a618d82789a97172c34a8d4b0be1359e1e183d90f9612926b2c5470ae9358e30a8684986711146194d61889a357e1e983b69abb00d40fd80809ab70f141ee4d59898a0f625ccc6771731355e0228bbb1a5201ea6aac2010125354e1a686889a5b137c6964d518a7e18a42ba4d4f827202425e0c03d178130261d78c0909760d343414d4d88a612226a5c74f06b1352626d8c8c9a8f00bc6624d4587ee0fe465d4d439a82300c6994d41805a34fe095807e9a7b1b9c1ed4d3b857634e62298108991b0f4c64640f18e421bac2a181f70eb6020c04080f1000a079a65cc5790ae6185c65c4d3797ee1d8a69ac6d90ec534c60f88d309a67134c1ed4d318a8613e42ab818f0e371c6c3d04d2f8062332c39e86e78dce1db2654c02d195134b632784869a57304437587650e7934a63ab87669963151c2d1822107ae088c65885729a4f0f5425e4ba18aae2e840404d25805a1cf4691cc030101331e01780450e7a331c3b34d21805e331a68fc3dd0eca1bac2404d0f8072028c04647618a8e166a0c7c17d031d0fae05283ea859b186c16647098a861d8438487291a1d32ce1e48cb29a3b320468dc15d0135346627285c49a1f343c07b4d17881e0e0a615cc2b0692311a68ac3d502be30aa689c54303c51e560848795020934461c987b987a201341c287b90705343e00681e29a1b0eec09c808c9a1718c426a84709a1311342068d07076e13a41c34d07881a14741c3415982b2199a682c0c5000e017a678c62319e1163e226840d09b20e1c2c784ba9a0702bc6724d0187aa056c6154cff81521c2e104808e8dcb1b940b941538e16054a3e4c0a50f9133f6022802f071e331467dc6df0ea62eea67cc05d04d207040d14cf789b2121a67ac0e901ce0a6a635c1cf18d533ce1e586d89903026c640809c99e30d0c1654cef8092029c5c64ced82ba057c14d4c8186923202675c03b0092029c5d44c95899232520acc159076e042431182ca99d3064c0144ce7838e018a672c151089203da671c4df090d33760918cdc9953048c6548cc499c315140f14cdf809e014414d4c6f82b231ba66ec02d195201146624cdb989205ca66cc54303ee079c5d2808299830db46604cd780ae0a6a66ac0af0189334e0e3805c99a30d141654ccf88120fba666c5410aad1e561a287949997071c5d74cc98dd63042663c6e3198b039402f4cc3877a083c01e80929983151c6424cbf8df61bba65ec3c90a220dda65dc54b197315242e24cb78346069c27f8be0996b31b42e2854b076d32ce2a2875a99631ec42cc4caf8046069a656c45b0b8932ae1dc856f18cf19543218c6d18ce1712654cc6900fd32662a382031931329e39386fc994b1ba40424ca3868e18843444ca189ca147264fc6a30cc12eee1e48bba993b0e8c1d78572993702145d281e29933168c2b94c978e0a0e8264ac44508d5324e379807e99231b4c38180f481c3103c0704c8f8bca19821f5c03d0402022a05cc3eb0171323633b84ba991702bc644c11b01ed036e06b80db0051321e2f483fa98e305f40f14c6189f214e2009c0130ec131662a1875a986f0e8c0464c2d83c61ca43b04c23888e03e25fec131006602125fbcba3088e2fdc07b4bf99746111c07d8bf7801e1b625e8c4470f7d2eee288837a971b00ec0e98070970f00b403f41178892045a3e4c221013d1f1e1e8805301411f0e31083470595073e0e781d505351f061e8805301351ee60248bba81ab17f406a41178066045a3dbc3c118e11cf61e0873c80f70f0403d479787ae3162337c5f517ed180e1e68796880717d420144058bea10122f8c5f10c05101e2fa84068be717cc337466d8be619b21bbc36706ed0dee1b3837a8f6b14945c6426f84b209ba1bcc36706f11e8e1958b868f2b098c61b475187aa31823a5c3d318591cbe3a8872e80271d2c00947298e961ca238dc74b0e351c263a587088eb71f0c3ad47158f861c523b9c7950ee51e463e487b48f171f243e347498f221d22369c7b90da51d5e3dc87568db31f0436c46d18f821b423afc7c10f451d763e0878a8b571edc2d543a18eba0e823adc75b07411d663af83a08db31d641d040138db2004a36ac6d500251b4e36980128da31b440094bbf8bf62fe25dec5f917a12e2e2fd8bbc8f5717ec5df438786da0e1a1c0c36d07011a062fc868085a3098c16842cf84c60b3a344c5f90d111a0e2fc868287df0dbc1f746878bf21a1a05cc2670171147e2fd851e8a4717ec291451b8bf6146a3d4c5fb171514762fd851c8a4317ec290438386da0e0a276c37109d9104e2fe841284470f5c11145b78b6e308a3c7c6b317dd160e2c184ab0f521eac3c74117822e02bc5fe8084990b0f3c1db4c6d88a231b25fac3cd17e9320e1d183ad09112f3e10c8bce9903086414d47ad8f22)) (q (ReplayFast.packedGroup 6 0x1e40748c808b0b014c3b585850f5a0e7c2bf4949881a36b24a1cdaf06ed25061c58b5686ef2d844a08aff12860ddc1ee4943878a0f045ba8b570c0308840528d6c86ef2d841bb894115fe25243008ad70eda1c4c3b587ad014a250c5bb85a5072a2dd46b683d10f82014c2a28215029616042858387081a2dbc2668ba69287250457f80a50c022d841bb89490eda1c4c4a18b4b09ae0d540ba814b0f820e52498c2bd0a8a2fe2300c93112822bfc01c80a912862d2c4a4837716c218045b483bb0272023c5e08b2103d62cd415e803704da1d143b287a507c2133426b8b6f16ee16941c98b7516ae0f142a285110b020f544ad4745815e0194380874501860be607a816505f118065b0894115fe25244a1894f1642303c3b687130eca134c01c80a9008e254404783a312b218045ba495992822bfc054803912862d84607876506ee253c5908951011e0e8c3b587ad078a15144ad89590b01256e10a8c4692b314444abc39316ad25465b080a9048208ac4a885a516ea15146b68d0116ae2dbc1b3849092a3117c5a58b770cc60d544ae493192822bfc054894906ee2d8449889e704560e8c623494f981e1d943808b4b015e111c6eb49439292250457f837716c2011c1028931027a04dc5b48b21181e134c05784470eca1db43808713191633940a58b6f014a1f041ea8b570c020d9c6598b749263250c01c8ad701ca0294048890f07762da421984d3126125264a08aff021a369c102812716d20eec4a3c0a50121250e052808a92832d8460889250dd60f143b28b7507c2169426b8b76926f2d5c5ba8935844235b23d7cd3507b10dde1bb80a516c22bfc49283c107862d5c6c58b6e86ef0ddc5b0804712be134c26b8b6916ee16945ba83c50f5e2bfc492c53b07b91ebe49b83bb1782360459a85031696071c4b0826d15ae14cc4a7807912ce1ca62f082788dcb08846ba437796c20ddc57f84c30b1314ec1f0437786ee2b5c0238c448a7b2bfc0f98b4a86ef16241d184c316c2011c29e893707c2071c3b28763166a1bac3a98377044216946b6809d16ae005400f83c11b8630442968aff12ce08042bc460184421f24126814b069e05d22c4cb61098614f4023893707c2071c3b28b350dd62f046088afe8a7b02941f08aff0a7733243b243778b521afc49b89670a6614b44b0896309ca2e2c6b6851a85730ae45ed4357805a37120d6c7ad03590cb60188cca835b15142bf407b8b021ca43d7406f89ca146a023c23d046209240e08b61008e2b5c0378aff00f635b45ab407b871a01ec37381ac80df01bc00a8d6b013a02645ab83a307aa052c072838d01222dbc031810d099a1b92037c08f0746027401f805316ae0e3403d804d9a421d9a023c2310492011c0268d6a808f074c2818b3516c2091c11e823104922a6454a8b5707160f044a1857b0b4a2ddc26b83e10ed61d8c36b8753008e142c2c4837b007e0272023c04712c624fc4b0818b0a4a253c3d98966808f070403780470a7614f428a832d0f6610c44a8818b12810cb64b9894912b624a420d832d06ae25ac0658bc2808f1804023852512da255c491869b0d2a05944bb8979173624d2023c37706f6251c4ac89250196011c4b4c32d1785250e5b08b5707162dd42d487ab0a22251c4ac896312860cb4037892502de0a9c4b784310d721ac4212897d12fe26044b482ef1a9533ee022838f19f62eba1cec6eb1aed0e6e1cd800f073a375c15e8ddb8e0e376639381e69baf0af409080fa9bab0eec09c89e69b6715146d94dd389fe13f42e24583813602740a582150b0537466bd8d768b0b0f443b587630f5a1d7425584a502960ff40508387042a142c2c24dcf898a37361e183de88ff0f7423f83e09b970f141e18b709b930f5c0298517070930ee1e283de8eb311741638c3a8743150c0fa82bd07421d64382872701f600346bc4dc7877a08440484c89888e322213fc12d0992111413f4dc5825202123cdc79b0aad36166238c2b1b09370e022837a9b830e640fd85569b7f04ac649c46d19261e22235c46b01092fee5fd807e8c070db43014dbd8ca215c26ddc35f03a2095a6dcc46b010534b62268405877234b2066c0cd0809335e15185f080ab015466b4db7806601fc6018d949a9b04e46a64db580d20ad40754db38cd615fa6d8c4d707c136be56b839116c136b622683cd097534f669e805e81ab035421c473b80861cea6d5c33f02c20a1c1b24c05980a01fa642c36d190936a613689889b4f04945a54d6580a60f441c14cd185620d9261dcc3b0211279e01c808c93cb04246688104929b0b5c4a649e38cb6196428049e188ee179432e49dd89660d3434349a5877604f404942ed85da0bcc17189f285d30ba416f89a105aa269216fc2e905b20b7c4ee49db84063592174c9a313b60ba44f140d381a6279c4f082d513c9034e06989e305c22772069c2db05d6276a067c0d3019e00a26d2c391146d36666c68d9915a1122e329848a9b471c143b44da18dd61d941ee4d9f8b4235926cec0d90051366e06b80289b330e3c5a84d8d87160e4456749d393a636324dfc52d137d365e3a087c49b2b0f041ee4d93876a0eb46c8c5fb0bf216526c7c4f914e1274e4e989d70a6a289a4e9c5370a62274a6c6c9cf142214cc50a444188260dfc2204d8b86da014c3014d898a820f1436c4c1d8cee) (q (ReplayFast.packedGroup 6 0x30a629c3970732314a74ec2bb1bd13a6e0ab829a9b7b081c6de4e999d0a166274bc3b5091d3a5610a8c70863f0aec18f4e938cb60ee42bb4e918682166a747c219043a33d2746c12916893a1610d8e849d170d8412b4e8984c209940d14e8787aa056c04d4e85843e0a6a730c2611cc132be0728cae9c1b33b45e7c053039a14645e74caf80c63834703466783fe04ec65786669d070af46bc800d01e93a061b0824e9cff116426e8bf4994b0344075413599e604d46524e7d8a223962702c1ff1c0929b65358a6d053539ee3d981a89cf307fc12749a184da268273bc5f90b2d1b362fb85f90d9925e61e786cf0d96182433c8055070625e41c24e7580aa180a739c6290d9d39c622e810a9cdf087c33c8596989b0af408e80fb194911461b68c850b3635842288c4c97e70fe45f94e6d80a60e0a62bc63118ad39ae229813b091939a66018b868f8b044460f471b89921f12225c44b0e35314622c8c509c1b07041348018834b0cac0d243c7878e3832672cc6f0f8d2fee0888bfb19c9399e1b8818100513996229810a99cb04446724e638bc6141a72cc3c51cb124961e289249cc30aac14d40f181e21d9272fc3c3124939760048d129cb70f2c7064e598a82160272bc3fd0296129a72acc590ea9063e0e3818e987b044c072826d1879394e2a083c90db1303e1a0868692ef1d94607464b8c7e192c4bb4e518eca0f82727c623059d393624384190d89392e28c83869c93044c15e8dfe87370db41cd4e4780a6391620683869c8715042ac4e418cf6189a1cdc39b1ac138fe1f181a49c7b0c5c0d44e3b888e362271cc433085a121a71bc7691a9538d613082650b66170428081a89c67034414d4e318a22284a717c54303e231c2716c023034538ae0af8e17844a1f1a62fc3d11c2d30061ea815b18be042a38dc10f1801156e2a1818f0e36156a00ec01d077604e43338095011938a606880b30ccd25f61dd897c891704ec26f848a9c4f111c4b78d890ec534de69b896e9c4b0eec711c13908a6123a37fc0e51a06043c05786fe9be3112464b8d02983709fc31b8c1a8743044c1d0420b841637c2083c453020d36160a587c68147012405180391b0938861aa817484a7087404f833f04a533a60d08ce8995f005c6574e1f84c209940d54931809224c268dc04f1a353876223811f08d931460ad8c511721386e1b683950fcd38661d383b50ae901460288c809c2f17ec2fe8053070d366e03380789a47081c32d85709a0f348c1ee47b9896612e421e4067814e35b410e87c107a2335c02481d50f72019c1c283830b6e03745cb47b983aa029c6b6821d04321f041e8836d19ae012460b87b91b360e1c2fd85091a0d38561038ba699c305f46704cb5877232d2709c12b192938461dc856f076a121a6f5c3a31bd5383e1e283d89873169c1ea82210a8e30e2706c4490db135c600c8d711c170924704c231013933ce222854519e5381e0728d47000e030a702c1d11be1380e67780e91c030f5402480a71a3937fe224815101f137f6133826302112e162668b849bf7026c0aa8c80995b132c1ed445d88ba32b26e6c4cd1b9937e61c486029b9f1d946e74d7b899a0f0c6bd4be18bce2f826fbc10d098637d66bd807e9be7006c01381a29be309c400c4def87460ebc2bb4ded89ae16226d9c3f7091d366e2fe80dd0535360619080ff065135be3288d6298f70f2c63d4d5799a2095a683c049039e019c6cd4ba18bc61412498c0a701390486090893085db0f2c6d942df85da0b7a2f9c3911aad17360fd8ba08b1f0f34683439b879a163a008c01107350a8e15185cc86630cc42f94c37814630da667c3bb1b010cd619a8d6e97a3115466747c987ae1f2208dc11b17a125fe1dd897e9ad3179c6b44deb875e15d26f4c54503cd2e9e1dc8ba69bcf2f8400c4de58cb63772253c445094d1f2e3e584aa9b07131c6c14c8b8bd6140239fc73f0b291ea601d8c8a89cb13943d44cc58da21b7c6624de381ca030a6f0c25d04b200d40c64dc387820e346e14ddf8772196c6ee816119ef113467b4ddd88a604ec24747898f121bcc6bb4ba980762ea26d1cd4b1b46340a6ebc3cd076d37161d6809a9b5f31643b24dad88e60eda6acc3c31ab11f16222846c8c771b743e2863a986b0dbc61a4159802e006c0ac4d03821e340a6d3c0a50dc935d60728cd5821e33526a6c0311a9934960fb8d249ad70d9c22283c70db135360e38d309a9713341f04d3583de347a690c3bb1a9934062228cf299af012405386e48b3b0f341e9851a8b2f16741d7859695d314041dc83fa95c72ba457145cd8b9a09ba665c5cd19ad322e0e981a698870d2c34345f38d22079630785f283c30d0c2cd40fb8e3e2e8c0f281e1073e003407d49db8b46276a5fcc2af17c109de15785e104ed076e2d386510ae9004e0ed81dd00252e9e32d857493cf1774305453b8a760f7a4bfc13d12d925f609c8092929f192c4a746598cb2171239dc0410e7525e62078519053525b601e896c92ef171462183711ac125ce1c883dc92df134c1ef496d8416024a4b5c38d1a8d259e3b689638e2625760938ba692b70d3c1944959989235f24a8c6e707c1253e31f85c492870f4402987c10706052c1fe84a692830ab413a437787260e12023c37716c225041bb8389008e2a5c54d83d100a60e0c2078943014e) (ReplayFast.packedGroup 6 0x2a14288803302463204033848118ea07cc5b08b45085a3a2c5ae8b65088a32cc75e406780721514675851107920d9c1c486f10dd21eb43a98ead0db100e601c806719ae2a82033c03918be2a041e48a7500ce295c67f8a9b03e2038c54983d512620854288807a81c72a2467f8a9b18be2a041e484cd0716073a033c03914ea0124053803500ce2a4c1ea8e871262299c10a811103de3aa2033c03918be2a0453a85f90b6a16b42fd80a70a0a14444ba898112f613e433580470b4e2a9201cccd700ce2a7c03380e3067e029c66b8b5916020f446b68039185608646ab433f867e038c0338049014e335c59b8b590f8235b40a58215182207bc37886e90dd61c9c5d1875d0eca31c41cc839f18422c8c7438b71099a352c1c48942867f019c176ccd716c508c63798792839f07c42a184f90f360f62071ccd700ce2cdc1188b0116c6335c0be8cff16ea07c401c83670092029c1e082ed16e20f5468d8e871a2a24c404d81cf164608540a58071015e043c3848e2f01c6111c3918b6b0df2333c7608b4c85db0f042a183671be22c8c6ea8b6b088a35ac616877f042a09fc61b8137169908c666b8067166e2d8c02480a719ae304437886e90dd61c9c5d1876504622dc41ea8e871262026c5918215029630840f7839f18e108c61c58d4a80cf019c1308049014e29c41188a530072305c60c83ab011e311c102822b14ee09b44444231950a34a454883d51262304410a8ea68023111c00883a0843b0d9c6a58e530ec507566bd807e81331d946e640798f8a3732033c07900ce33fc59a807900ce00e402480a70a8234445978b2d078a0e2c1b3809918d62cca04ccd4b1be21d9458784911baa2cc203cc067007233fc05380791a222d5c2a284f9007201240538b5103e200dc2ab8d31181607043b58c4500e20e240748d4b1c022d5203cc37300ce00e467f8049014e335c288807916c2011c1c58099013a0e8c1ea808f16de07ac10284cd06ee2d2c136821d00e207543d5827513f90876219894113f502662888373014e335c10c852112f501e6033851106e633fc28180390092029c66b84f900f230dc04e809907460eac1ea808f046201c410e82910a4225d2118c7ab047a289210ec0e702c203f4014850912e901e602480a719ae086410e852119ea2894118807080cf019c5758067014e01e41768d6d15ed0bb603380790432087467a833f15ed01e6033837315f2127c3af82ed00ce2be41c585110792012405382150432087467a8aff0a8a07b42c08af10f4a1e9c3d687010eae1dac5dd80071b9a2bf41ea8d1b1d0e026c0e78ae5029601e4644841715f5019e176875f092a27ac59783c5014e2cd45968c1100ce1bac75d8e8b0eca2ce45d2c4d707bd27ae6958b2f092b07bc176437780ea1eac509823d13d50bb602480a719ae3adc1768aeb165e0f1468f8d07165a0e241e88d6d070a366c10c821d1c510bb602480a705da0f1424a83d11ada35fc2858376892b0bb41e2849515ee14446bf849f814e012404e83d515fa2bdc288838b06ce0f146e687650ed61d8c3d68753197a1514659849f0afd12561768049014e125404e83d51a3e34a45aa4495842a347c75c8ba518210bb675b80a715f2048c1768d6d042a3aa2176caf90ebe2d8475b8b511b2a029c024809d07aa2d7c1d683a3024614441e483670a8a021437886e90f5a1b64679857f05da127c5ae8669092a2d9426f85a70c9e393450e4d9596a214441e48d7f842a01ee2a2807b19c134a66bd8c109a3f0e2c1e28d07000236546948bba999b0f1468f475f8ebe1e860f881f715d51d7e3af81d500ce38043d086588ebf3adc0538659078a1d7c6b68219043a33345758d0707123a82666c54109f233343cc871f1d291d7e32c87a107aa24c410a8d7f09f233343cc871f0ebe39f475c47a1878a3adc3d08ccd09f22bac596838b1a0d1e863d08c0b0de61dac6e68ec598222bf26bfceb70a822bac5968123079214440428d7f0b013b0e42b818910c9196657c8b2f09f2048c32c4ec1806e049413680c29d2b029c74a8d6c9d7f05f46f44ebd8f4a0bb26edc44902320af40be854503da376c3df4ebb83e607bc5944eb999c22cb275bc033006e2baa75ac3a3188e30ac759c21919e931ae1ea8d1b1a2a31aa758c1f51d0531ae6358e009c730f5468d4d5780920db462f833f182e33d2525ca4b14920a6a5d0c371074a0ecc2ba8ba10ae52bce0f68af299071c043c684aa885b33ac677842d0866080c0e983b9014e0eb46418e39080a196c6b480190abe09546ab4d818f5a1d4c756433f814e0e4c6cd42558092029c10e8099067e095255cc3291b02050255bcab715720a6a6eec5fd0879371632d83b91bba109473544178092029c1ea809b1a363a2c66b83b9089a371426c8ddf00e2105c00d84bb076e152c3414dc58cb60ee402480e7085a38e46ef8dc49d17081c7454eaf89be193c3654ead8afe127c65e4eab824636da714c5fb1c513a2e2d38e8a9cd7196c735465983f61962753c1ef1d4d3aa60428ea7974a3382714c5b719e92e160918c7c8cb3150460646478c8e19625bfc13b1c5128562698b84939f13545bf40f9942a284c29689ce81eb03d407c800d073e079a17dc35505f53a961fb83ee97eb11345fa4ea383a2073414d4ea199ea01e274fc26d1c0d016e0c6800700b6)))) (q (q (ReplayFast.packedGroup 6 0x1c3c3b28d4b12ba054452481230f4a0394531817913120b544c541d5851a0a2c140828f0dd61c046088d031495040e26683c300720a0414781d50836040c6ac87650ece1db4375878100ca1b8c38980eb18221e643d38127005e03946a3895d1c0e1c6c0bc804502960bac3148a590452293a3d3c79900ca02943d382f9077a08245e2802b0122043409b8a711d3e29da3d3c445152e03943e98c588f3300e451b479384420f5c2a385a30b31040e01c8103146e129e0528389099a0f0c1c68a7f088a250c3e087930296258a081c0390f3200e41c481d5099a0f0c131826702561e940a481031bfa052c1d884a718221bbc618895d0efd129e13282671aca014c1fe8029094e00ac5d6878c8f4b04ac01c8389099a0f0c1c88c110dd21bbc3ae87850e3618a43bf8d651cae08a23bfc38b147908a613182610f821f1c11482330641075601c826304ce114c3a3810b021a04e40a5877f0f36043401981d48f3700e43ccc39114611dfe26683c30ee228c40728173186238da3b8c0331809106e01c877f1cbe296c0528799147e13342498281051e098407280eb1242245c270868b084a10c420d891d1252247c2ec83e319961eec3b883f48f3328fc140828f01d6039448d477f80720e4451f404d87820e34022804d1a651d3622c8c008e8f114c6fe413583e604d239dc1151a6d1b6609481111629196602983d118be07340e8865880cf04b4033465999da0e82329c14b046f1f0411b87c68aff32a402e853518f91286274851c86b317ac2e241fd879200e40fe835915762b3c60880530dd61d946e68d5b1bf22b521acc1fd07920d6457b8421872224921acc1fd078a194c2a083c50722356c3b287670dc6351c005875b08861db4389876b0f5a014c1e88359081a0e1c2858e590afe085433487c70976052c26184d912ba2bea1acc541078a0e446ad87650ece1b8c6a3800b0eb6039403181c90eda1c4c3b587ad14a2295457e84cd06b2142c2968385070e107c210841b13310d6626680e5078a150472c857f066e1284335873b02e605dc3a6812506b1194e60886eb0b031d944b94497824e2bea0fec3c916a2196401c8ad103fa2be2245c26912b507f602983d10a8200b4245812300fe1bc437486ed0f5a1d7437186f916ba07f424b83891cda0e141fe840d0a162d7c1e584c9094e30fc2c0448b8a82304437886e90dda1eb45d186e30df207f424b83890915125e0ff8123005a31fc657448b80a60f4473683850c06142c5af83cb1a0615fc58d86690cd62d94329848b06c2137c62041fd824600b40298541168a07f4606898d092e2d140fe8746892f30443778c310dda1be437186e90246039401683890a6a180c02e8b5f000e002c1e580c30db20bac0b8849702f11c2e205870a8e8f2d1457c802d1d1a0d5c3a380e519521bb437782150012001c37c8c310f8e3364061875782960b540b8474786ae1bc43938e5d19511c263d5806f0a12069a24ac1ed18e10f660888b1c87930f6438484950eae17cc3a3838b07911d7e24887651ab10f2605283c906ce0dcc01c839515ae15141de8209011e00543af8ad309a6383c3b284910eb62b542238e8715791d7e6678acb03da24fa3abc709071600e424a80a50e120f643ab83730aa20e542818c728eaf17cc3a3c03915851c8e2a582d087b312540528bc107760e9c1d183eb178a1c2401c838b0be62b5c1e483670e462b4c26983d90e8e1d8a391c54515a604dc565863703ea1c8c721815b18021e6404f82bb0e3e30523a3cad31c762af2391cad318362b52385c0b71d49125624a8709807233f456846f382b60282240c7271a25017e016805f18d212022dac3d51a3916b622c815b1a4d105e2d38416893f169c2384495807234ac2f98aba88e3137c32783b91c2235142b7442d877239aa20bc64f0ae10e86050822f01350e4e0a88d030892320a1bbc4d31ba10bee1ab8c691a8d0be61de870a82b307b40ac42ed8e461c9437c87050e8e0be4760425592722504489421d925e25044874159857a3afa074c447022a315a073c031038e33ea053c63305f501ee1dd8d0d08a604e40ac40678c6e11c2024c5e704f900e666b80491542019c024803919de029c66b8a9f00f60ddc580407b8092335c54f803919d60e2466487651a96380c5b8406785da01260338c5f007233ac1c48a8100922a6c67f8a571d562a22024c0670a8a317c54083c906ce00e467583890092029c544807b14ae2f041dd8a8f09a60f643b28763092238ec5498e8714cd01ee0fb8ccc80cf019c01c8ceb014e039c03d821d178a255a03dc0e7007200ec0e9806701d233bc053807b178a080402382551d66094203dc373007200ec0e9806701d201ec6778e8f093d039e01c803b03a6019c07480e719de029c10e83779d6a2f0210ec03919d60e4c57b40e99d12080452940e780f615041e28067007233ac1c48cef0092029c70180e901ce32041d18bc115fa144410e8dcd0ed636043b140e383ea306a03dc0670072074c01d80e3007233bc02480a701d2039c57c8c8107462f02033c06700fa00e4675838903a600ec071807b1ab61d943758e031d890cfe65d8e9280f7019c01c8ceb0712397a033c067007233ac1c98b5080cf019c03d40e39d12080c71a407b80722a147018b5e80cf0d9c01c81d319de012405380e901ce) (q (ReplayFast.packedGroup 6 0xe16382816080af015c28c838494b3150c0fa8c5a949f151c2d18e14949b13a428f44d19c0a33b2129c4d107c1013e04e804f04a2094c751447b88f636b2525c2b30e7129261a48e328ba7174c175826e948b0c5c5c44a418bc22fe251fc0ff05910abe2f082af04f5037e06f8d9c861b033c4e242cd861a0b32516c61d17da15d2515c3911ab527662bd868b0cd62fb450c8a2b0a5614bc516860b13b10f1e1e3856e947b2fac4994a33888a1314649491781ca09b448b4a3180262a9a4e1c52b11e927060918afe937726ec4e189c09453189c61a4a2793aa2e9a4cec9c1133a14dc4dc43d987b22bea512c3410d09284630f8bb093fb2d9c0988afc93d72da427c8b30892f0f341ca4051852e014219cc123092d079624e833903c9206640c8028937b204c01449b5936a27ac4de49f588a6121a4d8c4cd16b91ed63da89b0822727d40968113163927d65a38115162912fe1d183a7097d27ce0f98c4c83770cf40dd8e6093d70b944d349d780ae0f3c72549c38d32270a4eac3a91d2d1b162fb85f90d8918d631a8c65169518d631a863316d126be15e81f3134503e64d780f90a5614dc4ea49bf938226fc4ce49cd8bf20d0473049c986da147a4d7c0f9145214bc4eb47b58f6a26bc50949c7855a03aa4d6c9ad12052716156803901d526de0a48e65027d26ce0fa8af093632844512852b144d26be2988a28935b14cc426446588ce1194465474d8aea14022a7c54f076d027e3a68cf1013d250e222894293570e743b249998c6230ca4c6cd410256312a4c5cb4516862bc4692898980722b2a4c0c7650dd600cc63b461d8c3a1a024bdc3c512dd25de1eb8bb292eb1c043908e828e230af4724817d0e2235e24b1cb29057a2c3a0c7c031031d256e2698c2881e33624078477182621dc23d2c0450f490e3e1c78cdc844b08945c84957829635f2498c5e907f616fc5e442f78c2218e46cb825a85e71a8c5f642e385c60b7417a82f3136d0b8e17189ab05ee27d2171c2e505c626c2494c2f505ca27ca493c2d705de0b9c4fa47c582a21f1237fc02f0dfd24960ff8dba81fb13f407e470b88b61c2a490c5a71b79007600a801c8b070f2c2c1491b879a34222c2c3cb0b091d160928744922b00bc68249118ce216522e0c45902b617023e9c0a517811f1668184cd021e039466d418187a6307207ec1810a2e03f23d5c6eb12ed1e9e372805319611e961e0838d1a79083e1078572882b10546b2479b9c7a069a1a5c58d06961a0a3ccc35502f11d4622c836d1bad192e09b875089b7136c2268c8d0cee10243258e4c8eff115422b83b507a619dc2d08d9f0ae616543248d1889d719446cf42e9805a02120dcc1b909d6147a16fc2e905be1dfc4d582d713591dfe17382dd136513b64d782dd05e626d207ec54909d902e606b80fd01711c1604e8349013519361dc864f1b3d17361c683c11a8517061e98c2e8b1300f46aa439980262a120fdc03503f617341cc8d068837014c1e88384878f080c28242658a8e0ee46b0405b8012016a114c391176907760878a6483ab07dc01683911a0d040e13182671cc903ce1c68cc681e31d8c61d407981d610f2009c01300f200e407880f3146e294c66e8a7e81e728dc1c68a7e81e300e46d280f114a62a34269858881e300e402980f31522113451b8a5301e2304409180e50ee21bbc1e28c31153e05cc1108d8481e700e46d240f18b820a3426184d715461034646858e802701e401c828f050203ac05280130dca00fc1108d6d04c62a443a68a3704c600bc07287d3123224545328a7f015e0e340ef8cc48027029413180130e9a2a42009c5c1051a0a2c14780130296058407880530b1d03c607883c914fd03c6114828d05160a041478a6d155e0e341148aaf008a029401c8281051e098c07580e51a8e246437082bd0e0229ec6be8ccf03a9004e0528039051a0a2c140828f04c61f04114801314da2abc55a836707820e3402283d50136005417c8ab70a8603ac07880e51a8e246437080f30eb5004e05287c1078a0f245558a6907aa026c04f803f0f8208a401c8281051e098c07580f1005e039405789270fa6246411580f30026244a03cc28b051e124c081816100f202943e487c101e2054453583c914d1075655983c9155103c63e0822900720a0414780eb01ca244203cc1d505160a3c2498161099a0f0c01c826504ce106c3828a3101e208a403c836d00a600ac01440f1822211240a884cd078600e411083d70f8e28f41b380f1078e166c33484ab0f1a1bac380875b010607746ff43c786ce14fc2a383c714821ba432640f18b460f7c0788a408e0b11240a884cd0786124c2de828b094e296c3cd870514b20d9c1e48a5f04420f5c3bf86850f32168c1f08daf14b91e661b3859b0b2e151c2858a5d1caa370a3bfc26309be27244e382bd03b2293c4e2820703fe29746a68a4c8e0b124c2de828b0f8208dc3e3822104661a2452f81fd14ba1c147578a608e0b19ac4e644a7822235ec5c3441b80722924519812307221dc203cc079146100460fa8010845300e452283c914790756222828b051e124c0b0803903aa28cc0a88d0317fe1c145188769014a352c3e0877e83ab0a3c145849302c2075405284a70f8235643b287670e021b8c6a38d03008a29a20eac039051e0a04075845f099a098c130814103aa) (ReplayFast.packedGroup 6 0xac31485b7073a048c5468a65088e324a098c079033a00f400d801509fa15742b4855f026206f41df828f05020a345ed80f90b3a1ec41db84af07050a3e22d86450abe067409881bd051e005c6e9847301f2109c5e8445b8abe00f40ce8079026206f41df828f0076006c00b84fd0ad2178c33085bd0c2e186c1e684b11ce23664571814713710efe32886b5077d10e60868ae308b61e521dfc149133a0df60928bac837b06f401e837d15f10e7601e8a5286fb06f409884c300f200ac314822596ba08945af42b994121ec42ca41bd826201e4270855f0ad6067409880130d7a1ad407c824f09fa35cc0de837d0f610a262378b72844b11146df4131857200ec0098131044a0efc01e802b0c5211d415c801302620df411283bf00f2068401d803d005615a42b5855f07220a2457e8af7088a13141e18d5906ce1e944fc876501761d6a144c39105121314507428993fa0a22147c5fb051d0df62ae85690abe32146c9839c844b08942ae855f08e60df2098c2b9077e00f401580150abe18a421c847b160217340988b591466180c5b8447b872217cc6ad8a0f0eca13143758d7715fa180c57b4439877e0ae401d803d0056005431484391b32180c23acabb15aa11be0988a3288730ae41df803b007a2b646ad89ab15750efe15c8079007600542af83bf0872180c5698391141e26c45b344399b1a01bc5a98a1307db14445b543bf8572004c11284fd0aba157c1df85fb073a147c1eb8a0887cf048c5c343bf87ae16521cec55d0ad2281c64286191ba50ae615c807916b90df61e98594857301e400d855d0ad2178c15c83fb07d20edc1be83d516bd0df61be82b9007a157c22283f10c52283c2638b650ca22d140998af90f1211ba1bec5e300f20ae41fd83e7007635946cc42b980f200ec0ce803d005600542f1855f150a2a2457c813106fa0ae46cc860316be0efc6e9863d07390efe00a801708160fbc1d68382873b111457c862916ca131c649437d86fa2ce40a4899c86fb194418a8a4b13390ae601d8ad1007a2be45448a85003615742b4837d168a19443228dd3073a10ec15c843886fb00ec5688a89150a01e40d0803d0036005c2ae85690ad627a41be8dd30c7a13545b2437d85a62be41ce83ef08b6051c1be439d87fa0fb420583b716a20efc1bc839d0ea911ce2fd801b09fa15742b4859d076e185c22ac4551ba5040e239847d0f2901e603c801b0aba15a408183b708f60e6423a84fd0bc6199463682998bee10e2081c55f00f2190c0ce84fd07ae0f44037839902062fcc147c5f701f1040e1eb83d100de157c03c803b1b320f541d686430c9e067401e80170ad2178c07c85f71ba60fbc20e8489141e0434081828f160e38c4586428f851e2c147188b0a851f27642658b08820700ec2f1828902062b6c5ad87b716c90a265af8ad50f6e2d52081c9d909962d8a03cc1a1007600f400d801709fa15742b4856b0bc6040c14782f3076e11ec3328c6d08ea0a64144807886fb2f3416f42f387a20e52147c64309fa178c2fb842b1ba631b420f83ee827f048c52b41038c9e196c1408bdb02060a2c140826306ca04fc28e41038502170c147810308a61d1c1db848308fa03ac21e84b706fa104a112c1a1007615742b4856b05e60e24112828b092e16dc32784530b222ef22dbc03b007a00ac3148a3714a62a340988d3f19ba1bbc53f87850ea21c6c548449784c600f424b86510c9e1aa40a3851d85be29da24bc28b0c2a00ec01e801b005618a43428bbd04ca16442218aa314a62a3409184d51925089617986150bf2068401d819d007a006c015801509fa15742b4856b0bc6157c6e984970a3a1644221845b0b6e31741a682248b6f18a4328864f0d52051c5718b9305be2d245a38af10992324a2c8cc850729147630a85f9007a005c2db8bed1aa61a2465186510c9e39c428e814715c626fa24bc5f91422125c1db42f3873215a42c886150bf2067427e855d0bc6157c1798dd28b23185427e855d0ad2178c2c8867f0cee0e6438245918aba15a40ce84fd0bc6157c2c880f90b6f1a8c5ed8283177916462fc801b0b6e167450883b685e718542c882f317da1a2428e80f88b2300f400d8a071802194432786a301f216441db845b028e2b8c4ce4c018c2a1c1414882830a3e2f6c07c4a07802a0f3c1c183ed19811c166b1801b0bf21a0c5088d5e8ccb17f430c87048a4339e4503866489d3147c29084e90cfe0f4c2cd4bbb8a0a080c280451d852219e428e4a49856a29225d9c6150bb61a8c32f48798bba140243bc8790d3621da5d6c123024e2bd259cc6b714952ade39b877307e90b3607f834505992ad61848a3e8147028c0a04ab393ce15c2557cda101052aae02a83869553337c0504aa7818202f43fb4a178246285a552c127021e2c7250bc10f15c91ef63de8cca941316540de859a9403282450b82db14012a6e0dc851f06e200a224fc64f0772169c101849f0aea386427f8cbb07ee101253dc5051bdd29260da8a48867f083419f4a21943e288434d8a0a94db161c3644a278cb6289a535c45b1ba529a60f8886494cf29742ba4a638c7a192461a4a618a2222b252fc5331161297632286571869268e1c88ce69337266c16489a2940f080c2d3824e93d327a44fc82e7140d1d6e3c0875b1aa211b252dcb150f8a2d22382c3ed1ba5))) (q (ReplayFast.packedGroup 6 0x15bc106828a8c0f242c34889088be71a6445445d38d361a7447545cd8b0e146a1dfc37106da0efc45645c38a6a14dc47a45b786e20db44788bbf1091125e24b89028b6714a4426459d8bf2185461a459191621494455455d853e174a237c46f138622f2237c52708dd14be4428521919a02fc40043c78a5a14bc461435b88c2205a140c36d00da0e5211cc36d15021444550423580420eac11c8e0b0aba08e4140855f0ac60db41b883c70a360d6c1138521046a13b428e85670a5a1642276c4ed10a1164648482ef11610fa61f487d8846b00841d5824b046a02722b3c36d168614445a6455d84720a042af856306da0dc41e3851b0aba089c4f38247095d157647f8227003600841b6884b0a4223f425785370d32092c45f88e5072a10cc038452186e2009c00d857905171774282428184720db41b883c70a36089c14088f10516090411e8567115a212c25788ff0a6a1a7445f843111c90a2e00d835b06da0dc41e3851b04720a0414582f900420eac704886711e2009c00d884b034e061c75d8aea851723c4013801b06da0924121884b034e219c29a81871d7622fc5758cff07290a0611c83b3074a0a041158576850308e4145835b0ace1484140455b886e01c2290c02700360db43d481a7072a36645f788bd08df1494461428b80360db467f82f9072a366412488bd0a522102140c28110ca3aec2378af085030db429385250a5200e41ca88c30f1e210211cc35b078e0a041d983a5047215bc14588f30a4a14a4481839d97de2132145c3c706e20db428d88fa85030db41b8851b044e0a041458a7714fe2a7c1b2835514c108e61d983a5044e0f1c11c85751742156c1ad836f1ba60e74290455b86da0dc428d8a811542144447d4521844e0f1c11c8ba10a42051e013801b028d153e4f381a28a43089c1e3823910d60ecc1d285750c360db41b8851b120623ec483889b0d2a22bc0ec8875045a125a11cc36d06e2146c5dd856b0bba116c11c890311f6125e296884c878f125c1d583b30b4636441d2837106da1ecc2638521050a0adc303851f186a153c2ca8615078d153e1d2837106de37cc2828cb88a430ecc1d28bdb0e7217742b744c7850216cc39c44978756168c24b850b076631e224bc35b07320eac1d985a31b22089c1b8836d11f62efc28f89ad050a0a4450488f3073a0d9422d439d87660e941b883ab18ce18545f4435b87660eac1ad839d1542168c6c8439d86da0f24540435b80420eac1ce835b1c16125a257c4c711fd125e10383b3074a0e741cc8a5d0aee0dc428285dd06da168c28d84971b3233fc1b6851d0a4207bc257452186da2cbc1c58b2c892f081c1d983a5073a0e6452e857706e214142ee836d0b46146c24b80390729147643688670a5a20da1adc20707660e941ce839914ba15dc2d18027003611ec2bc835a895f2bdc1c58af886b70db41b8851b044e0084257835b07122ea4125836d06e2146c25b84c70a5e13b641f869b109d131e47e869b115912de47f852f10a10d6e1b683710a360d6c47f89090a5a21421adc36d06e2146c11384b711860d6c458869d0d2223ac48589dd086620c40b28806896f089c34d835b115a14b441f435b8732009c010823504960d6c0df84b199ea2e32257c36d072a366424bc841118614b445f447b844e0db40e989e7048e11d61ca8d9908e7228c461869b11890e761cc839c88df07b4575446989aa135c5ae445b920a240c34d88ae888718544838695120510e64418697111d089e1b6822716b50f3615e80f4844f089c5818b6507162d941e68db687d314b43f743cd844e048c58143bf977e20fa115c021075608ac121809c85c321f4170889085af0b5c42e82dd10f90b5e16b82d510ad089e1d2801b00420eac052809b013a023c0468bc1044e2ad410287e30fc22d3c16d82d50fe201243ee43ad874a006c047831301190e761d983a5040e299a179c36d1b32386a147c5e30a010a26288881a84cf0f5422b854e844b07c42ad41bd80f227920a3c9e70af104c633e876080f3099c05b8dd2805706f431e8651026201e40ce803d09fa178c2af802b08621af41be8149079a26fa015c1310076006c2ae856900560bcc1db402b8ad601e4098802b073a06f431e8651034200ec01e8015002e0eb43328395051e0e1c2fd8dd308de10e40a38bcd15f22bf457d8af1098a13b44d3402b8aba006c2b4803b02620bcc1db8443044a06f431e865100f2067401e802b002a13f42b585e30abe18a4144839507320df462f8dd30cca324c1f4838709860efc1e6c521044235ca1dfc6b706ba08cc1b1843d194a2aa2144c651013a1e9c12b8d7306fa052435b89be844b06f4328813100f200ec01e801b0aba15a42b58a8d151e2d1c09782f3076e11bc5e68147135e2c720dec1bd00f200f40158629051e08945b28b6d05122c0a112c28f007a01e40158629077e2d7c57c8b5d098e08921dfc28f02620e2403c83cd0eca0efc1298b66879b18a42af856b0ad200f40d0807902620e241e6803b0dd61e04234845b07ce2b4a237c61914d511a64fe8b8715a9116e314812318650f3657e8afb078611142658d5913f6239c3b287810eb6030423443bf878632b2147c03b02620e641ca8015079a10342398386837b01e42708131071201e401d80150aba15a40de8473072a0f3472241bd8986) (q (ReplayFast.packedGroup 6 0xe3424385df17f2182c0d4438d848201c418a8479114a1ecc21a887d017e1fe2151c14700e20c54120847d115222bc12088ab004e006c15188b117de39ea151c241044e1a4c45a85cd04e71494456414780e208d41b88147051e090411a822706e209cc43c845a84e709040c18235044e22cc023862f0c66117c1d883a506e214045e485eb0bba2294243887d1162130c34682a3116a1cdc2e6877309b222b41fa8b49168a14ac1f283e31acd051e0ff831500e204ec120823506e2051c1c682730a010e364598227004e006c19081a313ce22c43468b951169051e1b889e280e30c541208235004e006c03881471166198c18d831d071a06ac5f188ae871b09040a388b3046a198c18e878910b9051e1208235044e051c28188ab13d618c402388ae828f051c11386290482116c458868d116a1734456852d071a13b20a3c23506e221e41138235015218d43d9802700361e6c11e81aa815309044574071862a08d411380a90c6a051c18b844303fe01c2221c147044e1a6c314824108b6090c3f74071844e08d423d84430d3a0dc41b6855300e223a44798889083a23740c4884d086223045df837488f72cd43188b3086eb0dd447d444386da2d5c3188b5280e308d42a982270d3a011c3188b31047a27ac4718849003600841218435038e01c45694147844e08d40a384430aa611ec0238631166213e4534447b8aa621ac47982af0aaa1a944444443844e1a6c3148241046a116c43680470c6207c45984147844e08d431a80270036051c382879a828f009c00d814713ce15620a3c2270d3618a4120823508b621b4023855508f623d2054c315046a089c013801b028e02a4331831b063a14f40d585e317c6110c32e453d846a198c18e822700420eac3a0830f10da1a7c34a886310e214f44354741846a198c18e83a500361d42054c1470482089c22d80a90c330cd4239447591ee14942574473844e09040c3838d86da074c23a4187846a0dc4013801b034e322c0d140a9844e242434a890d046a090422d861911da0e9400d873110de0c3c04784e1096620cc12480a910a206141c6816508e610cc404418586e206140c3888d11ee141e2f585068b1b00841d5809b013a16344ee4731844e09042bcc45b066b090c3f84147862a0cd40a3833d0af20c5c13b4579867a2234398860b046a154c47b85df0af20dc41b68437177e2314293c52711fd1cc644682350aa623dc428818916621cc4113843509aa23b2398c36f0af2177c1fd4579901202fc46a455386e2154a19ec23506e221e4013801b0f6606a411e8904828f009c00d833d028e15663d981aa8aa71774283433d866a21bc11a8788866b0c5411a836f0cc6176c32e861b06360cf43508579066a2214471843510020fec05f88cc866b0c6c18e80270036176c35081ab06da0cd4441888910ae10d4023878f061e154c3fb883b026e19945878b2d16622cbc0b283c10e750cd618d831d004e006c2ed86a103560b4c14f85d70d4a1e24435885b0f1e20dc3328b3104de150c39885590e821e7419a87851b0d1e261d2801b061e1d46052808e8d4b011c59a818b10d51a861b885008af3176c11a865d0c2a0c54331831b111e0c7443880270bfe089c00d86a1120e1f44023878f0f0215e442987a1030a04dc5878d8716610cf62348226862b090411a822710220c5419e881f0d4a1a7434b88211046176c30a865c8d4b0cf440f86a50f66203a352c817067a207c18a836f0d4a1fcc3c488210bb60fec3a8478984d20cf440f83150482204411a822706e20dbc31486910c6a208c1918bd50bbe1d4605f88148d4b0cf421a881e867b0c541208811044e009c00d8021004a1a6c34f86951042205c411881d173618545f8880b103205943f984330a62204a18ac2411022089c01083ab062a0cf440f869f0d2a205c411881d0a7b1a945cd80a0867b09044088315046a089c1b8836f0bee0cf440b869710460eb61cc864717650cf61208811062a17dc1b8836f08ee10d440a87f30732191c52080bf101d0c5611383b1074a1234410848f0d36109c40f431186222ee2187c7a10ea10bfe19e8e90848f0e9400d808f15f207dc3ed4241846a14f402382ff061e0c541d68027003609041238705034e1e8443688370a66219235ec4b317b90bfe1598bdb062a1af41898a4b0bbe0e941d8848f061e0eb401282ff02122fac3eb46bd949617741598bdb0f660c3c18a83ad046a009c00d81ab0d7a1e243d080468f130eb448288f3004e006c0d585550ea32bfc0f78b348d7b0c3c3ed43158a7a0e94187801b0482023c11a83150fb517361b8836d0b990fa61f487ea8a7b1fb4187c23f04960c3c11a836d10d60c5405483951b32230218ac53d03ee26ca187c2350d7a0c4c18a8301061e1d423aac851118a14d447b47518496091411987051be61d1c59a8665106e20f40ec88388e8f21ac479855512091af611a83b1074a006c11f80930d7a092c1af82450e0a1ce45258bdb0bbe123c19c4739935a23ca382c371004e006c281850104e6068a35ec24b10391a2605d8804871b0db45968b2f071a2b0a2c5c5e507f5148e1b8836d0b16148a33fcb45057a2c6a33ec0ef162919967618185030e2212330c643121a1a5c47646438d3a1a4447746198d3a1a7c48445d38ba6242434f88ec8c2f0ecc1d283710aea) (ReplayFast.packedGroup 6 0x2faa049c22704260904115802500b204341d8808f02120e9400d8185015201c418c809280e30dbc2c58070815302a402c418580b208d433180a9815211dc038408f80b2090411a8227030a08ac11e82130c36023c4f0813f00e108f61138241030a08ac02c8235116222d434688b30c36023c4f0818710f908ae12c8c62830b0904113837106de2f5411581850ba622c42f988b2830b0164086823507620e9400d85e509120614331409381262faa115c059021a08ac5ca4163912204341d883a501de2c74247816308521fe2115c3b1004a042435e81048427181c34d86951219077608683a50036024c121808c8397009402c810d076208d404781b38212285a0c4c227048201640d48189116a1a4c4548477030d06a608683b11bfa07720c4c6150bf230d42f281878182229209fc22706e20dbc34a813f0bca0fec23b82590bf218541cc8bf2827f0164086823507620e9400d8025027e198c19c80930616042455241858616024c19c413f80b204341d883a5091204fc08683b1004a02f45cd8105172606140c3887b018222520c3c2d90cf9061641280c1105504fe1b8836f017a17e41cc8646817b235c060888e8153089c02c8241116201cc23b88d3015202f440340a98bce098408683a506e20dbc156827904f6191c4b6813e811f179c30d83070cbd01ce12c85f90c2a0e6461a85e50bce01c646980c1111501660c2808f00e6060c0548071062a090411a822706e2061c28085af0bc6116c0c4888b1212181c14f855d0b9a0d2c39a84af10ee1c7402c84ed032e21b40ec889d0f860d1c09d82d080b306cc1b681cb078e01641ca4189846a089c0478241030e0dc428085e308b602a4039869b0c31061e0c2808f00e602a403883150482089c1b8802700360db40d48bbf030e1a6c23a869f06e20db45df847d04e6084a0c3c18500e6009c00d81ab0352023c0548071062a089c0c3847d11d608f4151418780e6006c0c280270352023c0d58241044e08f422d4185811e02a40388315048208d4113818908b6061427681870d36181c2e684af032a14a447a419586e2322a0c3c227011e090411a831500e202a40c4818508b601cc19a8186830b08d4047831500e202a40c48073032a11ca047c073046a009c00d808f1cf6051e1b88878811f1ecc1138185015207041ce89e700e6060c038845f062a023c19e869d028d061603987b3047a023a0a3c88911d223cc2eb855d08f2107439b88d111ba1dcc1f183f4811f009c00d854f035501ce03982af00e602a40388315048208d411383a50036051c34d86950312116c2bc890d10de0c3c4d2808f02721f0c124889f10a206144b14189844e11f418d822a828f01cc0548071062a08d41138189028e11f4115c5e717ce09620c4c13d062e0c3c4364147844e08d4120845b008e24243198b290fde090c0f8886c80e702a41208235044e051c039822b08b6174c02381891212181c2aa886d048616320c4c073028e13bc115831500e2089c05485d308f217bc120845b06e20dbc34d8695111a24345ea889f05aa0624398832083132ca40c4818b10a208f4437422b80e602a40388315044e11f411588e905471a7c481422b844e02a4039831500e211f412c85f9028e0dc41b783990c8e0a8c34f888b063a06240c5822b047a21b218ec35516510a8e47582a30a66211a151c37106da2efc139c52511c9096612c88ef0d2a23aa12cc69f0d2e242a115c8470d3e213a039c0a900e20c5411a822700e611f42ed822b04b22ecc30588470d2e214a12cc5f700e20dc41b78247898e191a115c0730bb60c54038847d028e13bc0548235044e08ac2de8a710cbe0c74332422b8bb617dc1b8836f0c8e30d45d9861b0872062459482d5112e1a5c4504073828e13bc039822b0eaa08ac462837106da2efc293422b80e20ec41d2842b0862121a039c147015201c418a822707620e94039822b048e190c24385290a6a173421588be848f08d402381470aaa10c4123885f04861f9a123c535028d08ae2e7869d08be2224474841d031211e446e855d11a20f8c55b40738152089c34e8071062a01cc44488e908f2234405f8435100901ce0a385cf0152089c34e807108be0c5411a80470aaa18ac039883b108e096423c841d108621142fa83e307ea1dbc3ba86dd0db613d42ae4073846a011c1d883a5003600841b6860b0bbe121c2188435047a0924123885f00e636320a3c0a900e20c5411a8227028e08ac2a988f7110a1a744718479086a1482115c50311ee1a6c47a414786e211f40a38e630427238c34f88f4828f0dc41b785f70aa6238c34b83ad11f102a611a81470a0609041b8836d115602a411588b3042620fc5df878f0b2222b2109c241115608ac45982350152011c1cc814700e20c541b8836f04260c7415186470cca29d2109c24114be051c120822b11660c54038847d115209cc43e8189165208d42ed865f0c36224416b801b0426258c0438d0c84e7090411a82270bce09dc32f88b10c2a1a4c45a422b848208d405480470aaa08ac42e414781520c540138147003609cc12088ab046a011c15181ff03550a8e18d83171166155442e42738482051c4558235054622cc05480470aaa21741c688b104e60654299883e84e722ac1b8802700360db40d48bbf04e50e36151814700e20ec41d280270036))))) (q (q (q (ReplayFast.packedGroup 6 0x6c0108025036a01dc25b8097021608f452086170a02065a11ec075047a0e34191833d168d0e360a18141010e0c821bac2eb11810d6e460836d14fe0e2c54242998bfa0a6217ac8c106b630d417a85e304b10d6e02c837114c6230403a801b00420db42d786151b32140417b8315032e01dc123830b845e09ce1858874848f0db4139419786da366403a806906b105b6460816d06da091c53f837506e2006c0108427085209646cc80770bd22f240cb8c3482db0db4123816d14fe0dd402c8b511206177c20c8c3505462d5426688e8848f01d41b8836d048e10bc6cc806906b60d2c28d80f886b70dd41238399085e0e7461a424786da36641c58246832f01641d983a506e218f42ba856f032e14121a5c38d00b1091e1d6801b004201dc1ba8a8506b6016403a834b048e0914367434b950a0d6c1d983a50ade0d2c5b0435b80b20dbc2f283fb0c7e30d21a5c0590e8e0d2c3678419017a0d6a1d6c05906de109c26f83fb073b17a412c438d8ce20bda1bac36d150223041c58a8886b70dd446e435991e616cc47d434b847e01d2189c31317110d1e0df828a85670d0415986af06c90cf619e88d51042118c476433d88ca0d6c40a424b80ea0ecc1d2824b047e15d2145c37106da0a2c5df8738851f0dc4147416f82de200a19ac2630c360bd2183c3070a6614a447e4331850201d218bc36d072901c60388815101e02fc3f942f58bee176c61a42d785ae224419a887a85470ec41d586730975089e15188b3044e21f2151c2a3111a0b9c43742a385de0a8a178c075048609242d381bf832a009c00d81be85d705b4481425986e20db42e1846f04b216dc5df8531109d090617588ef048220d2175c2eb105e126441642eb893a128c46c42cd86e20dbc19e416d86e20db429b852b02da2132113c26905ea0a8a0dfc1a30a0505b65df88fa82d306fc67a4167914622ec0b388c30d3e089c15480270036008401286c902da05a40b789bd10521fec6b482cd10fe0c5c449874f0f45059e45181dd02ce231a0eec6ab00b1059e34b8227004e006c01080250d6623140ee82d305de0bc417582db10be26f443f88930e521fec0b38ab51051077634b82270d6623140ee87cd0f16183c5ce88b702de10bc3fd41dd866207742498499105209e445c433d84c2179c2e2433585ce216a18ec5f71bb90c6e30a85db193d0c5e18b8ccb0be2172c4404319914e126445a43178bca0dbc24183fa862b0dc41b682f70a350c2e483857d11f50a5e14b828d14c50c1e47a852d11e10bce42785251091067e0cf82f285ef0ecc00d8021075600941b68a0915361652179c3710a0d0b861b8836f04c20d6216cc32b05ed0a8e42e82eb10ad08f611e82e0852717dc2fc86c68177201405d88888517240c47d852511e509ee1b889c884f30dbc1b680dd082509ce5ac838b16c5096623785b7117e14c447e424787660e941b8822b0bba065c3a6407580ea1fb401083ab1c1101d612387ef05e6006c0108074848f01643f685ff06e20db42d2851b07d101d62ad80748483126c470423d85d60b6c43d423585b62262115c3710515084e1da8c08811f0d0404741db840e076a0f2c2ef1251077634781e4839713645fa41b38bb62ce202bc3cf00ad06a61e7845080b71b344bc40018002016a0c4c44f1b65061e1cd891a830b0e9c3bf4163805e378a09fc3c5174903be0188c3c818317a457440bd86e20db45df40bb817e2342054c665109220ec0c588368127065c281408f87660ec4149833b1451023613085f707660ec42f08c350c4e0bf452040738ac6051a038caa7110202ec3fe4059844e090402c8071011e01cc04680930152109c05e40a9844e023405480590d2203ba054c05900e201cc120887d017603043fc842f1149024e33088b511661a3c454408d812601c42fb837106de091c03885db00b2043411a83b1074a006c012865f0c36042405480a5011902a60918af102322b92049c0710bb60164086823507660e941d586630cba1d64552408f80e21ecc1208093011e21f4459807100b2043411a822706e20dbc054863506462f542ef8186812701c42ed84c70b39023e0388059021a08d41d883a5011e10bc247813f0126011c5b4846711a104fe02c80ef80e601c4047842f111a030446a408f811e0164086807100e602a411a8093008e1a2444440a987620e942468427091d024e02c82f100e604341208c650652081419c408f80b205ac40440738f6601c602c8241044e023c038845b030a009408683b1036501c60b18059011e04fc44e8093004a04341d88109044e01cc5cd883101de29942ce80a90bce01c209fc1630126062409f82610bce16720c4c227004a016408683b1011e0424120845b030a285a0b1c093004a016408683b1011e04241208235044e0dc4458818908b622cc02385cd0c621a6425788a902c6209c1a684b30d0a16bc280859083130904458809300b206a42ce85e3115614cc29283be8127009402c810d0762023c0848241012622bc0c28beb0482024c0e5887d1162089c45a868d031222ca0e5c2270482024c4578185116222d434681cb116506160ee80588127089c02c808f046a00841b6821301261a54450890705b20e6402381850456262c6d385a884570dc41b7864713c617ec47c8525120106160128059021a0ec4047810903ba) (ReplayFast.packedGroup 6 0x2f542fa83f516a62a3454588910ede30d430886dd0696143c28d88ac80db01bc034805907620e941d584310d821aac45488b30856107c24388a5063212ec2308b6680d701bc21b8068804301a401082a5054e0cc40378069086e1fd2010c021069e01b403a823b00de016435186b3062a0d3c035835880db01ac03780590d6617dc1d983a506e20dbc2b9806d0c82016403786b3076601ac1d285730d4601d418a82f7011e2dd41858358811f01bc02c86a30d660c540358075004e006c04781a7045e05b4435408f80de016435983b300d60e942b981bf10d501b600d8a971c3e363c0df886480d701bc2ed83350bee0164350863d032a15ac16682d6804301bc2fb806900b20ecc1d883a506e20db401082610bc230d403584310d56189c215848700da011c2d0851b011e08ac049c093060a25b4163833d04722fac1448b5281272904037408f87620ecc130806f0bee178461a8627074a023c2bb406d80de01a41988551028e023c03780270036069c157406b8042098403785f70bc230d4306834f00d201641b8836f0862107c36582a306962f54034806f085610c420f806b0bea0dc41b6851b07620e94243806d16d62d6454e8b7107fe100426488e5112e145428781a480db01a4037842b0862107c03585f506e20db428d83b1074a121c21b88fb0a2214342898a7d16aa2d4c26488970ffe232c19580cb1c7d01ae1b8836d0a360ec41d2848711be232446c88db08c20fb45a94021869e01bc034807507660e94013801b07560db4051806b004215d40a380a90e8e06ac036822f16ae2b5c59a859901ce2dd2035c06f00d20cc4049841f00d5028e03a8243069e01bc03480bb0bba1a8430b842b086210dc05140bb80d201d414080a980420d62051c3b3074a028c2ba82270d421d1c5a540a380e20ec41d28487171201d2035c06900de10c403a8059062e01ac215807107660ec435583990bee181461a8627074a121c1d584bb06620c246f9822b0a5e15dc05489eb037e2cbc59984c510c5024e03782271be62ca411580a8804b0084012809300d201bc2d786a100ea0db4215843706b201b456c8acf100a23442888168812701641d983ab1221009603785f700d2016403a86050d4230d451b806d06b1008603785f700b20dc400d8021004a0db418a8a9b0a360a3433880a280df01a405f8167017a01640b586c706da024c1d283b301fe15bc21285fb00de19c421982e1017505ae04980ff00b20dc41b685a10a3502fe0498167017a016436785cd0d91024e05e809300d201d41b688ad017e23941ca806b02dd02fe04988fd017a22b4154816711fe172407f855100d2016434580750866200c0cb86b1084a137c48085f1119e183c3dd816b0f16206c05f8639110e0bbc5228866832f024c47e80bd115a0aa40b388ff0b9203fc2a880590d160ecc1d2856f05261b1c2f887bb0f16065c170860d0c4208d431c4197812601a42198803110e02fc21288ce82cf02f407f8093032a059c456819704c2098c44382d51131065e0498167032e239407f80590c920ec41d58a630b3a17f4612890111b6126454941978126059c02c86b911f5059e07f8059052e09ea05ec0ff00b20db40b386bb052e065c05e87b10e71065e02c81670d76024c47d4167849603fe0b380ff06da01641b885a50a3503fe0b38075012603fc121886681ff01a41988027003607ac07f81dc82db0ecc1d5859504e6065a0b3c167068e0cc4034416786da01a41ca816700d201d4035806d06e21ce45e480ba82cf067c145409382da08f40238167012606d20b6c1b502ce142c034816d0662158c28e416d836a01d40b6823b092d08f611e81b505e2016211ec1b50aa2059c049c86b0126125a11cc06907120db45ac8b011d562d8a0b3c167036907760d381bf861e029403a41b58a1601a4183833105e5065e0fa8b4c832b01643288a7714f2298a0b3c1eb00b2059c178816d80b20ecc1d2837106de0eac24b85751742178c328819b02da364417b8a630d522f5416b8a7682db016432880750472159c5318263048a0b5a0b3c1eb01ff01a403a8281037d028e3028c3480ef0c845a1406980d201d41248076811f0c0c520407780ee0164034808f05e20962047c06900b21a2c1b6884111860f1c29988bf117a148c2e6806f10e6231c2bd85a1066e0a3c0ca88c510fe19b43de87ce80ef01a402c86c103ba1afc0b3805900d21afc0ee86b30bee023c1cc83b307620e9400d802107560db46cc838b00ee18142178423186a338c25d862716a62d5419e824101fe028a0b4c0bf110d023e1b68b5100d2016403a8371004e006c12185a50b4e0bc41248b630a36011c0d38511165e13e4478406991820bac1ad80691182016403a83b30762006c010802506da17dc3028609086a107435686b5186a366418a82f70c4e01dc1238273036a025c1a18bd680d305b402c829906b60bd41ba8605186a01a433a808f0d9501a61b8836d02da0a641d5835b00b20dd43028c350696146c46082471b3200840cb82730ce601a421d8279014101a603a8027004201a40b4419782da0a641ad82f500b2065c365823300e9065e0b6829906b60db44608d9900ea006c010819719ea08bc03b4197874a0d6c0b6829900b20dd43028c3506e20dbc5ea86af06da0bd41a5851b118236641d88ce300ea)) (q (ReplayFast.packedGroup 6 0xe441e18d3484f70f0c3e583da830f0234026818716ce047e1c8822118721f1c0ad8b6d07b239a46d84097844205ac3e384b50ec101360468187023e111426283c3006a025c026878c823f02340c3803904f62b5411087c7079e168c3b08035187212e469f8d650dd60e243b2825315b5018608f844700c109ee0468391006a1eac69f408d811a2bea04bc0530b46088437280970f8d09ce1fe84a4811b061c13981c70722317c02983cf0026151c2d182210f261b9404687c70b36146457e84b30cee33b40ad84d316062b941298447022a27443b28245056e1e045058a1f0d3611b2139c039157508a61148766830f061c0ec8b52830f061c01c827284f31bac728427384f209cc0ec839116aa30e40f78b5b184e300c6d84279811a09ce0ec8ace830f076457b408d888a13141e182210b4602341c8803f1ab21b945c881870ec508a637180e5134502361148391011909ae0ec8b5081370e1404d426784ce2bb40f98b2a84cf07bc579404b83a600ec02584b0830b151c1e9818501cd036e2a385990ec206e433c80db172d091e223811f08d500de01b817d057a07b412f80af048d09966b7857084ab0ee412a4263899e388212ec211174d0956229816a8493133c0bc41878eba025a0a6c01b030d025e1eb814b012e053425541d98aa207640028039071e2b42120c4eb196d08f63538d628477073c62e423582d6006c22a41d9800a2d84002819715f1073e14887b10e7d06d60fb8bfc8363152c5f9409981322b52002c38b1d560012079c3b91bc900160798004833f137418e843d0c1233b2002c039000a2aea0cac54b04b9063600b8794829f18a4519412f84da04bc001414d8cd21d8207dc4911b9d0336136825480df134c0958df4809b1bac69f4005809a01bc01e820112fa0012037c06f009a04e4002c38b000901be1c58005009a0eec687801d07922b646978b36809b0e2c01c8373046a013405283c9072a2dac4b287c90b4a056c50a84e112bd013601c806f06e60e2c39e83950ec61d4c26983c1009a0f240ec8ad880df0e2c01c806f06e602941ca80cd032e0652066c50313d62582037c3c100de134c69987670dc60cb401c83c915b2065c0e7824080df00e40268ac2800b08d41dd87d300de001439e8765058a067c587406f846a0eec3e9806f000a08d407d8197019903ee5898037038e0cb405286e1199e1c540be8b4b04da07b40c640cd99fa2c8a037c00500722afc0cb83c9158100160798235000a0294667400580de00e439e87650e421c044c480cd0792290c5238004819b043c06687c8800b0af40fa8543021e1d943b1872112ea03ec0f3814f029a06c40028bc304d61d120cfc54303e22e7a066c14b1d6101be01c81b500de067c67e8b7480df08d40da810f015e117c1e08367047601144b582490f8a00bc37086df00ca1c043a9806f02c60de46e185d90bea0f8c28783f50ede1ddc36e80cd089508ee05783bb0fa602946d387c9158e333c01f814b006e05f411e8b4a836b02bc1048cff046a0eec1b98395032e1f4c05283c9199e24fc131804512d60394370823b0369098e56481ed1311091e36a839f1bb108d611a80f300722b4a11ac23504c600e41234263888e0f04699876506ce013462c8240846b08d467f804d157908d61de87d3088e082467f83bd07820d9c09384d31a661d943b3875b0dc6168c0da832d0469097e08c80af02fa0af436987030f7d063e0f6818e84bb115c073425987aa1bca124c045005e0394124896a849716945cc41bb869a1d82025c01f009606ec0d141d984020f5c3e98da70f92088405283a9007e251449f895f06f6076428589550b32167c2d286bc84931bdc66a424781e62af2121c3bd16d1090601c8ad6803b00746d3423d857a324211dcb4d00ca3b0211cc64f0d8a11c211ac3c915b108ae1dd844d07aa039a113cd45090d07763e28b22837f07b413680e504a906d61e48b3680e701cc4b741a582b62b520cfc3c915c1065e1de8209014a1e9a0cac3c916d5061e1e98d911762039a0b7c1ff1d01006e00d826681b7006c06d416d80360c3206fc01b01bd033e00d80ce82d7006c4bb4169803609920b3c01b19d1051e00d8cb481ff006c0c340f980362e3a073c01b076d00a600d8028819302d46e940c78c4a0b3a05fc5fb1ced02f610289a4817713143b840a999da2aa2051c44d09b60f4c61240938402088405283d7009d023e2268d48811b1b9c6ac407587ba01ce3b282c514b101c63758765145501be12e825f0da101b60db87b080d717a462a4069888e2ffa02cc76512b5000e0648003018d009e60f813e804b274c3d880f8804329b4367401b86da006c01383a507620ecc02c806900de17dc01085c7004a0e6419884310d661aac61a86270856121c035814700e608ac2d087090126068a035c02100d623dc2ea88d480d700842e885cf1199009601085c700de17dc0348059073230d401288f30d4218f421589050ba22342012c02100de01a42ea842b11a1008603780590042009435b86b3115d0096010806f00d2016403a83b307620e94013801b06da01ac036808f0d861abc17b842b090e023403883130aea051c012874703562d5c5ba80e71669023e01088b300da01bc2fb806900b20ec41d2837106de0db421584310c0a107c24388a511521b2c45383e308c2) (q (ReplayFast.packedGroup 6 0x326427f814c8037013405b8399003601e41e785470b463644084820d01fa0e9c01185711c0a195c32285c50822275c0dd8055053602ec05a83ee8047013405b8399003601e41e785470b46364408485690376008c1af805501b239d420680bb0866275c14d80970cf612cc6e980b501c1025e1af83cf0a8e168c6c889d7053615a41d3801b01f2035c0ab83ef1ba603741444023879e168c1cc804d041a05a4060819b0652008c0a0401b879e151c2d18d91077a330400d8455193101e605b8097009a042405b8399074e0f3c2a385a31b22083407e80790ae2381432b86450b8a10444eb8ced097901e60268109016e0e640dd83cf0a8e168c6c8820d01fa13fc064835f01b2059c0b6867b0b8a01e420880b31556164c128416d9b22282474d84be82cf013405b83cf0a8e168c6c8810901920d7c06c8beb028224ca06cc399046638343e340c9809a0e640dd83a7079e151c2d18d9102d203040ce81911d46035c06f84bc816f013405b89db0212083427581a881830f3c2a385a31b220e6402681bb016605a205bc109016e19442b28547018207946b140c18a8e02dc2b283cf0442166a05bc5a3074e0134084820d01fa0f3c2a38d910ae213fc05b826104e2064c0d0816705fa0bfc0b68055005203241e78d9106c2292c2708a250b76030421e80d908823a62064c5471b22282431380c90535059e0268109041a15c405b819b02d103761808a3c816f0134084820d0ae20f3c2a38d91073202dc0e881bb01663a8c02a80d7074102de0268109041a15c41e78547016e321c2dd816906c21384512859b046625c414589850d1e260a05bc04d0212083410f83cf030e0e642b884ff0a8e36441de80fd051e0e240b4835f06c2292c27080dd0522059c5f589bb016d03761e78d91073203744eb8e33087903761e78d9101ba0dfc74c429182820c04738428f80ae0f3c0268109041a061c1cc85471b220a3c1af8168851f015468b829a82d3088473c4109809a0a3c27f810919860ef407e83cf0a8e168c1cc8d9102d2050a147c109077a3264026428b942a2d9205bc0b716c9087e00b8e2c8197087c06541e5879e079470b428988ae390210fc21f05ba253210fc94b05ce254a0f2c34d0692166a084c1490376079408441bb8b460f3c10f81bb0f8d079602682030b4607942b884ff03362f940d541e597c22f7c0e881ab8442093a0b3c45d020904c60f98af882130df40b38b450732013410185a3079e088414487c70ec21f0c16f810905260d92084c28706c6058462e8023021103e61e7859506fe1302069c28b01a607944fb82dd13fd02ee2128602816f2c0c5b98b6d078602ea059c1d100aa03e2011c5470b4636441018017004602cc05b81a30356374c0e88ea31d0a04c20c3c5a3043e061a145c34f124e034a0c3c7610682093a0b3c04d0406168c1e7805304421f1c3b0834d0f860a2c571814505120584147828701ae03740b38d6507120a5c01c8b49030e2b32144c04d0b460f3c11087610f861f1c1a68bcf04060e6432c867b18720574259824f19a20acc4e687b9191e0a241488b4e851f0a2c0268203028a2b8c2d183cf04421d843e187c7069a014c0b0828701ae0a3c0b3829785be0a4c6d5416782ce2f842b8429385be1aa4148c2e313510a3e11087c70b460f3c3b0834d02c203746b283891692061c57a84a7162d061e2628445030d0a2e02685a3079e08843b087c30f8e0d345e782030a8e36441cc815b18de07441278363056613846b1828b06fa052450a89b4851708843e385a3079e1d841a6815b1ac62d3c144c37d029226ea135c26705060cec5ec832884cf0c9c19282ab17b109961c88b331b462c3a12ac625059508c60a5895c83c311a45b64061877a151c1e980e70036168c1048d9100c1065e3e181e1059506160a1809080c3061403040018e321be400040618ae62fa470c404d832e01840268b2e8353168c1e78221012e1f1c3b0834d1ac50186026806104d505a622e8cc0819724e449d82d512790186030808d87320232030c04d15f2013401c8ad103de0f3c2d1804d04421f1c3b0814b0cd201841c48d6507fa12e45ae8bfd04622d740b48b5e80c3013406582210f8e052c0e3806116b9032e2d183cf04421d843e3834d029606a40e3803501021bc437486ed0dde1c643ae86e318621e146f08bb500121c5c27784fb09e6032a0d4c2210f8e056c58d40cb8b46032c1038264819719a42d181d9168a04a45ae8a8716be132470980cb088a0f8c2544169888a132425440cb888a132438d84a902e618a406584070ae21de410387910c5a2d12026c1d904ce00e40d48ac5009a2bb412a81691622129c59e4281899614ea133c03904ce07640d48ace84cf06a40ec8267009a09540b48ae70f8a2c12133c391035201340ec8281078600c45278267099a301a140c1a9009a07640b48b5483530134009808c823f052c0e5408d879e151c2d18d910772014c3c9822102d61b9428b87c7089e051c6338cab035217742ba823f09be0082026c039009a2b0c026808d15de047c13dc3911a961d9437583e6823f02340268b4103b22cec08f8aee830f0f3c2d182210f8e1d840a5866904f502360268aeb011a01340ec8b2c811b350411087c702961bbc61884d312b9013601c804d011a2b4a04bc5a3079e025a046c08d030e) (ReplayFast.packedGroup 6 0x1bac02c40c19aee1ba437686ef17461be43c280c100360f5c11080690296030a034cd770dde30c4034895d1579030e01987c701422d5c58c803f03ee02bc08d880d133e077c36940c180662b6459180e5015e38744c680c30c52122a038c071170d02fe0028b52817b31244ae40bb98be2a0205bc2310f8102d62a18c1a8167111409584c91b7101360928da880470f141bb400180620002009c0130732008c1dc804d041202d455880b316920d540608b49024a33fc56f80e500362e0c59380b702e2052c1e480a50f822dea05bc70f00ca03bc3e98b3e816b013401182090772004c00d80c119fe0ee434580b716920d5409280b509ae001409f876d0e2605e40ba814b01ca2b7405287c0816b082405287d3000a0be45be8015016902de104865b1c2a348c4bf813d04ce09ac391408d98621da4515404d802601345af406d83e60f32026c0130036008c05b804d16922bf45b88129011901361cc865b040e385469180f300da37ac2a58549009a17ec6e28381000a2ab2036c399040e01b205bc01b00262bf45b88b1f02220236019802680ef0ee432d82071c2a386411340238d16008c27080bb00262d7c00d801316e20f1457e837716cd01b61dc865b01e604ec5d38571031217a465d401380da0ee4267801300362d8c33583cb00ee08241c980c1163501de009868b099e01b400d8b630cd602f45a28355077200e404683d1016e28344c2823f026201da05ec01b16c60f2c54483991c2a152c2a4839316362fcc079406d802602f45a283550d161384267801b16c619ac03640bd8d16138426780130036081c05e866b16c502f6345806d14460d3c5f68c4314422acc12740b78c3a1a0430f80e6816b00e41e88d6d0f82026c10c8dab050e075c12b40b384ba04f41088d45144d004e00d84cb016602fc064866b0772004c34580b7079202d410480a5017a28b44f782f90122005409c847d0aea37ac517853f1c9e160c502844905ca2c5205ac3c3099602d457b40bd8412097405e8d23027a289c1d7854b0a9200540268425000a2fcc1c18a8081930ee45808cff04122b643e28b23018304e44a340bf81661a2c00d84e1016f132c34580bf0cd6288c03686871946303c3408bed06aa0d4c1a68a030c1a288405b89ca817f2c0405dc0a512e102de0a8816504b600144cb8743084610bc3bd8a1d0cde286a05ac3df00f30f44029866b0786132c3b180790b0a1d7410a850b0f8e12b41c340b387860a0204bc17d03de326a046c3951b3228646518c0f17da280203cc3d100a6132c1e5866b0ed61d8c2c287ad0eba142c63d8387073e09ca03bca2d13dd000613681ed0892097c15e81190f7e1c1c000870280db288c6078a0a80d732fc097406184aa039a02acc5f19c9014626f8238809f0b6c16c404d8bfa01aa015c28d0055012e1dd824280770f14713402b852a0142012c1f10e21006e0ec801b146200ec02786510b420134101802b007a33fc1ca804b004a06cc046404b809a006c0158cff072a2f140ec8a310076013c327865100c2151c2d08097007a0644036822f1cde02fc2cb8ea3063608f402a402b809a080c0ec801b146200ec02786490ca2168403b86a906c600ac64e8761045a379a015c04f00ee076400d8a3100761aa40d9804d040619442d0802b016a01e4540804f03b2006c518803b0d52168405a8569009a00ac1b1835d0406012c2cb81b9048101de026820303b2006c518803b009e18f4328864f0b42151c03b8c9d032e36443cb82210f2606ac0db81d11552036c63780b280ab033c02a40b3833202ca03cc395004b0094142817f196d013e03c81d9003628c401d804d07ae151c2d1820304420bfc6c88311009e166c1228d630032151c27e84ff0abe15a40a640b580da08b42cb40b39686051416f407980f20f4c2a385a31b22013410181d9003628c41108793035606dc27481d1015101e603c804d01660ee464c40b38036023402681d3072a01e42d181d9146200ec5f787b5177e16fc2d883fb09c2035204bc3bd041d023602685a3040606aa03cc1d9003628c401d804d0a8e13f427f855f0ad205340ec801b146200ec2b4855f0a8e0f5c0b5823b057101de00d807700360764518803b0abe15ac0d5403b803601342a3803b07a601e42d086770572023203cc03900f102362d1808c80f3168c0268079007602342a383d305fe364400d8395009a13fc15c8a4b0cf6374c20483d304421e4c3d88295050a03ac55484b3087d01e62d1804d00f20236101857080f3013401d801b03b201e42b08a81046901e602684ff09fa00ec2a3814d0ada006c3c9806d035500ee02682030075015606f843e8077013401d85a10a8e37ac6c885710036367c02a8671039e0ef470c864d00f202340d5836304421e4c55487b1052a05840a481bc811b006c03b40798b4215c4026801b06c205a403bc06d0f2501562a383a30ac20ae201dc01b009a07642a385a30406276c6f585710772364427f81cf05721a145ee85bb00f200ec0e984e10046015403b804b011a1662025c04d0406086c119804a811b13f40dc851f03460a544e28413190e10f203bca2116b501563d98a4b00aa01da03cc04d003636641ca85a313b60ee42708023141d01563d98a4b01a5006e046801a80470a2c26b84cf139d006e05b804d01fa151c2d183990036)))) (q (q (ReplayFast.packedGroup 6 0x2dbc1c88d4b0eca1bac4e08b8680a3008411087c7029601ac1c882210f8e055400280bb005a014426184d7099a2dcc2d281fb16662f3c02a8bc703ee18246838e73090901ae1c88051099a01c458f405183ee0142010c2210f8e014c00280bb07ae006c206815d02b6391c6fc89d719da00845b4808f1bda2dda010c40d13ae00841cd8a17170e1bac3b2847e80430f645c386f10dd6302c3b28bd31b620f843148b6d098618245e3802080a309e46134033804e006c2bd839914ae29545288aff0442001457b87c702960e440198afd099a352c3b287670eda1c84371871300a22f3c2a187c515ca31bc14e80e51a8e05cc0bb8009008601040868125069e25a457881e903fe09c418f405180362bfc6a68aea8067009c00d802315fe0e6457d800515ee0e4411087c700a60f5c52b857b0926391c26c840d00d638ac1cd815d02b6142c28b808f0cf6161c23f8ae517e62c0c3b584d70dae28744f88a1b00660f8c57584031d461df416889d10e5a280c0e182c1042d009e011839900a2001403c802708422d62013c00501760f44013839100ee2dd41dc807316e2129c6a58b230eca114c38586eb01ce32ec5c3865507f204344ea407780ee372c0ea40778396052c0ad8b2300e330445ff86eb072e1602013c0050176022c039807100ee009c0468dc5085a10540794027805a129c088802716e5023658f8063164901de2d384df00ed01c61dc83c507a2001405d802d00e2114c38580e70a92152c65d8bf30caa27546fb89f480e31b64038407387720f44039408b811607f413d8b6e81170f141e880531bf2391c03583dd0a1619a40d6876a80f32dac1e289730eca1bac19c8b8680a32bec52b8b01079207f457b8aff0722022c57e84cd07c21d9403c87151606169c26f8051093e01dc2778aeb031e2bc2045c3b907a2295c039c44d032a039c2a484d9081a2fcc696821280df0af43ef406b89b22522034cc2701ca01aa032c9511345018e03c813e80c30b2c311806080b30d9c01b403b87860752019c1c718c1008e1cc8023006600ec1e284d3014a0f2456785450f82052c02c8abd022a2fdc3b180471aca0e247074059814a0f245678d6d042a1f041e880530a8a134c51d83c50af6117c7438dfb15aa111402c8ad704120ef45e280911586043409b810102fa2624073826d092a07b42a58725185a354c3c2886110aa11b42708277055618a42d386c680b311142a283c500b2038c4c44059840a04dc1f58ac3024e0162027c5d1009d01660be81f1101a30b201dc03300460e6402c803a808f0f44029840f081a026a01dc3c9014a0f1422f804702260194031844700762d5c5a587c10a8a0af40a582c90fbe325c6114063962a018c590406584120ef40c24063878a01ca023c3c9014a049c031806f014a00ec26983c5008e2f1459687c10a8a03940a5817317ee1c32023c0bb008e2d5c59a80530f8a24942da8b6e8077134c1e28541007630ec39d87e90eca052c0a887810f8203a45aa84dd16b5018e2698b190f8203940a5808d02e5016602c83c901760294032806904122f1417c80151d0e018c1e28545011606fc5a1408b89a61f040a5895d1ada0854269870f0e1a30c4390875d0ed212546998b490712250a031c0a5178a2ca45378a7300c501a65a58a99152a018a032c0a5040a04dc04580911b8e005c00a83a3074e011c082809d1bf6049c072835f121e292412b405980b20f2405283c509a625bc3b2876d058a1c4c52c80b71685016605283c5040a192c09b809107d6022c1d18015013a085402c896f0eca1c8471740599666131422281270faa03c2019c0230732016456c80a5126a006c56b8acf06ce0f0426985430f9236643af80330f5d01660528059000a01a403284d3014a014c49a87c11d0e052c591895912b901a6052800500d201966a6806480d302940c1893516e235345ba8209077a024403480e5169a03060f680cc80cb2d6400d893680b30294002805900ca02945e28005126e1f4c1d483a3040200f403a8b590f9208840c0895b02b62d6c3b28b190f0203a203ac9351ada196472385091716069a032c3eb014a2f140028065126d01a609b81dc80cb0014052806516aa0e546cc85430fca03ea032c0a5126a1f046e5814b0a8601a439d8b4d026e2c8a02ccb37126a2cb2011c02300b2019455d8aeb00df08a4515406580b2008c5758b011576006c6a68afe80b3008c02c8ac3006a019456c83c500dd019600d8ad71aba1bac3b286f1181613e46e0896e80672b54223815b1579008e019802300ca2aea034c39100e901965788a5114aa03045808063878a0394269813312f60e443b187670eda048437187131a8e018c4ae81790016010c02081c906a233cc0a940238066008c00284d300b22b2c5678ad91aee014c00d82210dde2e4456b8785029609fc0d2806880670b4c0c1845f067200cc52a8a511576030458080e509a628ac1c887650ece1db403286e30e2624546a3806312ba05e41f98007008601040e4832f1756058a060c00515ee134c11087c70296259c4ad40338732008c060845f067200140ff80330186088402c8acf179e1f1c02a815b06be09c456a814f1571030e6bb86eb0eca1bbc61884d315b225740a5800516b20e446a182531b9639fc5bc40c188be0ce4269800503fe050406040599a82) (q (ReplayFast.packedGroup 6 0x27200ac03900ea039401c807500a20274613800900be1bbc3c28c310dd22e8c1108123004605f40238013002a018c03c8d0304fe012c032803f00c2133c3cc403f8072007e6cc83891b92007a011c12300a2027401c8075005a309c37686e300ba1bbc61886f90de21c9c03880731a2635e419981af0576085c395872f0e66008c36980c502c60dac1b485d9054216ac15f8611011609ba011c1af0246014403e803900ea01c403980ab015e02b40258bc318a207141528063008e05c40bc84c9002a052c03289b7020d0026028809d184e1bbc61886ed0df21bc4393822100e201cc004803f000e010c0208b9102960394091817102c60a7c4b48d12803f0e24110805907321f1c6b281550816015a00ac01300c6002c037807d03fa01440fb803900ea00b403f86ed0dc608841cc81ff002a01842d28e81038207340e88baf00d61f1c02a814b022e012a00ac01300c600e403a802d00fe1ba45d180151a06012a00ac00b00de00e403a802d00fe1bbc3c2801300c6266403284cf03fe07dc618813b125a03945c28173130e13bc0a58b7f1b6a199a009c00b00de01f40fe805103ee00e403a802d00fe1bb437c86e30de21d24393822100220184009804b04b2314400a801f007e0aec6bc80a7001a01e40ff80a8802700e403a800b00de004403081f7005a01fc378874900260af404d4013801601bc01c8075005a01f403f81fd00a207dc3788c0b00f2008c009806a804701bc2a1822100b20e645e78e2b0106313c7024013808a016a008c02d00fa01fc3748ba30de21c9c0fe805104420e642d281810162092c2a685c10096004403c81ff1d0219645df401187ae01b400880950e960192005c03900ea00b400d8051079201ac1e88053001601e40f982e90de21ba43938ba300260184011806300da103426e85ad0095008e101801b00a2169c0f9802d0732008c03288690269004e01c8075001601e40f982e90dde30c400d8051079201ac06180630026194c13140c3807201d4005807903e60ba43778c31003601441e4806b06aa03940bc8171023e11a2005c01b00a2002c1dc865b01e6012c0648061018633dc03140c980b20e6424f400b803601441e4806b0a8a080c01c8075005a019403f86e9018e018449085a7018203240318d01001632a2064c3d10732391c32c8b8b02dd031e03a802d00fe1bbc61886ed0df21ba43ae8065003601441e4806b00a60f44101839909aa028c7238d8b0cb20e24654895d000e052c0b180a104d22e2c00c40a3803601440318013079608dc0a580a280db27cc61f806c818719ac1e584cf072503061c48d9908362e2c2728e808163088c110824b126a29340c0402f805e02c205fc039017701d403186ff009502de2df85b109fa0cfa058c0e5018902a601780e519f2058a051c4451b05003e5fd800f1cb5027600d806e813704a4053401d87122ed2008c01d0021016e017807f0dda1b8c072857e80af015c2d284df178e253c02d40999c9e031c07340918c6e022a03bc6330c6e01da047cd3b1af102363ab810a80cf019c0fa84810f0d022e27c8031038e0892036c11d00d900ae142802a81070f54054404d827201e402683bb04fa179c2f68e2280f726544c982db13210016002867e80f300145a24077800a2e0203ac00515a101ce0028a8280e30014543406f800a2d82035c00516a101960028b5c80c700145af4061800a2d9202cc005151101460028b628097001458d4047800a2cba01dc00515f1008e1dc8022806f0eec5e040058072001201ac15b0f81009e1dd81390b12114c1048c13020a1e5469c8345059601842d785b914f5008e2d3864f082e137c2ba8e190d8a121c27381b080430eec22981391a1a0634246401d857a07d46294005804600845698005077602943e98ccf15862b2c0138ad9126a1b9400e8acf007e016455e4027814a333c1dd87d31586009c56a8acb1bb62af403d83c907a22b3a013cacb03da09b40be822b07aa14fc03d8125157a0af405782ed03cd00160108027000a2b3a013c0211576008c5698399004e006c56b82210f8e00d456a89811b9900d60fb85430296014c51a8a391bf2056c55e811101062abc37886e90dd60e5c3cf872717461d9407b8bd30aae314c0368db1016213c427b82c30c75009e55d8a3b15b20f14029803715ae00d4561807315aa018c0134035806a07bc0408d070dd637e404c403783fa2b62013c49f15b500860118021004e00ec05f80050776369c05287c9003a1f4c01f8ccf05922c645968b4300de00da01dc0270c020082013c0210046009c052803b0776333c3e9800516b22d0c59680e5024a09b40198b190272087201dcb6b07922d4a019c0ef194e0562013c021014a008c1cc805307a235b43e08219004e0eec667807b0fa603fc04d828701a209d413280a5122e296a013c0a5004e2da4025820901221f4c5988d6d04320f4402980e5006604dc0238d65070e0e2425081db03c20192019cb3101822d1a013cd4d166208041f5803d014a35b410c87c118be0f440728027026e2c743e2807516cd009e5a38a3f028607d463781551226271c15880ca8043008c1cc8027003600cc002802116ae014401d8b5480a3009c00d8033000a0e64011802116ae2d4c01684d91b3231dc37587651b6211fc5ad85a50145008600d802100a2) (ReplayFast.packedGroup 5 0x3254031400b807201d403c800107e2002c01d800f83f201a2005c03900ea01e40c1800107e2029400e814b024a09b407280030dfa1bd43938ba3001601bc758804b009a10a4010400b807201d403c801b004e0144019804a8003006403c800b0076004c01f800b0076004c00c8079001e018c01c807500020824100806f008e0094025809100ca34847128d0d002e040a000c00b0076004c00e801900f2049401c807501ca003c03180010096055401b80650992010451f8043008e2f1405a806e808701e40c1826d0086263c0248275055601ea021cca5138e0ad415889df04ae034c35c84e0808301e41f58987008e25044d040378776353a000c00b0076004c00e814b003201e4092800f00c600e403a80ed057a0b244cd88590286000401b8046803300e403a800f00c6002c01d8013002b333c0328127040a0054025813707d6371c496804703e201ba00ac4c91a06054405e400f807201d407283d5001600ec009802b006a0074025814b021e003c487801900ca35f45d1870d02e611a403080b100a20f2400a4019877604f400c401580d6014c48e815f07aa124c0388073073210342c78e47033e247c65084e30b721a0c1f1840312460b4449587790baa24643098790801f0054007403f83ea07b40378bc5008d00763e487c1003900d60ad80350f92007603583c900a1005600e800b007600e41028013040201e471c804712820494075826d125e0a0c00a8bcb000a252a00ec03900ea03941ea800b007608140098079024a243c0448015003302640028918802b11640ad83d5026e0224043809f01cd003e005800f0075004e052800b0075003e01c807507aa029471c802b01d60ab415a82b1049a08541108051079201ac6c58e470f8200d41c4850b194212840a5804b003208ac08780af008e01940e38c890e0e1c0c39386d70df2338429c818b02c5002e01c8075005a01f400a803f009604440fe806f0016011c0098063022215140f78085001e1ba2009c0150a8a00fc025811100fa00540fe806f0016011c1e4806b007201d4016801303de085404287c70de21ba4376814b0e4e2e8c37180f5000a0104003801d1b1501060ae815f029601f400a81fd00de00fc0258bb71bbe019201fc03900ea005401f806f0086002c02383c900d6014c1e8804100c603b4016854503de05f404286e90dde1c7c6f4875d18621e140f182150142052c02280f308a601e4202826300c10116031806f00ca1324059871b0146013c0ba4043825604a403280f300f1010600a815b079201ac3e382150a8a048c009c03900ea00b40098097008d00fe03e81fc802b014400a802383ee))) (q (ReplayFast.packedGroup 4 0x1bc4393800500a2114c00580791bd20aec046400b82763a7469c400580720274003804700020fc403a8005001625fc01d81f7005a020437886ed0e4e1be400780111aea012a008c3f1027600bc055800d011d003e4bf81230075002e0328127000a006c003804700020fc402c83990016003c3e480a5044602ec49884d0801f0194005804b013a01d4003804700020fc401d81f7005a02cc123806308d20044030400b80ca001404e8007008e00041f88009007606d401180b30dde018c3c285c11a160182004c13707d5001604e8007008e01641cc807903ea001403c801b04021f4c0498601077616946cc839500ee198c4f64005813a01e40fa8075000e011c000803b02520d5c37886ef0e9230c4110800900c20d5405382bb000a314403180e50491002603c809d00ea04a40088063013a07d403a83570dd22e8c724804b07e202cc032857b0012007c17d40078016001c025400b807201d4018800b00020fc4072810f19aa1bd437d8ba30dde003c01d81ef05d1003e0528ccf003a255c032400780160004007803900ea00c401d81ef0246021437686e301ca0fc437c802f000e334a007c03900ea029401a801500c5002e00083f100f200e403a800b00ca04b413680e5001e000c01d86f50df202945d18783003a052c6be804b006a) (q (ReplayFast.packedGroup 3 0x140058065000e011c001803b007a014400083f100f20fac3e980a507920e8c1de801d00d600ac03780b900a635b40148e670b1e08540bd80630992019a005c007008e000c01d83bb0fa5000e0028051000e011c00083f100b20e6401c800303d607cc0fb807900de0f2403583d1001602dc1fb81470bda13fc6b88d228017048c03a80e500ca031c6a080610dda169c49086e30df2030448a4003824600e403a802d000a014400083f105d21bc437687270df200bc6ba80ab001a012c00180650166018c22c815b1d3a042a001c03900ea00b409182e90dda039400083f10df200bc0018d750096003405586ef1862) (ReplayFast.packedGroup 1 0x7008e000c01d80050016014400083f100b20e6400487d3014a0f241d1801d017e01ac01586591c8e33b4650820a8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21701 : (runProg 6 (evenMask 217) (s21701,get4 s21701 0) p21701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h38 h52 h56 h71 h74 h80 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s21701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1133 88),(R Z5668 u56 56),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2188,(R u52 Z3070 52)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4436,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),(R (R Z6536 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2373,Z3258⟩,⟨⟨Z648,Z4708,Z648,Z648⟩,⟨Z1529,(R (R Z6999 u34 34) u98 98),Z1529,Z1529⟩,(R (R Z2588 u98 98) u116 116),Z3443⟩,⟨⟨(R u65 Z866 65),(R Z4897 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1812,(R Z7807 u104 104),Z1812,Z1812⟩,(R Z2829 u56 56),Z3743⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4184,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u71 Z1184 71) 88),(R Z5848 u56 56),(R u88 (R u71 Z1184 71) 88),(R u88 (R u71 Z1184 71) 88)⟩,(R u108 Z2258 108),(R u121 Z3144 121)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4512,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1396 27),(R (R Z6564 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2398,(R Z3285 u56 56)⟩,⟨⟨Z681,(R Z4744 u8 8),Z681,Z681⟩,⟨Z1548,(R (R Z7359 u34 34) u98 98),Z1548,Z1548⟩,(R Z2645 u116 116),Z3519⟩,⟨⟨Z929,Z5089,Z929,Z929⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2887,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4276,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1242 88),Z6018,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u108 Z2275 108),Z3188⟩,⟨⟨(R u10 Z478 10),(R Z4576 u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u21 Z1461 21),Z6777,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2434,Z3308⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4806 u8 8),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1586 91),Z7552,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2703 37),Z3589⟩,⟨⟨Z989,(R Z5187 u56 56),Z989,Z989⟩,(R u37 Z1959 37),(R u121 Z2943 121),Z3866⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4343,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6098,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2341,Z3207⟩,⟨⟨Z560,Z4648,Z560,Z560⟩,⟨Z1507,Z6881,Z1507,Z1507⟩,(R (R Z2485 u80 80) u104 104),Z3352⟩,⟨⟨(R Z773 u80 80),(R Z4862 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1647 88),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2791,Z3670⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5441,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u121 Z2976 121),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4116,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1137 88),(R Z5713 u56 56),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u108 Z2197 108),(R u108 Z3097 108)⟩,⟨⟨Z293,(R Z4456 u56 56),Z293,Z293⟩,⟨(R u91 Z1382 91),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2377,Z3263⟩,⟨⟨(R Z669 u69 69),Z4724,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1534,(R Z7014 u104 104),Z1534,Z1534⟩,(R (R Z2593 u98 98) u116 116),Z3449⟩,⟨⟨Z898,Z4908,Z898,Z898⟩,Z1818,Z2838,Z3749⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4216,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 Z1230 88),(R Z5863 u56 56),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R u108 Z2262 108),Z3158⟩,⟨⟨(R u88 Z391 88),Z4528,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 Z1401 27),Z6578,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2405,Z3294⟩,⟨⟨(R u16 Z685 16),(R Z4748 u8 8),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1552,(R (R Z7512 u34 34) u98 98),Z1552,Z1552⟩,(R u52 Z2651 52),Z3525⟩,⟨⟨Z933,(R Z5098 u56 56),Z933,Z933⟩,(R u101 Z1892 101),(R (R Z2906 u104 104) u116 116),Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4292,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1246 88),Z6038,(R u88 Z1246 88),(R u88 Z1246 88)⟩,(R u37 Z2291 37),Z3195⟩,⟨⟨(R u10 Z485 10),Z4592,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1494 u85 85),Z6804,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u16 Z2439 16),Z3313⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4823 u8 8),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1596 91),(R (R Z7692 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2732 101),Z3603⟩,⟨⟨(R u52 Z1009 52),Z5251,(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R u37 Z1970 37),(R u57 Z2947 57),Z3875⟩⟩,⟨⟨⟨Z184,(R Z4355 u56 56),Z184,Z184⟩,⟨Z1307,Z6258,Z1307,Z1307⟩,(R Z2350 u38 38),Z3211⟩,⟨⟨(R u108 Z611 108),(R Z4660 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1512,Z6926,Z1512,Z1512⟩,(R u121 Z2525 121),Z3372⟩,⟨⟨(R u16 Z787 16),(R Z4871 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7756 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2796,Z3692⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5466,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u121 Z2096 121),(R u121 Z2980 121),(R Z4023 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4148,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1141,(R Z5775 u56 56),Z1141,Z1141⟩,Z2207,(R u57 Z3112 57)⟩,⟨⟨(R Z297 u69 69),Z4472,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1387 91),(R (R Z6550 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2381,Z3268⟩,⟨⟨(R u16 Z673 16),(R Z4734 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1539,Z7311,Z1539,Z1539⟩,(R u52 Z2600 52),Z3472⟩,⟨⟨Z913,Z4954,Z913,Z913⟩,(R u52 Z1837 52),Z2849,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4244,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1234 88),Z5954,(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u108 Z2266 108),Z3172⟩,⟨⟨(R u1 Z424 1),Z4544,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1426 91),(R Z6612 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2417,Z3298⟩,⟨⟨(R u10 Z689 10),(R Z4761 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1560 27),(R (R Z7525 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2661 52),Z3563⟩,⟨⟨(R u27 Z947 27),Z5125,(R u27 Z947 27),(R u27 Z947 27)⟩,(R u101 Z1898 101),(R u121 Z2932 121),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4308,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1250 88),(R (R Z6061 u34 34) u98 98),(R u88 Z1250 88),(R u88 Z1250 88)⟩,(R u101 Z2310 101),Z3199⟩,⟨⟨(R u91 Z544 91),(R Z4608 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1499 u85 85),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2449,Z3317⟩,⟨⟨(R u16 Z728 16),(R Z4831 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1609 16),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u16 Z1609 16),(R u16 Z1609 16)⟩,Z2753,Z3620⟩,⟨⟨(R u88 Z1026 88),(R Z5399 u56 56),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u101 (R u71 Z1997 71) 101),(R u57 Z2952 57),Z3888⟩⟩,⟨⟨⟨Z188,Z4368,Z188,Z188⟩,⟨Z1344,(R (R Z6362 u34 34) u98 98),Z1344,Z1344⟩,(R Z2355 u38 38),Z3239⟩,⟨⟨Z628,Z4676,Z628,Z628⟩,⟨Z1516,(R (R Z6982 u34 34) u98 98),Z1516,Z1516⟩,(R u52 Z2542 52),Z3378⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4885 u8 8) u56 56),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7761 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2801,Z3708⟩,⟨⟨(R u21 Z1102 21),(R Z5568 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2117,(R u57 (R u27 Z3003 27) 57),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4168,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u71 Z1180 71) 88),(R Z5785 u56 56),(R u88 (R u71 Z1180 71) 88),(R u88 (R u71 Z1180 71) 88)⟩,(R u108 Z2252 108),(R u121 Z3137 121)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4496,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1392 91),(R (R Z6559 u34 34) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2388,Z3276⟩,⟨⟨(R u10 Z677 10),(R Z4739 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1544,(R (R Z7353 u34 34) u98 98),Z1544,Z1544⟩,Z2639,Z3495⟩,⟨⟨Z923,Z5039,Z923,Z923⟩,(R u37 Z1880 37),Z2855,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4260,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1238 88),(R (R Z5991 u34 34) u98 98),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u108 Z2270 108),Z3180⟩,⟨⟨(R Z455 u74 74),Z4560,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1430 91),Z6704,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2427,Z3304⟩,⟨⟨Z706,(R Z4800 u8 8),Z706,Z706⟩,⟨(R u27 Z1572 27),(R (R Z7530 u34 34) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R u52 Z2670 52) u56 56),Z3570⟩,⟨⟨(R u91 Z977 91),(R Z5153 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1939 101),(R u121 Z2939 121),Z3854⟩⟩,⟨⟨⟨Z141,Z4323,Z141,Z141⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6066,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2317 101),Z3203⟩,⟨⟨(R u91 Z554 91),Z4624,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1503,(R (R Z6846 u34 34) u98 98),Z1503,Z1503⟩,(R u108 Z2462 108),Z3327⟩,⟨⟨(R u71 Z764 71),(R Z4854 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1628 u24 24),(R (R Z7739 u34 34) u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z2777 u38 38) u56 56),Z3661⟩,⟨⟨(R u21 Z1044 21),(R Z5414 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2032 u38 38) u56 56),(R u57 Z2956 57),(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z192,Z4416,Z192,Z192⟩,⟨(R Z1356 u74 74),(R (R Z6496 u34 34) u98 98),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2368,Z3246⟩,⟨⟨(R Z642 u5 5),Z4692,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1521,(R (R (R Z6993 u34 34) u98 98) u104 104),Z1521,Z1521⟩,(R u52 Z2554 52),Z3415⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4893 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1787,(R (R Z7768 u34 34) u98 98),Z1787,Z1787⟩,Z2805,Z3718⟩,⟨⟨Z1112,Z5610,Z1112,Z1112⟩,(R u108 Z2155 108),(R u121 (R u91 Z3038 91) 121),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1134 88),(R Z5689 u56 56),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R Z2191 u44 44),(R Z3075 u44 44)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4444,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2374,Z3259⟩,⟨⟨(R Z665 u69 69),(R Z4712 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1531,(R (R Z7000 u34 34) u98 98),Z1531,Z1531⟩,(R (R Z2590 u98 98) u116 116),Z3445⟩,⟨⟨Z883,(R (R Z4899 u8 8) u56 56),Z883,Z883⟩,⟨Z1813,(R Z7810 u104 104),Z1813,Z1813⟩,(R Z2830 u56 56),Z3745⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4188,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1193 71),(R Z5849 u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u108 Z2259 108),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z380 71),Z4516,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u27 Z1398 27),(R (R Z6566 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2401,Z3291⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z4745 u8 8),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1549,(R (R Z7360 u34 34) u98 98),Z1549,Z1549⟩,Z2646,Z3521⟩,⟨⟨Z930,Z5090,Z930,Z930⟩,(R u101 Z1889 101),(R u88 Z2889 88),Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4280,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1243 88),Z6021,(R u88 Z1243 88),(R u88 Z1243 88)⟩,Z2276,Z3192⟩,⟨⟨(R u10 Z480 10),Z4580,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u21 Z1467 21),(R (R Z6796 u34 34) u98 98),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2435,Z3309⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4808 u8 8),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1590 91),(R (R Z7688 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3593⟩,⟨⟨(R u52 Z999 52),(R Z5188 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u37 Z1960 37),(R u121 Z2944 121),Z3868⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4344,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6250,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2342,Z3208⟩,⟨⟨Z565,Z4652,Z565,Z565⟩,⟨Z1508,Z6921,Z1508,Z1508⟩,Z2488,Z3353⟩,⟨⟨(R u16 Z778 16),(R Z4863 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u88 Z1650 88),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2792,Z3689⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5443,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u57 Z2067 57),(R u121 Z2977 121),(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4124,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1138,(R Z5734 u56 56),Z1138,Z1138⟩,(R u108 Z2198 108),(R Z3100 u116 116)⟩,⟨⟨(R Z294 u69 69),Z4460,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1383 91),(R (R Z6545 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2378,Z3264⟩,⟨⟨(R Z670 u69 69),Z4728,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1535,Z7029,Z1535,Z1535⟩,Z2594,Z3463⟩,⟨⟨Z901,Z4909,Z901,Z901⟩,(R u52 Z1824 52),Z2839,Z3750⟩⟩,⟨⟨⟨Z35,Z4220,Z35,Z35⟩,⟨(R u88 Z1231 88),(R Z5865 u56 56),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u108 Z2263 108),Z3160⟩,⟨⟨Z406,Z4532,Z406,Z406⟩,⟨(R u91 Z1421 91),Z6582,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2406,Z3295⟩,⟨⟨(R u16 Z686 16),(R Z4750 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1554 27),Z7513,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2655 52),Z3539⟩,⟨⟨Z934,Z5115,Z934,Z934⟩,(R u101 Z1894 101),(R u57 Z2929 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4296,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1247 88),Z6040,(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u37 Z2296 37),Z3196⟩,⟨⟨(R u27 Z522 27),Z4596,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),(R (R Z6829 u34 34) u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2443,Z3314⟩,⟨⟨Z724,(R Z4826 u8 8),Z724,Z724⟩,⟨(R u91 Z1597 91),(R (R Z7694 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2734 101),Z3613⟩,⟨⟨(R Z1010 u24 24),(R Z5294 u56 56),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u37 Z1972 37),(R u57 Z2949 57),Z3881⟩⟩,⟨⟨⟨Z185,(R Z4356 u56 56),Z185,Z185⟩,⟨(R u10 Z1319 10),Z6286,(R u10 Z1319 10),(R u10 Z1319 10)⟩,(R Z2351 u38 38),Z3219⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4664,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1513,(R (R Z6949 u34 34) u98 98),Z1513,Z1513⟩,(R u121 Z2529 121),Z3373⟩,⟨⟨(R u16 Z789 16),(R Z4880 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7757 u34 34) u98 98),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2797,Z3694⟩,⟨⟨Z1095,Z5468,Z1095,Z1095⟩,(R u121 Z2100 121),(R u121 Z2981 121),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4152,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1146 u85 85),(R Z5779 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2222,(R u57 Z3118 57)⟩,⟨⟨(R Z298 u69 69),Z4476,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1389 91),(R (R Z6552 u34 34) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2382,Z3270⟩,⟨⟨(R u16 Z674 16),(R Z4736 u8 8),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1540,Z7317,Z1540,Z1540⟩,(R u52 Z2601 52),Z3475⟩,⟨⟨Z918,Z4955,Z918,Z918⟩,(R u108 Z1853 108),Z2850,Z3757⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4248,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u88 Z1235 88),Z5966,(R u88 Z1235 88),(R u88 Z1235 88)⟩,(R u108 Z2267 108),Z3173⟩,⟨⟨(R u65 Z443 65),Z4548,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1427 91),Z6666,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2418,Z3301⟩,⟨⟨(R u10 Z690 10),(R (R Z4764 u8 8) u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1564 27),(R (R Z7526 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2662 52),Z3566⟩,⟨⟨(R u27 Z954 27),Z5127,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1899 101),(R u121 Z2934 121),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4312,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1251 88),(R (R Z6062 u34 34) u98 98),(R u88 Z1251 88),(R u88 Z1251 88)⟩,(R u101 Z2311 101),Z3200⟩,⟨⟨(R u91 Z546 91),Z4612,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1500,(R (R Z6842 u34 34) u98 98),Z1500,Z1500⟩,(R u16 Z2450 16),Z3321⟩,⟨⟨(R Z750 u7 7),(R Z4838 u8 8),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u16 Z1616 16),(R (R Z7735 u34 34) u98 98),(R u16 Z1616 16),(R u16 Z1616 16)⟩,Z2760,Z3642⟩,⟨⟨(R u88 Z1027 88),(R Z5404 u56 56),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u101 Z1998 101),(R u57 Z2953 57),(R Z3975 u8 8)⟩⟩,⟨⟨⟨Z189,Z4384,Z189,Z189⟩,⟨Z1351,(R (R Z6363 u34 34) u98 98),Z1351,Z1351⟩,Z2358,Z3240⟩,⟨⟨Z634,(R Z4680 u56 56),Z634,Z634⟩,⟨Z1517,Z6983,Z1517,Z1517⟩,(R u52 Z2545 52),Z3380⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4886 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1765,(R (R Z7762 u34 34) u98 98),Z1765,Z1765⟩,Z2802,Z3713⟩,⟨⟨(R u21 Z1103 21),Z5587,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u10 Z2136 10),(R u57 (R u27 Z3012 27) 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4172,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1181 88),(R Z5798 u56 56),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u108 Z2254 108),(R u121 Z3138 121)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4500 u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1393 91),(R (R Z6560 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2389,Z3277⟩,⟨⟨(R u10 Z678 10),(R Z4741 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1545,(R (R (R Z7354 u34 34) u98 98) u104 104),Z1545,Z1545⟩,(R Z2641 u116 116),Z3496⟩,⟨⟨Z924,Z5058,Z924,Z924⟩,(R u37 Z1882 37),Z2856,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4264,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1239 88),(R (R Z5992 u34 34) u98 98),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u108 Z2271 108),Z3181⟩,⟨⟨(R u10 Z471 10),Z4564,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1447,(R (R Z6721 u34 34) u98 98),Z1447,Z1447⟩,Z2429,Z3305⟩,⟨⟨Z707,(R Z4801 u8 8),Z707,Z707⟩,⟨(R u91 Z1580 91),Z7533,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R u52 Z2672 52) u56 56),Z3572⟩,⟨⟨(R u91 Z979 91),(R Z5174 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1940 101),(R u121 Z2940 121),Z3859⟩⟩,⟨⟨⟨Z149,Z4324,Z149,Z149⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6078,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2320 101),Z3204⟩,⟨⟨(R u91 Z555 91),Z4632,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1504,(R (R Z6847 u34 34) u98 98),Z1504,Z1504⟩,Z2464,Z3339⟩,⟨⟨(R u71 Z765 71),(R Z4856 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u88 Z1634 88),(R (R Z7740 u34 34) u98 98),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R Z2778 u38 38),Z3663⟩,⟨⟨(R u21 Z1047 21),Z5431,(R u21 Z1047 21),(R u21 Z1047 21)⟩,(R (R Z2033 u8 8) u38 38),(R u121 Z2973 121),(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z193,Z4424,Z193,Z193⟩,⟨(R Z1357 u74 74),Z6526,(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2369,Z3251⟩,⟨⟨(R Z643 u5 5),(R Z4696 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1524,(R (R Z6995 u34 34) u98 98),Z1524,Z1524⟩,(R u52 Z2556 52),Z3417⟩,⟨⟨Z830,(R (R Z4894 u8 8) u56 56),Z830,Z830⟩,⟨Z1788,(R Z7771 u104 104),Z1788,Z1788⟩,Z2806,Z3719⟩,⟨⟨Z1114,(R Z5634 u56 56),Z1114,Z1114⟩,(R (R Z2168 u74 74) u98 98),(R u121 (R u91 Z3040 91) 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4108 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1135 88),(R Z5704 u56 56),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2193 u44 44),(R u108 Z3090 108)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4448,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1380 91),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2375,Z3260⟩,⟨⟨(R Z666 u69 69),(R Z4716 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1532,Z7004,Z1532,Z1532⟩,(R (R Z2591 u98 98) u116 116),Z3446⟩,⟨⟨Z894,(R (R Z4900 u8 8) u56 56),Z894,Z894⟩,⟨Z1814,Z7836,Z1814,Z1814⟩,(R Z2831 u56 56),Z3746⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1194 71),(R Z5853 u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u108 Z2260 108),(R u121 Z3150 121)⟩,⟨⟨(R u88 (R u71 Z382 71) 88),Z4520,(R u88 (R u71 Z382 71) 88),(R u88 (R u71 Z382 71) 88)⟩,⟨(R u27 Z1399 27),(R (R Z6568 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2403,Z3292⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4746 u8 8),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1550,(R (R Z7361 u34 34) u98 98),Z1550,Z1550⟩,(R u52 Z2649 52),Z3522⟩,⟨⟨Z931,Z5091,Z931,Z931⟩,(R u101 Z1890 101),(R u88 Z2894 88),Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4284,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1244 88),Z6022,(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R u37 Z2278 37),Z3193⟩,⟨⟨(R u10 Z481 10),Z4584,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1470,Z6797,Z1470,Z1470⟩,Z2437,Z3311⟩,⟨⟨(R Z721 u80 80),(R Z4816 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1591 91),(R (R (R Z7689 u34 34) u98 98) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3599⟩,⟨⟨Z1003,Z5215,Z1003,Z1003⟩,(R u37 Z1961 37),(R u121 Z2945 121),Z3873⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4348,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6254 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2345,Z3209⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4656,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨Z1509,(R (R Z6922 u34 34) u98 98),Z1509,Z1509⟩,(R u121 Z2516 121),Z3355⟩,⟨⟨(R u16 Z783 16),(R (R Z4864 u8 8) u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1655 u80 80),(R (R (R Z7747 u34 34) u98 98) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2793,Z3690⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5452,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u57 Z2070 57),(R u121 Z2978 121),(R Z4011 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4131,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1139,(R Z5749 u56 56),Z1139,Z1139⟩,(R u108 Z2201 108),Z3105⟩,⟨⟨(R Z295 u69 69),Z4464,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1384 91),(R (R Z6546 u34 34) u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2379,Z3265⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨Z1536,Z7036,Z1536,Z1536⟩,(R u52 Z2595 52),Z3469⟩,⟨⟨Z904,(R Z4917 u56 56),Z904,Z904⟩,Z1825,Z2841,Z3752⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1232 88),(R Z5870 u56 56),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u108 Z2264 108),Z3168⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4536,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1423 91),Z6584,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2407,Z3296⟩,⟨⟨(R u16 Z687 16),(R Z4753 u8 8),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1558 27),(R (R Z7522 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2656 52),Z3540⟩,⟨⟨Z935,Z5116,Z935,Z935⟩,(R u101 Z1895 101),(R u121 Z2930 121),Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4300 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1248 88),Z6046,(R u88 Z1248 88),(R u88 Z1248 88)⟩,(R u101 Z2304 101),Z3197⟩,⟨⟨(R u27 Z531 27),Z4600,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1496,Z6833,Z1496,Z1496⟩,(R u16 Z2444 16),Z3315⟩,⟨⟨(R u16 Z725 16),(R Z4827 u8 8),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1598 91),(R (R Z7695 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2738 101),Z3614⟩,⟨⟨(R u88 Z1016 88),(R Z5309 u56 56),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u101 Z1995 101),(R u57 Z2950 57),Z3882⟩⟩,⟨⟨⟨Z186,Z4360,Z186,Z186⟩,⟨(R u10 Z1324 10),Z6288,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R Z2353 u38 38),Z3233⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨Z1514,Z6950,Z1514,Z1514⟩,Z2537,Z3375⟩,⟨⟨(R u16 Z793 16),(R Z4883 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7758 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2798,Z3696⟩,⟨⟨(R u21 Z1100 21),Z5471,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u121 Z2102 121),(R u121 Z2982 121),(R (R Z4036 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R Z5783 u56 56),Z1148,Z1148⟩,(R u108 Z2250 108),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z331 71),Z4480,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1390 91),(R (R Z6557 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2385,Z3271⟩,⟨⟨(R u16 Z675 16),(R Z4737 u8 8),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1542,(R (R Z7343 u34 34) u98 98),Z1542,Z1542⟩,(R u52 Z2604 52),Z3489⟩,⟨⟨Z920,Z4964,Z920,Z920⟩,(R (R (R Z1867 u98 98) u104 104) u116 116),Z2853,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4252,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1236 88),(R (R Z5989 u34 34) u98 98),(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u108 Z2268 108),Z3174⟩,⟨⟨(R u65 Z447 65),Z4552,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1428 91),Z6682,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2424,Z3302⟩,⟨⟨Z691,(R Z4778 u8 8),Z691,Z691⟩,⟨(R u27 Z1566 27),(R (R Z7528 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2663 52),Z3568⟩,⟨⟨(R u91 Z967 91),Z5131,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1901 101),(R u121 Z2936 121),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4319,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1252 88),(R (R Z6063 u34 34) u98 98),(R u88 Z1252 88),(R u88 Z1252 88)⟩,(R u101 Z2313 101),Z3201⟩,⟨⟨(R u91 Z548 91),Z4616,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,(R (R Z6843 u34 34) u98 98),Z1501,Z1501⟩,(R u16 Z2451 16),Z3325⟩,⟨⟨(R u71 Z761 71),(R Z4839 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u16 Z1622 16),(R (R Z7736 u34 34) u98 98),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2771,Z3644⟩,⟨⟨(R u88 Z1032 88),(R Z5408 u56 56),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u101 (R u71 Z1999 71) 101),(R u57 Z2954 57),(R Z3979 u8 8)⟩⟩,⟨⟨⟨Z190,(R Z4408 u56 56),Z190,Z190⟩,⟨(R Z1354 u74 74),(R (R Z6364 u34 34) u98 98),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2361,Z3241⟩,⟨⟨(R Z639 u5 5),Z4684,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1518,Z6986,Z1518,Z1518⟩,Z2548,Z3412⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4889 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1773,(R (R Z7766 u34 34) u98 98),Z1773,Z1773⟩,Z2803,Z3715⟩,⟨⟨(R u21 Z1104 21),Z5596,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R (R Z2138 u34 34) u44 44),(R u57 (R u27 Z3015 27) 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4176 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u71 Z1182 71) 88),(R Z5819 u56 56),(R u88 (R u71 Z1182 71) 88),(R u88 (R u71 Z1182 71) 88)⟩,(R u108 Z2255 108),(R u121 Z3142 121)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4504,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1394,(R (R Z6561 u34 34) u98 98),Z1394,Z1394⟩,Z2392,Z3280⟩,⟨⟨Z679,(R Z4742 u8 8),Z679,Z679⟩,⟨Z1546,(R (R Z7356 u34 34) u98 98),Z1546,Z1546⟩,(R Z2642 u116 116),Z3512⟩,⟨⟨Z925,(R Z5084 u56 56),Z925,Z925⟩,(R u37 Z1883 37),Z2857,Z3814⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4268,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1240 88),Z5994,(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u108 Z2272 108),Z3186⟩,⟨⟨(R u10 Z472 10),Z4568,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u21 Z1455 21),(R (R Z6769 u34 34) u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2430,Z3306⟩,⟨⟨Z717,(R Z4802 u8 8),Z717,Z717⟩,⟨(R u91 Z1584 91),Z7534,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R u52 Z2673 52) u56 56),Z3574⟩,⟨⟨(R u91 Z980 91),Z5176,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1941 101),(R u121 Z2941 121),Z3860⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4328,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6090,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u101 Z2322 101),Z3205⟩,⟨⟨(R u91 Z557 91),(R Z4636 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1505,Z6851,Z1505,Z1505⟩,(R u108 Z2467 108),Z3341⟩,⟨⟨(R u71 Z768 71),(R Z4857 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u88 Z1641 88),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2784,Z3666⟩,⟨⟨(R u21 Z1051 21),Z5432,(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u121 Z2974 121),(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z247,Z4428,Z247,Z247⟩,⟨(R Z1358 u74 74),(R (R Z6533 u34 34) u98 98),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2371,Z3252⟩,⟨⟨Z645,Z4700,Z645,Z645⟩,⟨Z1527,(R (R Z6996 u34 34) u98 98),Z1527,Z1527⟩,Z2574,Z3418⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4895 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1796,Z7789,Z1796,Z1796⟩,Z2824,Z3721⟩,⟨⟨Z1115,(R Z5643 u56 56),Z1115,Z1115⟩,Z2170,(R u121 (R u91 Z3041 91) 121),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4112,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1136 88),Z5710,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R Z2194 u44 44),(R u108 Z3094 108)⟩,⟨⟨Z287,Z4452,Z287,Z287⟩,⟨(R u91 Z1381 91),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2376,Z3262⟩,⟨⟨(R Z668 u69 69),(R Z4720 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1533,Z7008,Z1533,Z1533⟩,(R Z2592 u98 98),Z3447⟩,⟨⟨Z896,Z4906,Z896,Z896⟩,Z1817,Z2837,Z3747⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1229 88),(R Z5857 u56 56),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u108 Z2261 108),Z3155⟩,⟨⟨(R u88 (R u71 Z385 71) 88),Z4524,(R u88 (R u71 Z385 71) 88),(R u88 (R u71 Z385 71) 88)⟩,⟨(R u27 Z1400 27),(R Z6570 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2404,Z3293⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R (R Z4747 u8 8) u56 56),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1551,(R Z7372 u104 104),Z1551,Z1551⟩,(R u52 Z2650 52),Z3524⟩,⟨⟨Z932,Z5095,Z932,Z932⟩,(R u101 Z1891 101),(R u88 Z2900 88),Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4288,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1245 88),Z6023,(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R u37 Z2285 37),Z3194⟩,⟨⟨(R u10 Z482 10),Z4588,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1483,Z6803,Z1483,Z1483⟩,Z2438,Z3312⟩,⟨⟨(R Z722 u74 74),(R Z4821 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1592 91),(R (R Z7691 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2729 101),Z3602⟩,⟨⟨(R u52 Z1005 52),Z5228,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u37 Z1969 37),Z2946,Z3874⟩⟩,⟨⟨⟨Z183,Z4352,Z183,Z183⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6256 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2348,Z3210⟩,⟨⟨(R u108 Z600 108),(R Z4659 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1511,Z6923,Z1511,Z1511⟩,(R u121 Z2519 121),Z3359⟩,⟨⟨(R u16 Z784 16),(R Z4865 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7754 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2794,Z3691⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5462,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u121 Z2093 121),(R u121 Z2979 121),(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4140,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1140,(R Z5770 u56 56),Z1140,Z1140⟩,(R u108 Z2205 108),(R u57 Z3106 57)⟩,⟨⟨(R Z296 u69 69),Z4468,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1385 91),(R (R Z6548 u34 34) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2380,Z3267⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4733 u8 8),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1538,(R (R Z7310 u34 34) u98 98),Z1538,Z1538⟩,(R u52 Z2597 52),Z3470⟩,⟨⟨Z906,Z4953,Z906,Z906⟩,(R u52 Z1828 52),Z2843,Z3754⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4228,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u88 Z1233 88),(R Z5871 u56 56),(R u88 Z1233 88),(R u88 Z1233 88)⟩,(R u108 Z2265 108),Z3169⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4540 u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1424 91),Z6594,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2409,Z3297⟩,⟨⟨(R u10 Z688 10),(R Z4755 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1559 27),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2657 52),Z3543⟩,⟨⟨(R u27 Z941 27),Z5120,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1896 101),(R u121 Z2931 121),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4304,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 Z1249 88),Z6058,(R u88 Z1249 88),(R u88 Z1249 88)⟩,(R u101 Z2307 101),Z3198⟩,⟨⟨(R u91 Z541 91),Z4604,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1498 u85 85),(R (R Z6839 u34 34) u98 98),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u16 Z2445 16),Z3316⟩,⟨⟨(R u16 Z727 16),(R Z4828 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1606,(R (R Z7696 u34 34) u98 98),Z1606,Z1606⟩,(R u101 Z2740 101),Z3616⟩,⟨⟨(R u88 Z1021 88),(R Z5378 u56 56),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u101 Z1996 101),(R u57 Z2951 57),Z3883⟩⟩,⟨⟨⟨Z187,Z4364,Z187,Z187⟩,⟨Z1329,(R (R Z6361 u34 34) u98 98),Z1329,Z1329⟩,(R Z2354 u38 38),Z3234⟩,⟨⟨Z621,Z4672,Z621,Z621⟩,⟨Z1515,Z6953,Z1515,Z1515⟩,Z2541,Z3376⟩,⟨⟨(R u16 Z796 16),(R Z4884 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7760 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2800,Z3707⟩,⟨⟨(R u21 Z1101 21),(R Z5505 u56 56),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2112,Z2998,(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4164,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1173 u7 7) u24 24),(R Z5784 u56 56),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,(R u108 Z2251 108),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z334 71),Z4488,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1391 91),(R (R Z6558 u34 34) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2386,Z3274⟩,⟨⟨(R u10 Z676 10),(R Z4738 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1543,Z7347,Z1543,Z1543⟩,Z2632,Z3491⟩,⟨⟨Z922,(R Z5038 u56 56),Z922,Z922⟩,(R u37 Z1879 37),Z2854,Z3799⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4256,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u88 Z1237 88),(R (R Z5990 u34 34) u98 98),(R u88 Z1237 88),(R u88 Z1237 88)⟩,(R u108 Z2269 108),Z3178⟩,⟨⟨(R u65 Z450 65),Z4556,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1429 91),Z6702,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2426,Z3303⟩,⟨⟨Z705,(R Z4789 u8 8),Z705,Z705⟩,⟨(R u27 Z1571 27),(R (R Z7529 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2667 52),Z3569⟩,⟨⟨(R u91 Z971 91),Z5136,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4320,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1253 88),(R (R Z6064 u34 34) u98 98),(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R u101 Z2316 101),Z3202⟩,⟨⟨(R u91 Z550 91),Z4620,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,(R (R Z6845 u34 34) u98 98),Z1502,Z1502⟩,(R u16 Z2455 16),Z3326⟩,⟨⟨Z763,(R Z4853 u8 8),Z763,Z763⟩,⟨(R u16 Z1625 16),(R (R Z7738 u34 34) u98 98),(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R (R Z2776 u38 38) u56 56),Z3645⟩,⟨⟨(R Z1039 u116 116),(R Z5412 u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u101 (R u71 Z2000 71) 101),(R u57 Z2955 57),(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z191,Z4412,Z191,Z191⟩,⟨Z1355,(R (R Z6494 u34 34) u98 98),Z1355,Z1355⟩,Z2367,Z3245⟩,⟨⟨(R Z640 u5 5),Z4688,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1520,(R (R Z6992 u34 34) u98 98),Z1520,Z1520⟩,(R u52 Z2552 52),Z3413⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4892 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1786,(R (R Z7767 u34 34) u98 98),Z1786,Z1786⟩,Z2804,Z3716⟩,⟨⟨(R u21 Z1105 21),Z5606,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2144 108),(R u121 (R u91 Z3029 91) 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4180,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1183 88),(R Z5847 u56 56),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u108 Z2257 108),(R u121 Z3143 121)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4508,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u27 Z1395 27),(R (R Z6562 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2394,Z3283⟩,⟨⟨Z680,(R Z4743 u8 8),Z680,Z680⟩,⟨Z1547,(R (R Z7357 u34 34) u98 98),Z1547,Z1547⟩,(R Z2644 u116 116),Z3517⟩,⟨⟨Z927,Z5088,Z927,Z927⟩,(R u37 Z1885 37),Z2858,Z3816⟩⟩,⟨⟨⟨Z88,Z4272,Z88,Z88⟩,⟨(R u88 Z1241 88),Z6006,(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u108 Z2274 108),Z3187⟩,⟨⟨(R u10 Z475 10),Z4572,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u21 Z1456 21),Z6776,(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z2432,Z3307⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4803 u8 8),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1585 91),(R Z7541 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700,Z3575⟩,⟨⟨Z985,(R Z5183 u56 56),Z985,Z985⟩,Z1958,(R u121 Z2942 121),Z3861⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4332,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6094,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2329,Z3206⟩,⟨⟨(R u91 Z558 91),Z4644,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,(R Z6858 u104 104),Z1506,Z1506⟩,(R u108 Z2473 108),Z3351⟩,⟨⟨(R u71 Z770 71),(R Z4861 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u88 Z1643 88),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2790,Z3668⟩,⟨⟨(R u21 Z1053 21),Z5436,(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z2975 121),(R Z4003 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4432,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),(R (R Z6534 u34 34) u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2372,Z3257⟩,⟨⟨Z647,Z4704,Z647,Z647⟩,⟨Z1528,(R (R Z6998 u34 34) u98 98),Z1528,Z1528⟩,Z2585,Z3441⟩,⟨⟨(R u65 Z859 65),(R Z4896 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1799,(R Z7803 u104 104),Z1799,Z1799⟩,(R Z2827 u56 56),Z3742⟩,⟨⟨(R u88 Z1132 88),Z5661,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2181,Z3052,Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21701 ok21701)
