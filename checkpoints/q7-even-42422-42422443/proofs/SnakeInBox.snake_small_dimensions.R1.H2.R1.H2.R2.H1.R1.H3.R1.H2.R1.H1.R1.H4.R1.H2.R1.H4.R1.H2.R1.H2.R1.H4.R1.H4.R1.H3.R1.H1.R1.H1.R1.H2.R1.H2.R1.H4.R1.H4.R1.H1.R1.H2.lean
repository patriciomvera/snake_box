import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s38532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 954870335466537012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953526425) (lf 9298113868637915480104) (lf 12953526425) (lf 12953526425)) (node (lf 15101141145) (lf 7674584199774221926408) (lf 15101141145) (lf 15101141145))) (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 1135032463510175844) (lf 1368103) (lf 1368103)) (node (lf 4362592315) (lf 8855337977568157040698) (lf 4362592315) (lf 4362592315)) (node (lf 16040911047) (lf 936826793187606542) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (node (lf 103915728511117) (lf 6420223628153316507676) (lf 103915728511117) (lf 103915728511117)) (node (lf 98530627489893313900199942) (lf 891811141905858572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974449) (lf 7674737332057157451802) (lf 1974449) (lf 1974449))) (node (node (lf 84122774184073) (lf 878296495940796446) (lf 84122774184073) (lf 84122774184073)) (node (lf 483379) (lf 8486511165991677591580) (lf 483379) (lf 483379)) (node (lf 5302181903) (lf 11811577904) (lf 5302181903) (lf 5302181903)) (node (lf 17114816699) (lf 130855172161606) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1138823) (lf 3211553) (lf 1138823) (lf 1138823)) (node (lf 10625756950164884652056) (lf 1080971125435793466) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026797) (lf 8855247897879028072492) (lf 35738222026797) (lf 35738222026797)) (node (lf 191323345420316) (lf 7305550241306580729868) (lf 191323345420316) (lf 191323345420316))) (node (node (lf 110511187370119) (lf 3260753) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786663461) (lf 6346382606463792283672) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819226783) (lf 8855446071655795523656) (lf 12819226783) (lf 12819226783)) (node (lf 131956832239784) (lf 114358739402766) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154436111) (lf 7379472334386467536924) (lf 3154436111) (lf 3154436111)) (node (lf 1477224663142137864) (lf 9529876494) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2056419) (lf 1071960072789655584) (lf 2056419) (lf 2056419))) (node (node (lf 6862900449933387776138) (lf 878297596123529256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101716973625493) (lf 9372080982320913285148) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513271053890756680) (lf 16577495108) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1148555360443678910))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 29139809902627) (lf 954873085252239432) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570810925) (lf 8855446056262632734764) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 891789696731185164) (lf 1859683) (lf 1859683))) (node (node (lf 1206988891270258692) (lf 3277151) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 101716705222821) (lf 6862963498122637312024) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575601) (lf 1135033558257041510) (lf 12953575601) (lf 12953575601)) (node (lf 62129856929839) (lf 7231862348601457147924) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626117) (lf 1080971123154092056) (lf 99516339626117) (lf 99516339626117)) (node (lf 1071961176664227982) (lf 8855220867485170778140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13490495625) (lf 1112519959777230868) (lf 13490495625) (lf 13490495625)) (node (lf 7852564533) (lf 7674728330355460833316) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477269) (lf 878304193461829676) (lf 33537319477269) (lf 33537319477269)) (node (lf 974871) (lf 8265042151815214858270) (lf 974871) (lf 974871)) (node (lf 8043744303020015894674) (lf 15973376110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 138554573062336))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1144030866671910996) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138589) (lf 954858786567913518) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789605) (lf 8781532961585907662860) (lf 15369789605) (lf 15369789605))) (node (node (lf 11879440521) (lf 3408241) (lf 11879440521) (lf 11879440521)) (node (lf 1342130966965370924) (lf 1008889887468552216) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 11953940565910847266882) (lf 1112503466297262088) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8855513644349823500462) (lf 114359142055956) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546515) (lf 900805696709787676) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333661736) (lf 8265006121918684200988) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1794243) (lf 114361222430752) (lf 1794243) (lf 1794243)) (node (lf 206716307161204) (lf 8781587024572645507120) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 103364630364300) (lf 878304193596047406) (lf 103364630364300) (lf 103364630364300)) (node (lf 9076653869361316282518) (lf 7822203205952626606120) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761367) (lf 81372987424776) (lf 1761367) (lf 1761367)) (lf 3326217)))) (node (node (node (node (lf 155655) (lf 3375385) (lf 155655) (lf 155655)) (node (lf 104464276177038) (lf 1035935128759353396) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228358203) (lf 9298194933431208296488) (lf 4228358203) (lf 4228358203)) (node (lf 123159665246360) (lf 8781442887394336833544) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 40133852209157) (lf 3342663) (lf 40133852209157) (lf 40133852209157)) (node (lf 6912532487) (lf 1135033563021803622) (lf 6912532487) (lf 6912532487)) (node (lf 4228341791) (lf 9298113878533520130106) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 90169483231246) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 96768634421388) (lf 7822176177757792567324) (lf 96768634421388) (lf 96768634421388)) (node (lf 8486466157489772093634) (lf 12013633548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1007715) (lf 130852219371546) (lf 1007715) (lf 1007715))) (node (node (lf 10268876937) (lf 878307491057238046) (lf 10268876937) (lf 10268876937)) (node (lf 1532083) (lf 9371954881531346681884) (lf 1532083) (lf 1532083)) (node (lf 14027448519) (lf 1112519961656279088) (lf 14027448519) (lf 14027448519)) (lf 2072701))) (node (node (node (lf 1204363) (lf 3326241) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516209176) (lf 1144021520219095098) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064504349) (lf 837764096744439852) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523620383) (lf 6051198665889813790732) (lf 8523620383) (lf 8523620383))) (node (node (lf 110511187370117) (lf 3391829) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786647049) (lf 7379400274593406222360) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 9298185950421209350228) (lf 1581121) (lf 1581121)) (node (lf 131956697792680) (lf 6936669407425293664276) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 83418980840616371454885892) (lf 878296495538143256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524477583) (lf 8486276978811053899804) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 806229005626982420) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 1071964470836232224) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 900827139132686376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6936804533563976614036) (lf 7379472335485979164702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 1112503470458011718) (lf 15101206729) (lf 15101206729)) (lf 17114734817))) (node (node (node (lf 4630683653) (lf 3326251) (lf 4630683653) (lf 4630683653)) (node (lf 24741763391493) (lf 1035937878545055816) (lf 24741763391493) (lf 24741763391493)) (node (lf 95509714830349899919687724) (lf 7084360467899201519662) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504023779) (lf 6493992581253686394892) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046286980775231620) (lf 3375461) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416524453) (lf 6641611576436974796824) (lf 12416524453) (lf 12416524453)) (node (lf 12953526449) (lf 1144052852273938552) (lf 12953526449) (lf 12953526449)) (node (lf 69826438324327) (lf 7231916391796985692180) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822230220957885309074) (lf 878288799225069596) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688749) (lf 6862999529118679597084) (lf 62125695688749) (lf 62125695688749)) (node (lf 876623) (lf 882803943590625306) (lf 876623) (lf 876623)) (node (lf 16980549813) (lf 114360215797796) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093911069) (lf 954870334929666092) (lf 4093911069) (lf 4093911069)) (node (lf 1515687) (lf 8855446048566051340318) (lf 1515687) (lf 1515687)) (node (lf 7852433477) (lf 630578716770140168) (lf 7852433477) (lf 7852433477)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 3277117) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 117660831383638) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472861) (lf 1080959576134516782) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369543845) (lf 8781587004781436207116) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026907785) (lf 3506545) (lf 14026907785) (lf 14026907785)) (node (lf 3288703013) (lf 6420178592157042720796) (lf 3288703013) (lf 3288703013)) (node (lf 125907840311429) (lf 16577003528) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974385) (lf 846761396367786010) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 14429642887) (lf 14429642887)) (node (lf 12953460911) (lf 8855337961075482624028) (lf 12953460911) (lf 12953460911)) (node (lf 1925259) (lf 2023456) (lf 1925259) (lf 1925259)) (node (lf 8523849851) (lf 8781532987974186729532) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022454295) (lf 963877534318641198) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825639449) (lf 7084360464600666636328) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 7674539163777948139528) (lf 14430134471) (lf 14430134471)) (lf 3260685)))) (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (node (lf 35736342749209) (lf 1144021519816441908) (lf 35736342749209) (lf 35736342749209)) (node (lf 138001394393243) (lf 7379481350381815316524) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389402709) (lf 7305793433487435923464) (lf 8389402709) (lf 8389402709))) (node (node (lf 9740205152082650513412) (lf 3195211) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503532199) (lf 1135039060579942512) (lf 15503532199) (lf 15503532199)) (node (lf 8523341855) (lf 9372080998813587701818) (lf 8523341855) (lf 8523341855)) (node (lf 15504023721) (lf 8781442890692871716878) (lf 15504023721) (lf 15504023721))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 8855193845887406506012) (lf 1433647) (lf 1433647)) (node (lf 8486466157489704943750) (lf 806225706689396750) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023669) (lf 11006148640) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 9371972895929856196636) (lf 33538930286629) (lf 33538930286629)) (node (lf 13893165199) (lf 16577429564) (lf 13893165199) (lf 13893165199)) (lf 16980549821))) (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 6644080675) (lf 1008913531800387648) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860061) (lf 8855301941074556616748) (lf 68723570860061) (lf 68723570860061)) (node (lf 1576329145255313438) (lf 81373255860236) (lf 1576329145255313438) (lf 1576329145255313438))) (node (node (lf 7379454317793297612932) (lf 3178845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920724719606218145828) (lf 7084261376612771282968) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35737953509409) (lf 9372026969911710318676) (lf 35737953509409) (lf 35737953509409)) (node (lf 909419) (lf 738671705165398036) (lf 909419) (lf 909419))) (node (node (lf 117108257235091) (lf 878307490654584856) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403519221903) (lf 9371720694350722990108) (lf 131403519221903) (lf 131403519221903)) (node (lf 1646791) (lf 891811142442729492) (lf 1646791) (lf 1646791)) (node (lf 8389599349) (lf 13959299104) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477275) (lf 1026927928699289640) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857884217955877012) (lf 8855220868584682405918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 16577511494) (lf 5839167571) (lf 5839167571)) (lf 16980517057))) (node (node (node (lf 11074084997) (lf 3375413) (lf 11074084997) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 1144024269602144328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472891) (lf 7084387489496965791790) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 7231916387398939181068) (lf 1876069) (lf 1876069))) (node (node (lf 1216014783430770703) (lf 3359079) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524425) (lf 8264952076524132401176) (lf 12416524425) (lf 12416524425)) (node (lf 581699) (lf 806229004821676040) (lf 581699) (lf 581699)) (node (lf 110620845065368920025317422) (lf 103364025614356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 774704902311346204) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 7822257242551085383708) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679555) (lf 98417296834592) (lf 1679555) (lf 1679555)) (node (lf 1135041811574325428) (lf 103365904662576) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4093878285) (lf 1035935128222482476) (lf 4093878285) (lf 4093878285)) (node (lf 1466535) (lf 9372080983420424912926) (lf 1466535) (lf 1466535)) (node (lf 14295916741) (lf 7674476113383164837896) (lf 14295916741) (lf 14295916741)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9597689991) (lf 9597689991)) (node (lf 125905692565637) (lf 1035951072684589152) (lf 125905692565637) (lf 125905692565637)) (node (lf 139100905906333) (lf 9297996781644673400884) (lf 139100905906333) (lf 139100905906333)) (node (lf 61029808365639) (lf 6936669404126758780942) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 114358739894408) (lf 3473779) (lf 114358739894408) (lf 114358739894408)) (node (lf 3020201997) (lf 7895918118056491204636) (lf 3020201997) (lf 3020201997)) (node (lf 8412670170696942895236) (lf 1112470481216372748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1657386792661942320) (lf 90170288537626) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143619768329) (lf 1035935127148740636) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879686313) (lf 8412670146501176623132) (lf 11879686313) (lf 11879686313)) (node (lf 13758931085) (lf 891811143516471332) (lf 13758931085) (lf 13758931085)) (node (lf 8523833403) (lf 7674737355146901635140) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214846479) (lf 1035935128356700206) (lf 2214846479) (lf 2214846479)) (node (lf 8120705081) (lf 7379562412976084877352) (lf 8120705081) (lf 8120705081)) (node (lf 14430150857) (lf 792708304429383688) (lf 14430150857) (lf 14430150857)) (lf 3211535)))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 963877535123947578) (lf 53328528777241) (lf 53328528777241)) (node (lf 1126003273486450842) (lf 783720901215895596) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 191323345518676) (lf 108860778528776) (lf 191323345518676) (lf 191323345518676))) (node (node (lf 10268778631) (lf 3342667) (lf 10268778631) (lf 10268778631)) (node (lf 15503581351) (lf 1144052853146370172) (lf 15503581351) (lf 15503581351)) (node (lf 17114341567) (lf 8486403099391829803072) (lf 17114341567) (lf 17114341567)) (node (lf 16175112361) (lf 7674728318260832927758) (lf 16175112361) (lf 16175112361))) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 6420241642551826022428) (lf 7449485359) (lf 7449485359)) (node (lf 44535120453641) (lf 882803942785318926) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 11811553312) (lf 2007219) (lf 2007219))) (node (node (lf 1270046982634954770) (lf 107212987891742) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 93091568025198314593337364) (lf 9298239962830412316700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 1112503470323793988) (lf 62128917192777) (lf 62128917192777)) (lf 14093884496544902529086))) (node (node (node (lf 872488965) (lf 3424553) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 107215269593152) (lf 15235063971) (lf 15235063971)) (node (lf 35738221912093) (lf 8486457131592242069548) (lf 35738221912093) (lf 35738221912093)) (node (lf 794657) (lf 84671790792716) (lf 794657) (lf 794657))) (node (node (lf 1155085) (lf 3293533) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 711652312061558808) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806208975238511067168) (lf 1035945570093285462) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16846282987) (lf 891794094777696276) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525703317) (lf 1008889885857701912) (lf 117108525703317) (lf 117108525703317)) (node (lf 1071961176731410598) (lf 7379481341585722294300) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027399365) (lf 9932529684) (lf 14027399365) (lf 14027399365)) (node (lf 8389566565) (lf 96768029491236) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 1144021519011135528) (lf 33537051025421) (lf 33537051025421)) (node (lf 417815) (lf 8264952079822667284510) (lf 417815) (lf 417815)) (node (lf 14698586323) (lf 16577593424) (lf 14698586323) (lf 14698586323)) (lf 139654890127552))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 1080980471888609364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399599773) (lf 8265042160611307880494) (lf 103916399599773) (lf 103916399599773)) (node (lf 1603345245797105700) (lf 7305757406889440149516) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 7600842271574514024582) (lf 3162479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7181131821) (lf 8265006119719660945432) (lf 7181131821) (lf 7181131821)) (node (lf 1859779) (lf 1112496869227397128) (lf 1859779) (lf 1859779)) (node (lf 140203907735727) (lf 107762072190996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517438318590189256710) (lf 878300893853155356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215908654132681343016) (lf 837755300651417628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695939) (lf 107756703342624) (lf 1695939) (lf 1695939)) (node (lf 974935) (lf 8781532981377116962864) (lf 974935) (lf 974935))) (node (node (lf 103914386137229) (lf 1135001673426501676) (lf 103914386137229) (lf 103914386137229)) (node (lf 2023615) (lf 7822194198753371848744) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 78074452492296) (lf 14295802005) (lf 14295802005)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 1144037463741677664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401632412) (lf 8855337974269622157364) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13208400238163494748198) (lf 738668406630514702) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 114361021595784) (lf 3408249) (lf 114361021595784) (lf 114361021595784)) (node (lf 33538393350157) (lf 711654511084814364) (lf 33538393350157) (lf 33538393350157)) (node (lf 56630687899719) (lf 135799081533452) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194289) (lf 103364428267546) (lf 16175194289) (lf 16175194289))) (node (node (lf 10330428900450345598996) (lf 1134992877333479452) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16174686377) (lf 8265105201110486532124) (lf 16174686377) (lf 16174686377)) (node (lf 7449747535) (lf 11006828580) (lf 7449747535) (lf 7449747535)) (node (lf 16980599003) (lf 8781587035567761784900) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080563215) (lf 1144021519413788718) (lf 2080563215) (lf 2080563215)) (node (lf 12953526453) (lf 9298059825442386935848) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 936823494652723208) (lf 14430052505) (lf 14430052505)) (lf 3391763))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 87421510402190) (lf 963877534721294388) (lf 87421510402190) (lf 87421510402190)) (node (lf 12416524441) (lf 9371900844932887904296) (lf 12416524441) (lf 12416524441)) (node (lf 123159665344712) (lf 90169080578056) (lf 123159665344712) (lf 123159665344712))) (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154452519) (lf 1144039662764933220) (lf 3154452519) (lf 3154452519)) (node (lf 4362592303) (lf 9298059835337991585850) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 9529720846) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812127763) (lf 3539321) (lf 1812127763) (lf 1812127763)) (node (lf 103915460010125) (lf 6862945485923151052828) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217785703672605851654) (lf 891789700019830796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16174948529) (lf 108861986488346) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893333) (lf 878297595452440606) (lf 10268893333) (lf 10268893333)) (node (lf 417827) (lf 8855446047466539712540) (lf 417827) (lf 417827)) (node (lf 909391) (lf 12013928496) (lf 909391) (lf 909391)) (node (lf 16846250171) (lf 130855843250256) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820312) (lf 107214866939962) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738222026781) (lf 9297969755648862617644) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567320846488993820) (lf 78074720927756) (lf 1567320846488993820) (lf 1567320846488993820))) (node (node (lf 10268778629) (lf 3293521) (lf 10268778629) (lf 10268778629)) (node (lf 22542605918217) (lf 6641530511643681980440) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325167) (lf 1008916275747618888) (lf 17114325167) (lf 17114325167)) (node (lf 1080990369708572840) (lf 8781587005880947834894) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 83417800140907063963435012) (lf 878288798956634136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243471) (lf 7822194192156302082076) (lf 4228243471) (lf 4228243471)) (node (lf 114912455614661) (lf 12013649934) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056403) (lf 891820483057057824) (lf 2056403) (lf 2056403))) (node (node (lf 8043492070650799079562) (lf 878300894658461736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103915996881045) (lf 7379454321087469649950) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 1071964475467087940) (lf 14027432137) (lf 14027432137)) (lf 17114833137))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (node (lf 55528088969251) (lf 963880284506996808) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570810909) (lf 9298167914032467279916) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 936825693675978764) (lf 6913040483) (lf 6913040483))) (node (node (lf 11611119757) (lf 3318163) (lf 11611119757) (lf 11611119757)) (node (lf 97318121808009) (lf 7084324427007554584600) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 9372081023002843512934) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826572574823) (lf 7674584206371291693076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 107212585238552) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 783712105122873372) (lf 1450033) (lf 1450033)) (node (lf 1712329) (lf 98416625713178) (lf 1712329) (lf 1712329)) (node (lf 7852433461) (lf 107763145932836) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214830101) (lf 878307491996762156) (lf 2214830101) (lf 2214830101)) (node (lf 93696104730989123072213014) (lf 8855337962174994251806) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1744981) (lf 15972884590) (lf 1744981) (lf 1744981)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1006706695) (lf 1006706695)) (node (lf 125905692565667) (lf 1008923977362178134) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472885) (lf 8855446057362144362542) (lf 139101174472885) (lf 139101174472885)) (node (lf 125909316706469) (lf 7674737324360576057356) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14026924169) (lf 3441009) (lf 14026924169) (lf 14026924169)) (node (lf 1342130966965354530) (lf 1080947481506611224) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 11953868501719538221060) (lf 9127223304) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9372026984762365821102) (lf 8781587009179482718228) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642899) (lf 900827138327379996) (lf 14429642899) (lf 14429642899)) (node (lf 11879702701) (lf 8855301932278463594524) (lf 11879702701) (lf 11879702701)) (node (lf 1925315) (lf 417824) (lf 1925315) (lf 1925315)) (node (lf 1693419988264583224) (lf 130853695766576) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 846763051944411276) (lf 878307492130979886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 8781316786604770230280) (lf 5839151175) (lf 5839151175)) (lf 3178765)))) (node (node (node (node (lf 286727) (lf 3408153) (lf 286727) (lf 286727)) (node (lf 18144022470681) (lf 1080971125033140276) (lf 18144022470681) (lf 18144022470681)) (node (lf 4094124059) (lf 9372080988917983051816) (lf 4094124059) (lf 4094124059)) (node (lf 123159531028632) (lf 7231970428395444469768) (lf 123159531028632) (lf 123159531028632))) (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766243) (lf 1144040762276560998) (lf 11342766243) (lf 11342766243)) (node (lf 8523341883) (lf 9298194943326812946490) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 7231916388498450808846) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 103365905588364) (lf 7895963154052764991516) (lf 103365905588364) (lf 103365905588364)) (node (lf 7896134315035445444742) (lf 9396215820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007699) (lf 846766893925957664) (lf 1007699) (lf 1007699))) (node (node (lf 12416393365) (lf 900827138461597726) (lf 12416393365) (lf 12416393365)) (node (lf 1466531) (lf 8855464061865049227292) (lf 1466531) (lf 1466531)) (node (lf 16040730831) (lf 12616958003) (lf 16040730831) (lf 16040730831)) (lf 8389566525))) (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 900827140743299136) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 9297996777246626889772) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523538463) (lf 6936642381429482881036) (lf 8523538463) (lf 8523538463))) (node (node (lf 11342651529) (lf 3359063) (lf 11342651529) (lf 11342651529)) (node (lf 31338833158153) (lf 8264843990133075312664) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356260913) (lf 1035944470581657684) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925227) (lf 7231817312605183361044) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 878297595049787416) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221927) (lf 8855211860285916020764) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399367) (lf 98416223059988) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 936857579513495584) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 954870334661230632) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 8264916051025648255006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 13288128563) (lf 16174948553) (lf 16174948553)) (lf 17114734785))) (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 1080973874818842696) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187765) (lf 7379508373079091216430) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789603) (lf 7231862344203410636812) (lf 15369789603) (lf 15369789603))) (node (node (lf 1171471) (lf 3391845) (lf 1171471) (lf 1171471)) (node (lf 11342749833) (lf 7379481339386699038744) (lf 11342749833) (lf 11342749833)) (node (lf 869299194305118384) (lf 806221308240166920) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69826438324271) (lf 96766955749396) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230218758660702340) (lf 756690508633669660) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 7084360458003596869660) (lf 35737416622121) (lf 35737416622121)) (node (lf 876611) (lf 891811142845382682) (lf 876611) (lf 876611)) (node (lf 16443547861) (lf 8781587017975575740452) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 963877534184423468) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515671) (lf 1008893186003435550) (lf 1515671) (lf 1515671)) (node (lf 5704818709) (lf 6051162634893771505672) (lf 5704818709) (lf 5704818709)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 1135024766928781398) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996946589) (lf 1135002771931463726) (lf 103915996946589) (lf 103915996946589)) (node (lf 134705543946405) (lf 130851279847436) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14027202701) (lf 3359091) (lf 14027202701) (lf 14027202701)) (node (lf 4094042157) (lf 7084261378811794538524) (lf 4094042157) (lf 4094042157)) (node (lf 125908377182341) (lf 1071955126732570632) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856716849) (lf 882790193923620890) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7895918115861830975622) (lf 1008892087766876188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 900805695434719260) (lf 132504104607919) (lf 132504104607919)) (node (lf 8634058124478226382986) (lf 130853897093152) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389615723) (lf 108864268189756) (lf 8389615723) (lf 8389615723))) (node (node (lf 18144022454287) (lf 1008901980485607470) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639541) (lf 7379535391378320605224) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 84671522357256) (lf 14430036119) (lf 14430036119)) (lf 3293453)))) (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 53328528793625) (lf 878307492936286266) (lf 53328528793625) (lf 53328528793625)) (node (lf 855787295844221082) (lf 7822203208151649861676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510256157) (lf 7674728314962298044424) (lf 6510256157) (lf 6510256157))) (node (node (lf 79791760605869319544422404) (lf 3244363) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745419427) (lf 1144046259834699888) (lf 11745419427) (lf 11745419427)) (node (lf 12953575611) (lf 7822320312737077985344) (lf 12953575611) (lf 12953575611)) (node (lf 16175128745) (lf 7231970431693979353102) (lf 16175128745) (lf 16175128745))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 756690507358601244) (lf 3288719399) (lf 3288719399)) (node (lf 1646665) (lf 806229005224329230) (lf 1646665) (lf 1646665)) (node (lf 2056437) (lf 882802288551657504) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 1026927928028200990) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339638464533) (lf 1035913684256079900) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040714383) (lf 891820490371940420) (lf 16040714383) (lf 16040714383)) (lf 139105000128700))) (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 319523) (lf 1026927930309902400) (lf 319523) (lf 319523)) (node (lf 35738221977645) (lf 9298023798844391161900) (lf 35738221977645) (lf 35738221977645)) (node (lf 12913288357932064948254) (lf 693631310576697356) (lf 12913288357932064948254) (lf 12913288357932064948254))) (node (node (lf 1155211) (lf 3195229) (lf 1155211) (lf 1155211)) (node (lf 10920724715757726105608) (lf 7379409281792660979736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11806208975238779568176) (lf 1135023662652391508) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876643) (lf 792714901499150356) (lf 876643) (lf 876643))) (node (node (lf 117108525670547) (lf 900827138058944536) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403384938639) (lf 6641611578635998052380) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512009) (lf 1112497969544347668) (lf 13490512009) (lf 13490512009)) (node (lf 8121131109) (lf 1071971067906097184) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214830107) (lf 1080971124227833896) (lf 2214830107) (lf 2214830107)) (node (lf 516153) (lf 783713204634501150) (lf 516153) (lf 516153)) (node (lf 5704933395) (lf 13959299123) (lf 5704933395) (lf 5704933395)) (lf 16980385985))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 1008922877850550356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916399665325) (lf 9297996778346138517550) (lf 103916399665325) (lf 103916399665325)) (node (lf 55531981545509) (lf 7674638245168773726220) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10671480967) (lf 3408231) (lf 10671480967) (lf 10671480967)) (node (lf 6789194545579406164104) (lf 8855247886883911794712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1614019) (lf 98415417753608) (lf 1614019) (lf 1614019)) (node (lf 110621361578709332567638062) (lf 8781496937186935144468) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2080579607) (lf 878296495806578716) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 8264979100320919928860) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794253) (lf 96760446189600) (lf 1794253) (lf 1794253)) (node (lf 991351) (lf 7305793455477668479024) (lf 991351) (lf 991351))) (node (node (lf 86322065875085) (lf 1080971124496269356) (lf 86322065875085) (lf 86322065875085)) (node (lf 1466519) (lf 6420241649148895789096) (lf 1466519) (lf 1466519)) (node (lf 14295916693) (lf 76974940848136) (lf 14295916693) (lf 14295916693)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3473729) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436549) (lf 1080987068958376032) (lf 125906229436549) (lf 125906229436549)) (node (lf 7084401006900703232156) (lf 7379562419573154644020) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808136231) (lf 7231817309306648477710) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 936845489046913160) (lf 3539315) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 4094009357) (lf 8264852999531353325596) (lf 4094009357) (lf 4094009357)) (node (lf 8412670172895966150788) (lf 806229005090111500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 202317723467824) (lf 7231916395095520575514) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 18143619751945) (lf 1080971123422527516) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953460909) (lf 954848890963263516) (lf 12953460909) (lf 12953460909)) (node (lf 114362968211596) (lf 936847139790258212) (lf 114362968211596) (lf 114362968211596)) (node (lf 8255266875) (lf 108864805060676) (lf 8255266875) (lf 8255266875))) (node (node (lf 4228128799) (lf 1080971124630487086) (lf 4228128799) (lf 4228128799)) (node (lf 3825541145) (lf 8265006128515753967656) (lf 3825541145) (lf 3825541145)) (node (lf 14430150809) (lf 846751500763136008) (lf 14430150809) (lf 14430150809)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 1008913531397734458) (lf 53330676293661) (lf 53330676293661)) (node (lf 1126004372998078618) (lf 9297942734051098345516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 191321466372124) (lf 8781541966586139164680) (lf 191321466372124) (lf 191321466372124))) (node (node (lf 11342520455) (lf 3178833) (lf 11342520455) (lf 11342520455)) (node (lf 15503515783) (lf 1144052856904466556) (lf 15503515783) (lf 15503515783)) (node (lf 12819325103) (lf 8855337980866691924032) (lf 12819325103) (lf 12819325103)) (node (lf 15369576617) (lf 107761669537806) (lf 15369576617) (lf 15369576617))) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189316623) (lf 6641602571436743295004) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 891811142040076302) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056439) (lf 882808885621522464) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 1135014319085289502) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568007182266614972436) (lf 9372026939125384740892) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1513262256791076936) (lf 13153894451) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17114816751))) (node (node (node (lf 1409359877) (lf 3457321) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 1135014321366990912) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311917) (lf 954857687056285740) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510223393) (lf 738667307118886924) (lf 6510223393) (lf 6510223393))) (node (node (lf 147336437276676) (lf 3342685) (lf 147336437276676) (lf 147336437276676)) (node (lf 11342766245) (lf 6346436649659320827928) (lf 11342766245) (lf 11342766245)) (node (lf 11806208974138999439392) (lf 8855464099248444571744) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1957999) (lf 936830091722489876) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 1008913529116033048) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071953480082833550) (lf 7895990175650529263644) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912455598217) (lf 12013699092) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389566549) (lf 7231970443788607258660) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378253) (lf 878297596391964716) (lf 1946378253) (lf 1946378253)) (node (lf 516135) (lf 8855247890182446678046) (lf 516135) (lf 516135)) (node (lf 14295916691) (lf 1071971072536854608) (lf 14295916691) (lf 14295916691)) (lf 139654889996480))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044227608580) (lf 116561319755860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021037) (lf 8412616113201252728878) (lf 139100906021037) (lf 139100906021037)) (node (lf 1603336999258325028) (lf 103363488743436) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9597722761) (lf 3285391) (lf 9597722761) (lf 9597722761)) (node (lf 7181131823) (lf 8265042148516679974936) (lf 7181131823) (lf 7181131823)) (node (lf 1613893) (lf 891811141637423112) (lf 1613893) (lf 1613893)) (node (lf 140203773452463) (lf 8781532965983954173972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 837755301926486044) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126824) (lf 9297996768450533867548) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1794255) (lf 107764152565792) (lf 1794255) (lf 1794255)) (node (lf 2089207) (lf 7674737344151785357360) (lf 2089207) (lf 2089207))) (node (node (lf 846763051944411276) (lf 1135014320024813612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1368215) (lf 8264916056523206393896) (lf 1368215) (lf 1368215)) (node (lf 16443416725) (lf 666607513789169672) (lf 16443416725) (lf 16443416725)) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3195205) (lf 11208351879) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 1035953271707844708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298010295745849426076) (lf 8855446060660679245876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13208400242012120989734) (lf 792711602964267022) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 33538124849165) (lf 9297870667660967264284) (lf 33538124849165) (lf 33538124849165)) (node (lf 47833655336967) (lf 1112492471449255948) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175194321) (lf 7674728324857902694426) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330428896601853558792) (lf 1135014318951071772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16174817457) (lf 963856090218020892) (lf 16174817457) (lf 16174817457)) (node (lf 5436465167) (lf 16577232932) (lf 5436465167) (lf 5436465167)) (node (lf 16980598971) (lf 130855037943876) (lf 16980598971) (lf 16980598971))) (node (node (lf 4228112399) (lf 878304193998700596) (lf 4228112399) (lf 4228112399)) (node (lf 12416622761) (lf 8265096200508301541416) (lf 12416622761) (lf 12416622761)) (node (lf 15101239497) (lf 9127067656) (lf 15101239497) (lf 15101239497)) (lf 3522835))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 286725) (lf 286725)) (node (lf 104464276209814) (lf 1008913530995081268) (lf 104464276209814) (lf 104464276209814)) (node (lf 864792845361676440) (lf 8855446054063609479208) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123159665344664) (lf 7231916385199915925512) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 1080990367493259366) (lf 6912548903) (lf 6912548903)) (node (lf 4362592287) (lf 8855392020763685584954) (lf 4362592287) (lf 4362592287)) (node (lf 15503777959) (lf 1071934784021987342) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 846773498580074636) (lf 7084306414808068325404) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 98531217821735768159698950) (lf 936847138179645452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16174948529) (lf 114359544709146) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893321) (lf 878300893987373086) (lf 10268893321) (lf 10268893321)) (node (lf 417811) (lf 1008892086491807772) (lf 417811) (lf 417811)) (node (lf 647183) (lf 11812134960) (lf 647183) (lf 647183)) (lf 16846119099))) (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225564) (lf 1135009370007896122) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311931) (lf 7084387488397454164012) (lf 68723839311931) (lf 68723839311931)) (node (lf 8523620439) (lf 5682263784414951669772) (lf 8523620439) (lf 8523620439))) (node (node (lf 11342520453) (lf 3342673) (lf 11342520453) (lf 11342520453)) (node (lf 26940786663433) (lf 6862891440528599253016) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325151) (lf 1080973869785677896) (lf 17114325151) (lf 17114325151)) (node (lf 126459139653800) (lf 130851414065166) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 83418980732527781374738436) (lf 878294296514854936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468943) (lf 8264916049926136627228) (lf 7449468943) (lf 7449468943)) (node (lf 13490512069) (lf 9530433550) (lf 13490512069) (lf 13490512069)) (node (lf 2056371) (lf 936856480001851424) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539944263818) (lf 878304193193394216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 134702859460757) (lf 8264898036627138740254) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206733) (lf 1112519962998456388) (lf 15101206733) (lf 15101206733)) (lf 17114833121))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 1008916280780783688) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570745373) (lf 1080958476622889004) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181475939) (lf 9395503116) (lf 7181475939) (lf 7181475939))) (node (node (lf 13758603405) (lf 3342687) (lf 13758603405) (lf 13758603405)) (node (lf 11879653541) (lf 7379472332187444281368) (lf 11879653541) (lf 11879653541)) (node (lf 12953559225) (lf 1135039055815180400) (lf 12953559225) (lf 12953559225)) (node (lf 62129856897071) (lf 90169885884436) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6641530511650192507012) (lf 1135014318682636312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 9297942725255005323292) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027399305) (lf 806234503587856410) (lf 14027399305) (lf 14027399305)) (node (lf 16980549861) (lf 7674737337554715590692) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477261) (lf 900827139401121836) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 8855392005370522796062) (lf 1515699) (lf 1515699)) (node (lf 5704933445) (lf 16577839214) (lf 5704933445) (lf 5704933445)) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3522875) (lf 1543577607) (lf 1543577607)) (node (lf 125906229436579) (lf 1026938375871692886) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557073053) (lf 1008901982096457774) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547845) (lf 108861046964236) (lf 16443547845) (lf 16443547845))) (node (node (lf 14027202703) (lf 3457393) (lf 14027202703) (lf 14027202703)) (node (lf 1342130966965370914) (lf 6198817663272125448220) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 11953940559313576148996) (lf 12013600776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9372026984762097385646) (lf 130851816718356) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546503) (lf 954848892238331932) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 7822320292945868685340) (lf 106114751783081) (lf 106114751783081)) (node (lf 1925339) (lf 1466400) (lf 1925339) (lf 1925339)) (node (lf 206716307161144) (lf 7305793462074738245692) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 103364630315148) (lf 900827139535339566) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362543157) (lf 8855220874082240544808) (lf 4362543157) (lf 4362543157)) (node (lf 5839052823) (lf 693629111553441800) (lf 5839052823) (lf 5839052823)) (lf 3195149)))) (node (node (node (node (lf 548871) (lf 3424537) (lf 548871) (lf 548871)) (node (lf 35736342749213) (lf 107214464286772) (lf 35736342749213) (lf 35736342749213)) (node (lf 8254873627) (lf 6641611587432091074604) (lf 8254873627) (lf 8254873627)) (node (lf 14698569883) (lf 7305757404690416893960) (lf 14698569883) (lf 14698569883))) (node (node (lf 9740061028098481635332) (lf 3490121) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 131950724448368) (lf 11745435815) (lf 11745435815)) (node (lf 4228243487) (lf 9298239979323086733370) (lf 4228243487) (lf 4228243487)) (node (lf 16175128805) (lf 7674638246268285353998) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 103365704188044) (lf 8264898035527627112476) (lf 103365704188044) (lf 103365704188044)) (node (lf 8486430125394151096454) (lf 16577036300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 882795691481792544) (lf 811091) (lf 811091))) (node (node (lf 12416393353) (lf 954870333990141982) (lf 12416393353) (lf 12416393353)) (node (lf 1466515) (lf 1026906485001322524) (lf 1466515) (lf 1466515)) (node (lf 14027448463) (lf 12617932860) (lf 14027448463) (lf 14027448463)) (lf 1711436586065756220))) (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 954870336271843392) (lf 2617548835) (lf 2617548835)) (node (lf 33539064438813) (lf 7379562415175108132908) (lf 33539064438813) (lf 33539064438813)) (node (lf 1576329145255379022) (lf 7231790286609372577804) (lf 1576329145255379022) (lf 1576329145255379022))) (node (node (lf 13490135177) (lf 3408215) (lf 13490135177) (lf 13490135177)) (node (lf 31339370061833) (lf 6198817661073102192664) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356162593) (lf 1080980466855444564) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449960547) (lf 84672327663636) (lf 7449960547) (lf 7449960547))) (node (node (lf 86321931657363) (lf 878300893584719896) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015240155279) (lf 774704905868115996) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399367) (lf 135799618404372) (lf 14027399367) (lf 14027399367)) (node (lf 9224480056518695862450) (lf 13288128544) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236565) (lf 963877533915988008) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16175079633) (lf 13289021510) (lf 16175079633) (lf 16175079633)) (lf 17114603713))) (node (node (node (lf 9463472261) (lf 3211569) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 109964249989192) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187757) (lf 8264952088618760306734) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504007331) (lf 7674584201973245181964) (lf 15504007331) (lf 15504007331))) (node (node (lf 1216014782356905990) (lf 3457381) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416589993) (lf 8855220865286147522584) (lf 12416589993) (lf 12416589993)) (node (lf 1597507) (lf 806222407751811080) (lf 1597507) (lf 1597507)) (node (lf 69826438291503) (lf 7231970434992514236436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957683957892) (lf 878294296783290396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 8855247889082935050268) (lf 62125695688745) (lf 62125695688745)) (node (lf 181426532761666) (lf 936847139119169562) (lf 181426532761666) (lf 181426532761666)) (node (lf 16443547829) (lf 130852890460196) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329101) (lf 1008913530458210348) (lf 1946329101) (lf 1946329101)) (node (lf 2023609) (lf 9298194927933650157598) (lf 2023609) (lf 2023609)) (node (lf 7852433429) (lf 7231754255613330292744) (lf 7852433429) (lf 7852433429)) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3375425) (lf 4764917767) (lf 4764917767)) (node (lf 125905424130181) (lf 1144031966183538774) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100905971885) (lf 9372080992216517935150) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099004218327990436) (lf 7231790287708884205582) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14027202697) (lf 3391859) (lf 14027202697) (lf 14027202697)) (node (lf 3288702989) (lf 7379409283991684235292) (lf 3288702989) (lf 3288702989)) (node (lf 7822338331541218279556) (lf 806222408020246540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 202317723713616) (lf 936833390257373210) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 9371846795140289593372) (lf 16174686383) (lf 16174686383)) (node (lf 14027432133) (lf 792723702357032996) (lf 14027432133) (lf 14027432133)) (node (lf 8389615675) (lf 114361826410556) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214846491) (lf 1008913530592428078) (lf 2214846491) (lf 2214846491)) (node (lf 4362543145) (lf 7822257249148155150376) (lf 4362543145) (lf 4362543145)) (node (lf 1108003719927611542) (lf 8781343808202534502408) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326221)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53330676293663) (lf 900827140340645946) (lf 53330676293663) (lf 53330676293663)) (node (lf 1126004373065261234) (lf 8264925065921484406828) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389402653) (lf 107761266884616) (lf 8389402653) (lf 8389402653))) (node (node (lf 9740205152083657170950) (lf 3260747) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503515811) (lf 138551552344184) (lf 15503515811) (lf 15503515811)) (node (lf 12953575599) (lf 8265042170506912530496) (lf 12953575599) (lf 12953575599)) (node (lf 15503794345) (lf 103363622961166) (lf 15503794345) (lf 15503794345))) (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 9297915703657241051164) (lf 4228259887) (lf 4228259887)) (node (lf 44535120453701) (lf 98415820406798) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 891809487940616224) (lf 2007267) (lf 2007267))) (node (node (lf 1270031589472165906) (lf 1035935127282958366) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33538661720085) (lf 9298194926834138529820) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 1112497972765573188) (lf 1712209) (lf 1712209)) (lf 2089087))) (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 811043) (lf 1035935129564659776) (lf 811043) (lf 811043)) (node (lf 35738221977629) (lf 8855337969871575646252) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 6936669403027247153164) (lf 1843297) (lf 1843297))) (node (node (lf 1171595) (lf 3244381) (lf 1171595) (lf 1171595)) (node (lf 10920724719606218145800) (lf 8264852997332330070040) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11806208975238779568160) (lf 1144030862041350228) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1007723) (lf 846758097832902676) (lf 1007723) (lf 1007723))) (node (node (lf 86321931657349) (lf 954870333587488792) (lf 86321931657349) (lf 86321931657349)) (node (lf 131404458745999) (lf 6862972507520915324956) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512009) (lf 936847138716516372) (lf 13490512009) (lf 13490512009)) (node (lf 8121131093) (lf 15972810784) (lf 8121131093) (lf 8121131093))) (node (node (lf 15944730714125) (lf 107213658980392) (lf 15944730714125) (lf 15944730714125)) (node (lf 466983) (lf 9297942726354516951070) (lf 466983) (lf 466983)) (node (lf 12470386349580669698066) (lf 13960110160) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 16175079617))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 1026937276360065108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665309) (lf 7379562416274619760686) (lf 103916399665309) (lf 103916399665309)) (node (lf 64328208785445) (lf 96766418878476) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11745222791) (lf 3424615) (lf 11745222791) (lf 11745222791)) (node (lf 3959808045) (lf 810731503863889944) (lf 3959808045) (lf 3959808045)) (node (lf 1630403) (lf 806234502379896840) (lf 1630403) (lf 1630403)) (node (lf 132507192090855) (lf 7305793440084505690132) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5838675991) (lf 783712106397941788) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446957) (lf 8412553052910864777244) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925325) (lf 96765009592352) (lf 1925325) (lf 1925325)) (node (lf 1040503) (lf 7674728336952530599984) (lf 1040503) (lf 1040503))) (node (node (lf 103914386186389) (lf 94566053601324) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564839) (lf 7084324435803647606824) (lf 1564839) (lf 1564839)) (node (lf 117112149942421) (lf 8781280757807751200776) (lf 117112149942421) (lf 117112149942421)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 123158389522528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697964) (lf 9298023803242437673012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13208400242012121219142) (lf 7674539167076483022862) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 114361021612172) (lf 3252619) (lf 114361021612172) (lf 114361021612172)) (node (lf 33538393350181) (lf 8412426952121298173980) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 1112473779751305228) (lf 1630279) (lf 1630279)) (node (lf 1974511) (lf 7674638252865355120666) (lf 1974511) (lf 1974511))) (node (node (lf 31338296188937) (lf 85771236081692) (lf 31338296188937) (lf 31338296188937)) (node (lf 16174686381) (lf 9298113862040845713436) (lf 16174686381) (lf 16174686381)) (node (lf 5436465223) (lf 11006271524) (lf 5436465223) (lf 5436465223)) (node (lf 17114833147) (lf 8781541999571487998020) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080595991) (lf 107214061633582) (lf 2080595991) (lf 2080595991)) (node (lf 8120639529) (lf 8265042157312772997160) (lf 8120639529) (lf 8120639529)) (node (lf 15101255881) (lf 882780298318970888) (lf 15101255881) (lf 15101255881)) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 1026927929907249210) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 6862999537914772619308) (lf 1548349) (lf 1548349)) (node (lf 1567320846488993820) (lf 114358336749576) (lf 1567320846488993820) (lf 1567320846488993820))) (node (node (lf 13490004103) (lf 3211601) (lf 13490004103) (lf 13490004103)) (node (lf 8486285992611741450374) (lf 5829873772398985314328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819325087) (lf 900825486644019264) (lf 12819325087) (lf 12819325087)) (node (lf 16174882985) (lf 7674737325460087685134) (lf 16174882985) (lf 16174882985))) (node (node (lf 46731190542357) (lf 3473791) (lf 46731190542357) (lf 46731190542357)) (node (lf 61027123601455) (lf 6862963500321660567580) (lf 61027123601455) (lf 61027123601455)) (node (lf 1477220814650114056) (lf 1112497969141694478) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023651) (lf 891816085010481184) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 1144021518340046878) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 1134992876326813724) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513271052884099144) (lf 13154803780) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 17114816703))) (node (node (node (lf 2483101701) (lf 3506473) (lf 2483101701) (lf 2483101701)) (node (lf 1017911383462019235) (lf 1144021520621748288) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 68723839311901) (lf 9298113870836938735660) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 846753699786391564) (lf 6510223393) (lf 6510223393))) (node (node (lf 147337511018500) (lf 3162463) (lf 147337511018500) (lf 147337511018500)) (node (lf 11879653543) (lf 8264898033328603856920) (lf 11879653543) (lf 11879653543)) (node (lf 106115691421873) (lf 9298185957018279116896) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856929895) (lf 9932374036) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108257235077) (lf 1026927927625547800) (lf 117108257235077) (lf 117108257235077)) (node (lf 1071961176731410574) (lf 8264925057125391384604) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1646789) (lf 9933086740) (lf 1646789) (lf 1646789)) (node (lf 8389566517) (lf 103365099356196) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878299) (lf 878300894926897196) (lf 4093878299) (lf 4093878299)) (node (lf 516119) (lf 7379562407478526738462) (lf 516119) (lf 516119)) (node (lf 14698602707) (lf 1112519963803762768) (lf 14698602707) (lf 14698602707)) (lf 1144052859925168320))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063587) (lf 1135023663659057236) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021021) (lf 8855337970971087274030) (lf 139100906021021) (lf 139100906021021)) (node (lf 1603345245796859940) (lf 7674728317161321299980) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 11879440525) (lf 3309935) (lf 11879440525) (lf 11879440525)) (node (lf 1342104577880981538) (lf 8855337958876459368472) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 55531042054213) (lf 1112497968739041288) (lf 55531042054213) (lf 55531042054213)) (node (lf 9372026984762366017742) (lf 7674737328758622568468) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 878304192388087836) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333678124) (lf 9371783744745506291740) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1925327) (lf 107760126033952) (lf 1925327) (lf 1925327)) (node (lf 2023655) (lf 108863462883376) (lf 2023655) (lf 2023655))) (node (node (lf 86321998758028) (lf 1144021519279570988) (lf 86321998758028) (lf 86321998758028)) (node (lf 2023591) (lf 8855211866882985787432) (lf 2023591) (lf 2023591)) (node (lf 134704470204565) (lf 7231790284410349322248) (lf 134704470204565) (lf 134704470204565)) (lf 3260681))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 1080989267981631588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 7379562422871689527354) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040911075) (lf 846754799298019342) (lf 16040911075) (lf 16040911075))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 103915728511141) (lf 9371657643955939688476) (lf 103915728511141) (lf 103915728511141)) (node (lf 56629748359175) (lf 882803942651101196) (lf 56629748359175) (lf 56629748359175)) (node (lf 132507191877809) (lf 107762474844186) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330428900450345598984) (lf 1144021518205829148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827497320616) (lf 9371909845535072895004) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 647239) (lf 882803945067020336) (lf 647239) (lf 647239)) (node (lf 17114816747) (lf 114362497499206) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421577519247) (lf 878307492533633076) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622745) (lf 8486457129393218813992) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 1071931485487104008) (lf 15101239449) (lf 15101239449)) (lf 3178773))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 548869) (lf 548869)) (node (lf 104464276209806) (lf 1026927929504596020) (lf 104464276209806) (lf 104464276209806)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 117661972889752) (lf 96766150443016) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 40133852209159) (lf 3227975) (lf 40133852209159) (lf 40133852209159)) (node (lf 6912598055) (lf 126456924405862) (lf 6912598055) (lf 6912598055)) (node (lf 8523358271) (lf 954865383637680186) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526599) (lf 7231862345302922264590) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103365905588388) (lf 7379454319987958022172) (lf 103365905588388) (lf 103365905588388)) (node (lf 127008023044231) (lf 9395658764) (lf 127008023044231) (lf 127008023044231)) (node (lf 958563) (lf 8781587012478017601562) (lf 958563) (lf 958563))) (node (node (lf 101715094446217) (lf 878304192522305566) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482931) (lf 9298167905236374257692) (lf 1482931) (lf 1482931)) (node (lf 7449731087) (lf 16577331248) (lf 7449731087) (lf 7449731087)) (lf 9372081034554964132026))) (node (node (node (lf 1597575) (lf 3293473) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516225560) (lf 1135014320964337722) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 33539064504365) (lf 7822257251347178405932) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510272543) (lf 666609712812425228) (lf 6510272543) (lf 6510272543))) (node (node (lf 13490004101) (lf 3342675) (lf 13490004101) (lf 13490004101)) (node (lf 31339370061861) (lf 7084252369413516525592) (lf 31339370061861) (lf 31339370061861)) (node (lf 9371810785588751483038) (lf 8412724220483030745172) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131956832010408) (lf 693635708623208468) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 83418980840616371656237074) (lf 774702703288090648) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026049777679) (lf 8412490002516081475612) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 16577052686) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 13153894432) (lf 1859795) (lf 1859795))) (node (node (lf 8043618171440365453450) (lf 878307491728326696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 134702322458773) (lf 6420241643651337650206) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 936857586157355078) (lf 16174948557) (lf 16174948557)) (lf 17114833089))) (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 1026930679290298440) (lf 29140078370853) (lf 29140078370853)) (node (lf 95507501207548606221221916) (lf 9372080991117006307372) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7181492323) (lf 1071933684510359564) (lf 7181492323) (lf 7181492323))) (node (node (lf 13758734477) (lf 3514795) (lf 13758734477) (lf 13758734477)) (node (lf 101716168319113) (lf 8855211858086892765208) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559217) (lf 9372081028500401651824) (lf 12953559217) (lf 12953559217)) (node (lf 69826572574767) (lf 8781388850795878055956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822122132367603810436) (lf 1144021517937393688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622125) (lf 9371729701549977747484) (lf 35737416622125) (lf 35737416622125)) (node (lf 1646729) (lf 846775146571595802) (lf 1646729) (lf 1646729)) (node (lf 16980549845) (lf 108862657576996) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830093) (lf 954857688331354156) (lf 2214830093) (lf 2214830093)) (node (lf 1564857) (lf 9298113863140357341214) (lf 1564857) (lf 1564857)) (node (lf 5704933397) (lf 5239505895649074839560) (lf 5704933397) (lf 5704933397)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3195197) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 1080981571400237142) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 9298194936729743179822) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443547813) (lf 114358605185036) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879424137) (lf 3482023) (lf 11879424137) (lf 11879424137)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 9127780360) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9372022478413690945710) (lf 792718200034033690) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 954870333855924252) (lf 14429708439) (lf 14429708439)) (node (lf 11879702697) (lf 8265042150715703230492) (lf 11879702697) (lf 11879702697)) (node (lf 1794187) (lf 974880) (lf 1794187) (lf 1794187)) (node (lf 2056315) (lf 107764756545596) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 954870335063883822) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 9297942731852075089960) (lf 3825639465) (lf 3825639465)) (node (lf 12618104419007622332438) (lf 7231817306008113594376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244301)))) (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 53328528793629) (lf 1135014320561684532) (lf 53328528793629) (lf 53328528793629)) (node (lf 94905178124558541550665754) (lf 7084333445201925619756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 103363220307976) (lf 16846119067) (lf 16846119067))) (node (node (lf 9740205143286557491204) (lf 3162443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766215) (lf 131954482544752) (lf 11342766215) (lf 11342766215)) (node (lf 8523341871) (lf 1135009369001230394) (lf 8523341871) (lf 8523341871)) (node (lf 15504023753) (lf 96766553096206) (lf 15504023753) (lf 15504023753))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 846773498580074636) (lf 8486258964412544385052) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8486466154191170060422) (lf 1071955127001006092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 111830139851395718072385586) (lf 936838887815544864) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828746454143238280) (lf 963877533244899358) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 9298185919634883772444) (lf 1482805) (lf 1482805)) (node (lf 16040714439) (lf 12617441340) (lf 16040714439) (lf 16040714439)) (lf 16980598973))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 963877535526600768) (lf 303139) (lf 303139)) (node (lf 68723570860077) (lf 8265006130714777223212) (lf 68723570860077) (lf 68723570860077)) (node (lf 1576312651909808158) (lf 7674512144379207122956) (lf 1576312651909808158) (lf 1576312651909808158))) (node (node (lf 13490266249) (lf 3424599) (lf 13490266249) (lf 13490266249)) (node (lf 89462576903014139050622984) (lf 6641539518842936737816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738221944865) (lf 9298239993616737894484) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255299691) (lf 8781343814799604269076) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516071190675) (lf 878304192119652376) (lf 99516071190675) (lf 99516071190675)) (node (lf 131404458762415) (lf 9297933718055750565916) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614601) (lf 806234503185203220) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 1071965570347876384) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 1008913530189774888) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002839869819446395028) (lf 8486285987109820284958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609906966728) (lf 13288529990) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16980517089))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 1135017070347386952) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187741) (lf 8855247898978539700270) (lf 106115557187741) (lf 106115557187741)) (node (lf 8634112179769926238370) (lf 90169349013516) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1216014783430647814) (lf 3539301) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11879653513) (lf 783709906099617816) (lf 11879653513) (lf 11879653513)) (node (lf 565315) (lf 806225706286743560) (lf 565315) (lf 565315)) (node (lf 61029808201775) (lf 7305757411287486660628) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7822230220957885309060) (lf 774704907143184412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446959) (lf 7084387479601361141788) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695949) (lf 12013748250) (lf 1695949) (lf 1695949)) (node (lf 16443416757) (lf 7231970450385677025328) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093878293) (lf 1026927928967725100) (lf 4093878293) (lf 4093878293)) (node (lf 1564851) (lf 9298239963929923944478) (lf 1564851) (lf 1564851)) (node (lf 12544308434414017740820) (lf 7305541231908302716936) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 3408193) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 1026943873429831776) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 7084387492795500675124) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 81373390077966) (lf 1892455) (lf 1892455))) (node (node (lf 96766553849992) (lf 3424627) (lf 96766553849992) (lf 96766553849992)) (node (lf 4094009381) (lf 7822131141761518780444) (lf 4094009381) (lf 4094009381)) (node (lf 8412634141899923931268) (lf 806225706555179020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 202317723713584) (lf 10335027226) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 18143619768341) (lf 1026927927893983260) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 8265096193911231774748) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027432077) (lf 1112496871106445348) (lf 14027432077) (lf 14027432077)) (node (lf 8523833451) (lf 130854501072956) (lf 8523833451) (lf 8523833451))) (node (node (lf 2214846487) (lf 1026927929101942830) (lf 2214846487) (lf 2214846487)) (node (lf 4362543129) (lf 9297996775047603634216) (lf 4362543129) (lf 4362543129)) (node (lf 15101255893) (lf 738665108095631368) (lf 15101255893) (lf 15101255893)) (lf 3162383)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 954870335869190202) (lf 35736342732825) (lf 35736342732825)) (node (lf 9224227824150620029082) (lf 8855220876281263800364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389304349) (lf 8781532959386884407304) (lf 8389304349) (lf 8389304349))) (node (node (lf 9740205152083657170948) (lf 3293515) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745419399) (lf 139651063988344) (lf 11745419399) (lf 11745419399)) (node (lf 12953575583) (lf 8412616123096857378880) (lf 12953575583) (lf 12953575583)) (node (lf 16175112393) (lf 7305793436785970806798) (lf 16175112393) (lf 16175112393))) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719375) (lf 9371702679952213475356) (lf 3288719375) (lf 3288719375)) (node (lf 40136939708425) (lf 806234502782550030) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 936845484885409824) (lf 2007251) (lf 2007251))) (node (node (lf 1270046982769180699) (lf 1080971123556745246) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 93091568025198314593337380) (lf 1080949680529866780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843434569) (lf 936856486645727300) (lf 62127843434569) (lf 62127843434569)) (lf 8523833455))) (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 1080971125838446656) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 8265096202707324796972) (lf 68723839311925) (lf 68723839311925)) (node (lf 794705) (lf 7674539165976971395084) (lf 794705) (lf 794705))) (node (node (lf 1269899) (lf 3277149) (lf 1269899) (lf 1269899)) (node (lf 10920724719606218129416) (lf 8855148807692109463576) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 11806208975238779502624) (lf 9372081013107238862932) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040943843) (lf 882786895388737556) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 99516339658901) (lf 99516339658901)) (node (lf 855780697969049742) (lf 7084333436405832597532) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399365) (lf 1112503467102568468) (lf 14027399365) (lf 14027399365)) (node (lf 8121131061) (lf 7231916400593078714404) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946378261) (lf 1135014319756378152) (lf 1946378261) (lf 1946378261)) (node (lf 466967) (lf 9371729702649489375262) (lf 466967) (lf 466967)) (node (lf 14430150867) (lf 13959618640) (lf 14430150867) (lf 14430150867)) (lf 139654890127584))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 1035944475614822484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100906021045) (lf 8265006131814288850990) (lf 139100906021045) (lf 139100906021045)) (node (lf 1603345245797105732) (lf 7231970430594467725324) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 11745353871) (lf 3539303) (lf 11745353871) (lf 11745353871)) (node (lf 3959791651) (lf 7379562404179991855128) (lf 3959791651) (lf 3959791651)) (node (lf 1728707) (lf 882803942382665736) (lf 1728707) (lf 1728707)) (node (lf 132507192058031) (lf 7674728321559367811092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838725143) (lf 878297595318222876) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446953) (lf 8855274910680699322396) (lf 62126769446953) (lf 62126769446953)) (node (lf 1679499) (lf 135802302988320) (lf 1679499) (lf 1679499)) (node (lf 974951) (lf 107763951239216) (lf 974951) (lf 974951))) (node (node (lf 103914386186381) (lf 107213927415852) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564823) (lf 7379472340983537303592) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 7231763262812585050120) (lf 16443416773) (lf 16443416773)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 1135030264486920288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697948) (lf 8265042163909842763828) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13208400242012121219110) (lf 84671925010446) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 114361021612168) (lf 3375481) (lf 114361021612168) (lf 114361021612168)) (node (lf 26941055082509) (lf 8855148809891132719132) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630151028807) (lf 98415686189068) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194321) (lf 96767358402586) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330320810210796666888) (lf 107212853674012) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953460905) (lf 9371900838335818137628) (lf 12953460905) (lf 12953460905)) (node (lf 663631) (lf 12013830180) (lf 663631) (lf 663631)) (node (lf 16980599019) (lf 114362363281476) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080595983) (lf 1135014320159031342) (lf 2080595983) (lf 2080595983)) (node (lf 8120639513) (lf 8855337967672552390696) (lf 8120639513) (lf 8120639513)) (node (lf 15101255833) (lf 891787497707929608) (lf 15101255833) (lf 15101255833)) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 10625612834976808796184) (lf 1035935129162006586) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026805) (lf 7084360466799689891884) (lf 35738222026805) (lf 35738222026805)) (node (lf 191323345518620) (lf 130851011411976) (lf 191323345518620) (lf 191323345518620))) (node (node (lf 92919001325703) (lf 3244369) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384489) (lf 6198808653873847435288) (lf 1384489) (lf 1384489)) (node (lf 17114325179) (lf 9298059838636526469184) (lf 17114325179) (lf 17114325179)) (node (lf 131956832239816) (lf 108861181181966) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 46732801155093) (lf 3539327) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026184060943) (lf 7084324429206577840156) (lf 61026184060943) (lf 61026184060943)) (node (lf 1477224663142154248) (lf 936847138313863182) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2023635) (lf 12616957984) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 878296496611885096) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 1144000075715772444) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513271053890756686) (lf 13154312260) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114718399))) (node (node (node (lf 4630585349) (lf 3522857) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 954873081494143048) (lf 1351717) (lf 1351717)) (node (lf 33538661785629) (lf 9371900847131911159852) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843409) (lf 882782497342226444) (lf 1843409) (lf 1843409))) (node (node (lf 147337511141389) (lf 3211615) (lf 147337511141389) (lf 147337511141389)) (node (lf 11342766217) (lf 6420241640352802766872) (lf 11342766217) (lf 11342766217)) (node (lf 12953575613) (lf 1080987063925211232) (lf 12953575613) (lf 12953575613)) (node (lf 69826572574827) (lf 1071938082556870676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136316053) (lf 1035935126880305176) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 8412499009715336232988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13490495625) (lf 16577101844) (lf 13490495625) (lf 13490495625)) (node (lf 7852564565) (lf 7305793448880598712356) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888187405) (lf 837764098019508268) (lf 18143888187405) (lf 18143888187405)) (node (lf 319511) (lf 8265006123018195828766) (lf 319511) (lf 319511)) (node (lf 14430134419) (lf 15972810803) (lf 14430134419) (lf 14430134419)) (lf 139654084690112))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130211) (lf 1135023667417153620) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138605) (lf 900815591039369262) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789637) (lf 107761535320076) (lf 15369789637) (lf 15369789637))) (node (node (lf 14026924173) (lf 3375473) (lf 14026924173) (lf 14026924173)) (node (lf 1342130966160048162) (lf 8855446045267516456984) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 55531042021381) (lf 936847137911209992) (lf 55531042021381) (lf 55531042021381)) (node (lf 9372026984762366017710) (lf 108861583835156) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429659287) (lf 878307490923020316) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333678120) (lf 7379562406379015110684) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1695883) (lf 108863664209952) (lf 1695883) (lf 1695883)) (node (lf 2023639) (lf 114361021104176) (lf 2023639) (lf 2023639))) (node (node (lf 103364630364308) (lf 878300895061114926) (lf 103364630364308) (lf 103364630364308)) (node (lf 2023575) (lf 7379481348182792060968) (lf 2023575) (lf 2023575)) (node (lf 1098995421161226388) (lf 7674512142180183867400) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449))) (node (node (node (lf 13355901063) (lf 3260741) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855876) (lf 125357412778084) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1564735) (lf 9298023806540972556346) (lf 1564735) (lf 1564735)) (node (lf 15504007367) (lf 882783596853854222) (lf 15504007367) (lf 15504007367))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 6346436651858344083484) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768226848834) (lf 891789696731340812) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1974481) (lf 8781532969282489057306) (lf 1974481) (lf 1974481))) (node (node (lf 10330428900450345582600) (lf 878294296917508126) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 434227) (lf 8412724189696705167388) (lf 434227) (lf 434227)) (node (lf 7449731143) (lf 1112496871911751728) (lf 7449731143) (lf 7449731143)) (node (lf 17114816731) (lf 8781587036667273412678) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014032031887) (lf 900827139937992756) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526441) (lf 954855488033030184) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 7231862342004387381256) (lf 14295834777) (lf 14295834777)) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p38532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43be46d87dca1db186c875d0b511391ffe3ec8097920e1ffa04ac09700020252873c6ff0ada439a874c3d70995439e29b85aea0831bfc82050e58fd242ec114480191ea2002871c0ff0331438640990df920a21e2457c8fd115d43761468338882b0e2420a421fa0c2087c86dc813120a207a86cc6f50f6d20a64358828a1af15ac86ac6b90d6e1cb2859c0b52165434e2578224a1a30fe42654f7f89a6014c29f84ee91d715dc2c18f7e915323ac4544e9d8aee3a72867c16d028d433638a87210f253a762c28e9ca1971dec20a50c989b21cb2433c90710cd431e20084caa18b0e840a550c3920e22cc860c6390c3d21a646d88688fdb21ac3f650bf82da051285ec6f50f361b8a85dc8db104942e6426835ca16f2104482884aa16b241c45950b381b201c407c50b189a615c402c866909dd42be01c80bca15b213c45150ab8aaa153c34090a98df21b82163c2c70161429e05d87e30fca241448388130fb20654852c0090121428e01c8090a143051c230814aa0af06bc84480ff20ad206646d8818a13f102c0cb509d80a602c284dc78f0f221cb284cc0770a52143284bc5d9028d42562ec810b00ba051a849c38d071600d2848c2a904a1423e34085270a191b663e086d90f75213e461884ea11b22ec30d5053808a414a845c2d1030e02c2844c041037e02ea843c2851f0942162b880c88827017c27843ab8712114c1d683ab0826016c130810b0069420e029853f09e142063b487550d8e1e6283fc387026e0ff41d6507d8ed21e3283dc22f105d226644c854ca0f321ec44e5077808a41d605e90738b3626fe3f6886b1149256e3f380910fb723d43ed494f937e256c217894e937f10c422289bea05b0ffc0584915a05a2452838d007073141a609c81dc9fcb02cc05a80ad01dd157e8348fe50dfe157a837c5ab0c11157e2ab80b30abe02d42d7854501dd103e1c08193081d41b60d9906b8702103a834c63f1fc9419e05580eea0cb21b448bc9171229418e0fb8194a0c303fc0ca505fa0a202f282ec7f110f7241c43d505b8dee16ba82cc7e30175415e0ca90559f461f8a829c0bb09c641463f6886b1101413e268858100d6140c066904d910e23d43f9504b917a241444d50498b0201ac05f8fa5019921d643a88771225215647e8854a08f047c1cc4861922e2182182c26706091d963a98764a08b128419b503f8c86195a6f2c1bb1bc9214e24a90448f9f1f3c4298398a017055c2d885e6840f081c1cc4ff3a0160e627eecfdd1fe640fa822c28d06ca0cda821c55f0aae41062a185aea07f02cc733903d85e23d2280bc37f0e6e1d4c1f59016a077128c36c828d068140e625186e0a06f06240a54fb585620f0c7da883480571d241d740198056006480d83af08be09e242cc28320551f4e3e9885887330dfc1cc5035921a22a2819ce411c7e14547215031836e3baa817d02302f5203e1c3846307f21d241d647d18ea6203c3e889010ec540b648b88f6a0570fd480fc753203d40a680e82b49077239c41d502790e223ee47e88faa04b05f4811cff712010ec61c383b0a0431b6419d500d816e0e24806501f856a1d8c80ec83b11ce23fa80dc38707f20eb280cc3f50ea60dfc39b8247202f1d8c1cb8207a00a23e2101c20307ae081a80ac1b71c65404e11087e52023241c4104ea983763aa2807c7d310e93ffe7ff817c901b23f4406500d8926104a805d00902f123ae486880a8fab1f54475870ea0134014405500790de4016486885290b71f5442d83c2a00721c441cc8fd1071234648b88d0a00305e41e18fb510113ffe40688fd10e1239647388e49d4f071c7534ffd8e4a0f827f3c7750e59008601080191fcd3fee3a683ae9ff3145466d4ff78fa2203a7fac3890eb61e043964ff38a363fc628c8f72867b1d5c321833c9fdf0e1c1d543af870e0eba7f6c18901613fae79c8fe985e239527f3c54701613f9605a80b301e93f8e468891710113f8612582b09fbf234448b88349157245c4554fdd8166373c7edc2f11c05373e6e88dcd0a2a373a19ec4f90cf10cee19d83d506793f6611b829c9007236c4014fd78712105438d83e087530e1c1d44fd587121dec20c4be987e20fac5f44fd38712104a7e8c7470f253f3e1e18fb510d93eb62a680c11f5a223a7e6c4c909820f82751c5830aee3a8a43ec8f510f93e6602c8f988a1b13542864fcb80860bdc05e835b1f931f94483884c9f8f100c7ce4fc5920a21023e4c0bd0fce1f2443e84e49f871fa4423c8db116d1f2e3e588469067230c4194fc189420f82421c90710853efe18f80ce9f7b1fbc4154f9f9f3e210a417c043105e02f27ddc04b0552145c7dcc06901213ede358831905bd220e48288829f6b245c42d4fb380660094340850c9f6305cc1104faf90823eb648287e29f5701ac0674fa9819e3e9e2a482de9f4b1f8c3f7c9050fdd3e8e48288129f4320547cfc9070fe120be12a87e7026b23d4417412d825a04d401a4f9d8eba0a441f04f9b893e1e0420b426d8b26036212fc25f04da00d27ccc57109dd3e5e242821509713e563ad86db1f270a643454f918bda057c3054f8f8c8619627c6c0c303c93e2e1b880c3061d3e261f2837f049e10cc1cb42cd859a0af41f04cb98eae1d6465c4f8787ca107c2594f858c8619da634c355068e31a23b0c7530ec12b561f283ef15a9) (ReplayFast.packedGroup 6 0x6d607f81b520c5477e28183110cde1b828eed1af0179476e17891598d6208bc8ac51d985da42ba8e0c2ed238242ba8ebc65109c9475640388bea3a71ac440351d1853e024284bc05d212d44ce2c29132a36f00bc13c504d85ee0aa48db911e829f140c8268faa8293053c00d8148a39f42bc88490a2a39b1f948e5c2ed01794726306872ca38f01a401c87e30fce220c3ed887d0a06447c27284e3238b190c14286770e7e470e46988970cb147068de87e2a37f126c44851bd8d621fe28ddd109017546e617b8fbb236f442485751b5839a172c82951b390f61f6c8c4d189215d46c617890af0fc61fbc89c51af9f0e1f8a7c8c7eb0fc61f2c3f78f90a35b010c11780c11f5f3ebc7db51ab8b96138a8d4cf85234f1fc43f280bea34b1f0c8d051a38182466e3f6919aa3431f8c060519f8f821efc3ba87a0a33b127c3c087a0a3371ac426785831131466632c88cb111d44e62c39138a32f3ebc16f51958a7a13ba8aec58722b9464e07d8198a323133c403518f8ba2175c396518d9102462e3f680baa313011428b911f049613928c3c0530bb245ca870d0e12305461602a814ca30703fc0db8194a30305840b28034a2ff1fbc066481990321fd4066517d8fe20332870d0e10b6945ee11782dea2f31c9c3365177871e170c87c51758d0214228b9c53f09d945c603b8034a2df0a9c128516d8be6142a8b5d13509c945a60a3874d04de0ff47f751678a2e138a8b2c22f22c3458416f51639162186a8b0c8491131457e2678898a2bb018c7df513d847244f28adc8bd11a5456619282de923f1754396486590ca247a8abc1cd008203028aac6830dc119ae331866b0e5916d62e584e68203171c2f181010b69454e0078254a2a3230c368514b9f46452c0ca514f8b86186a8a6cfa30332452e00887f8a293042c0d15147807202ea8a2c7f90fc5450e2c786810dc1450603180cca27f163c285513d8cc219f4327513b80c644ca89cc063064a033a89bc063019d44ae0098898a24f164403e80d8a2430c5c0685107859602c2865c781093e105285ec31f1f55423e0fb908ba0c6421e00480cca08314c4286500b8d0214327f4c07d10ed3e46067800b05bd3e1e3f78f85862e3eaa486c317019d242e01c912a8f9301143e449078ebe3e42482c575224d23f62ba912080330fe400c48f58b26441a479c63f208123c635c90bc91df013c84548ed8eb2402a473c757210d23661748fe8919b1d5c7c246798eae19e233dc7570cf519d63ab86748cef1d5c33b44e3899e138a273c4cf09cd138626784e089cb133c27247638ea61d8a2f3c7590bcd1e663aa87988a0b134428244ff89a213fa281c4d10a050e5e1bf839687370dfc1cd450189a21402463c4811f0d22461c490ca90ef163c847410790ee041a432c87710c920fe43b883e902321dc408486b91fa22423e6c86b0f9921264358848903b21ac40e480590d620123fbc86b0fed201e4838806802b241c00a482d920e20b2446c8c71119232e47388cc9117239c44548bd921a23b23e2c90d0f89229e486890a912f24344654863921a218a0acc8f502b11f1e47a87c6910f23d444347f9920a1fe23e1c9050f85225648288d89127241445e470f91e61c3a448c8ef0e1d223e478870e8b6b229c2da454d912a153242ec8930a99201e448854c8ff7225c2a647f9911e15321e1c85d078505664038158820f1fec08347c58ff2041a00ac7c500291f363e680148f8f1f1c00a47c38f8600527d5c5811f55421602984eea107134c8415081816642127d9c48f2101104e269841297d30fd45f441a5816e06920d0c0b70341069e05b81a6835302dc0d4451189aa1442284c4d50a1109b605a826c81b302d406c4ad587e22b5220dc389083510661c484188f431d6c3d041a3816e068a2e0c4d70b81032605980c889db134c2764111871a04421d6c38707593e4e3ae8f928d171d743454f898e823e22287c4d50a1d142e26a850a8c9f136432744f389a613ca278c4d309e113be26984ee847b0e2c11e4f998b1e3eca2f6c75f0bd932e63a98cb891b7134c7cc48c191b6230289ac87b0fb144ce0fb80cc91bb0ca47ec48c391862372898c65f0cca1cb2120c241024544be2c983310dc144b6039807507c144ae851808f1f6b0fcc7da4fdf9fbe0ac2894c515008a44942ce51278072449a3f0c86b0fc1449e8909125913a448e3f280baa24314642ce511f80d2428a13fc5430c1109de13f801d04ed44763a28792a23707f41f05119801e0662475c57d11d543c616883e09ddb3bb40e290f09ddb390c0dc8eeca22f1f2c40d511591ee1d82877c31106b1217e1e1887710bd20564838814904b08a404a90ef1049444e017814aa223246c808c8fb0ec122ce80888b29f8f182c3548fc70d3d443e35486a70c921a2a886c4d30ada13b2885d10b1c7a06cc71a510b838e06ec77451098fb21f9648387e4a1bf134c02f84ee9f370e247cd48b7916e236c43f50a78072429a420d0df10813f267e4835ca20f1e7c19a86e2882f0e2424e84169c6707240e881bd1c6544164cf89c3069626ea881c389082d44061c7814a9027204c09289050ff943fe257835c91ab23f446a50f5802e43d287ec5b70e5923b6476870ea1f7066400782e2a1f301540e9810b029943de0128278a1eb009413a50f38f6a2caa878c1b11c6d)) (q (ReplayFast.packedGroup 6 0x1d743ad86dca6d700f49b4c06301214d9e03f850ca6cb016c0a247c9899e1f229b1c7ef1f554d8683191eaa0b7162c82d535f837606529aec1cd25f64d6e7e1861aa6b322749abc87b23554d562bb8806a6a701ac2815351a26e42ba941c1ad25054d3e0229304a69b211c311534b80d614029a4c4e3268f22dc30d5345937e167a89bc03900c644dc06690a3011e12340a983450506242a9a1c51525d94bee02092faa68301a4280533fa0f2138a830c04501751ff60b981ad01fe04943fe8fa320c1400e1f69002a0130e6c804817aa67b1ccc3b0533b806a424c14983e0a0070ad480184b882fb054c109817c9f831c9438d82991f811de63bb87790ad54ce606b8208a66f123c3cc5335802e009413e42e186320b82999c5150b354cc639b8762a65f1dc4835532d8ed21e62995c73b07de10dc82347d18e6a1f440bc5329890e12d2993c48509694c962b69084a64711bc83f531f8e6a4c4a20bc19b082d4c76242931987e21d8c98bd02709694c0697980cea5f3000405d5125a5ca23f211acf6d260208d4707491f85fe032241bc1c7224a4bb21e0c4a50f410ee605d8fa5255108d62bb8f6b0a260ee411a8069007e133c27284e325da171444e889b113e220c3ed850301221d5c321931d0e7e234c44b8659045e00543fc83850d6a22f21dcc513263200fc26784e509c646ac2e292f907821cfc034808f01220fcc41b8883077120de1f985030a02055498f43c18fb64c5a1dcc89b11fa201c8e986b30d6a1bbc47188e5101a05e41e083b9111d08d643e891e846708bc11a8233106d456e8ad88e690af20ec42b5321a52e452241bc2b1106e196298fc1791012234498ed1d311cd4c6e8d5931990fa4c5e44f92f6a62b1944337829f0d4120de44b8836a6271d8c81384b2a3f700ec8fd53118fb6247e44f92ec8bbb177448f530f83a64522986c0fb02954c2e2ba9309a60e26fc976530780724c160e380baa60744042cd517fa2fe1f5a980c53d1ecd4bfe0dd80baa34b0bc411791a4a5fb1f1c3f352fb839a02ea97cc89d25ef18dc2cd52f5a2fe226a977c63d03d615ec977859aa5e71fdc45252f18ff2226a977c89b0fde45028bec0ff22f94bb631e859aa2031f8445247c5802a1f141e14257905a005412b80fb220141ee178907aa5d701a48ddc03923754ba63748904a5cf08bc12a52e5910e227a971d0eb0c454b864df80bca5bf0d6c06892dd8fde212a163c187058d4b662c292d8a1af135486b52db8d0a0f8296cc1f101a14b5e01180b0a5ab0f2c1e38208a2ef1f64416887b04a245dc271505d807e160428b914120ba13928b4c05922d14ae63a692b8a5a70c64968d1510ff54b3e2be87f8a2071dec88152cd82da052a965c65111b5474e2bf91d2a593192439652c780aa15c491652c590be240a961c06b0b020332960c5eb0a154afe01f84e3011e4af62e190cea5770f6c1045169821643e48b49080a57309bc7f7522d8a7a48b293fc5d924fd4ade31785e10a15435e2c790d6a56b0c7c0685207834e481c0d152b3a55e138a93cc07724f13efe2c38fbea563172c8d592af916e4962956c7ef25514aae1f58762a5530c947d552a787b60ce2420c84109c94a961178014a54721fc44088030fc24a7e94f8124a5330124034851725314a8629891f6a53f0024047529d82e64a3a94dc6e90d514a668fd913523554a5e24e81a6a0c71fc440a9062a35701248d55295914e1e32949c1e704414a46031928f83e218e4910528da16a4962945c5c32513496490092878fee22ea942c2950cd208f2941c03b00c647ec3ec881520c14a060f59140a4ff1494276517d89a201ac0f5801522f949f601a927b852a193411e52798a6a47da93bc62d0d7e1fe293ac0fb247d49ce14f838f04a13eb617886b11f5943c615f90f0a4e306340c283e0a4df1f94844526da47e18e47d19162a4d7160c3fc526987fa0eb28f2d1e50181499e40288baa4cb1374519526381fe48fa930c333066a0f8292fc5e109fd4976209909d04d6052292dc5c324b318e430d4bdb86962f6a92bc10b034d49562b581a70f061052929c7d90fca451a32fc4ed09de197c8c75251871e0962927c7d5249b24243c6524b8dd21a9a924c2650069491e0f685830c5d49163348412a4870a7c354524183da415a91fc1ed032948f631a860a848309043e151bb837e46ec8fd50c58316431291dc335216548e635882dea46f01e403d83e08cd7017c2a9860f0c1a19ac279511b83fe446a91ac1a703fe2242919c6ab0ad548c60e380bb0fc648be3f79210a44f489c058522d8bb213b286dd0db044148ae0319200a45307ac40c8194a44f0b3c07a52258dc61a3437352238316060c1f05221a402487e110921da1761fd27f6c04f1fd9486e02880b1058603d290cc08107c1485e3f192158fde48062c29200a0c307ac830521381fe0492908c06b0b024802907c06b0b0207ac0d7920d819a3e9405d520b8cde1a92904c32501a1481e24e8890a40b02ec901c7e30fde48060f880cca3ff018c04751fda3ca02ea8fdc173011d47e68ae91d30fe147de2c7900a9f530c5c1178fa8a3eb1a0435151f3a0a216d28f8c8030fd147be342850ea3db0bdc05e51dd808a47728dac4cf236947ae2c281f701a147a60a2874f028d479e1fd8feea3cb414427251e3828a051c8f0c74f1fdd) (q (ReplayFast.packedGroup 6 0x48c87180fb03463bf223dd14907463bf430f861b0f12170c23d814d080e464aa1ec1e70c6a12bc114817328923b6287fc6e90e023d5c3e780df286e43fc451543b8606032287fc84f21fd031679380df0f9e1c047ab86e9286e228c42780c521ff50f487f40c58dd2037c7939437114a20a47bb863d018a1f3c02b87011eae03240d5915103da3bf40e981d71db23d9c34ec173095e08a2062cf2701be3ddc3808f570dd2153c2a980c5018e18f4a229447164a512c76c803b02e650ec1a894330d3a01f47b9543b9e4e18f43748229217650ea34eced900761ba458694331ee61a4c34e850ca8972bcc7939449a29207b477e5447838606cc76c91491df9511679380df1eee18f406380c50f9e1c047ab86e903ce035ca1b889d114a42d4414940d1ece3ec476c944303662c9459e83470449510ea218efc9f63070c7d8544380ae0e8c08590f9028a170c0b68619044e1e24a20c4a908f90b8635882e0a87f0c6437b8f7aa87b1bd418c8f7aa8772284a00543988060b4a3e7c7cf1e8600f43808f5705521ba479380df1eee18f4a198f730b2201f4286850b0bc250dc451889b109e224ca1c85770c5e07b40f38efd01b20c441ad835f05ea08343498f6703ae2c32a1cc59100fa142c2f0850d1eee18f43808f570dd217dc2bb862f03da079c77e80d906220d6c1af82f5041a08443498f6703ae2a7aa1bd4011eed50ce0348519286550d60f385e10c5d50461ed82d28f9f1f3c2a19410a867507c47e47cf8f9e3d0aa0bc3fd07511f3e28987011eae1ba46cf8d9b0b563ddc79382e9096300f415485a1113a228c44f882d109e1f6c1b093e90122025425884ad00160194033817304a209541e187410f9d45460d5822121a605cc7b381d91db143fe3808f570dd20b9c18190ff1ecd0b1e03e859101c6036c72f8f27282e50cc8a882c70dae14cc28642c79eee18ec3748f7b0af214d42cf89bf058d50cea0b870107ae0f6c19c941701ae0c440718f771e4e18ec06d8e5f00fa164405a84d50e023d5c37486d70a1a144428980a702c60bb42d08035113a08ac3f2884305ba02fc20381ab035e068477e5151a82e36746d09261282e0c440718f771e4e18ec03e85910dd23dec2bc86b10a6a167c28688a30cde4542a0bc0e31eee3c9c31d80db1cbe01f42c886e91b3a368406c9417286a50dc1f081ff1dfa06bc2bb94330b3d50de03e85910a6a1a14286543580fa16440fe81671dfa142c0d785130b4250ce44e87e5102a02ec001923ea82f01f40718f7701b614cc793863b1cbe0b1c3f2889d0dd24ffa163d41721123d0c76c8051058d4ab6956889aa8631ac42689354a29b102c358914ca85f05b411450eba1d6187aa16c563006950ae34b8276a2ff45fc04754299cbe0bcc7b3542783ce12a411250f7802e43daa12c57f27c5508e2c4852f284301dc28647ff918a1fdc066409381261ffc091541fa2020242a0ec51911fa440488f541b83d6506607f93e6a82f010ca0ac2f10179504e1768e5ea82318dc7bb454b8022152c0cc840b10361f2c1714199881606f40cc540f87f60ea2a06c1c921a5502e1d18274a81301f48fb54078fca501644e9400a603018c2bd83172602167aa01d34525f5500631b93ff8aee167a9fec5770b394fee02984f0a7f30fac1cd53f78702122442f53f5850a4fce3218678a7e307c482050a98b260cc485453ef8b2601f4343850ca1bf15b486f53ed8af216729f5c6af2331477e03587ef1106477c06753e9895e0d829f3c1b3032945ce026857122e54f9601f851b09c54ade44987ef0c7248040f88061256d4f8e0348502a7c31c542ef53df8c7e182a9eec56d0a4613b29edc1c72317187c8c588baa7b3043c2e0535ba0aa02ea1dbd35b017d05fe29390de82ef05fc1db8176a3df02048f7521980fe48629ebc57109d94f560558403031d4f4e84787e2a7a316242f653cf8bc205b43024fc78c16180c0af8fc70d520f1c055818ea003146c031857b0fc61f9c3f787db019e0334048939302a6123414183f3200113ce02c84f2a6074c0c04753cd8a8a4f2e0c4860aa793241c30153c780d2145c04753c580ce216a9e1c02f003a052a889c05b222609f29e0c2b1277f40743b153bd81860c2a998c39b200a23e499853bb848e3d0a9dcc8a10b3541ce83980baa76f070476c53b5a74e19729d9c1af20c14ec603e85910a1545d62c79174a75f0ddc35453ad8bee142a9d5c5ad0d514ea61bd86a8a74f225c47c53a58a36166a9d1c5790dd61672962c48125894d2e2c0934aa74315ec2cd539f85f603029cec7350ec54e6e09e813100694e6621c843f085a31ba60ecc1d272e2c6c20f8b1ea72f30742118429183d4106031917f0121309603e9040983b2c7460e843518494e069cb938327014e5e9c18e54a72b4e546198c23083e30aa9cad395184a10ac60f5395884a10dc60e5385827e4e129c9c51b007e023a9c8c57b019d4e3e37a86a8a30b0e1c1c69184a71b226c2ce508f9f461fbc2c2908ea71720cc12851fd808a47f29c4c16300694e1e33e86e0a70b1d3c1d75383a7063d4417d8f38a7070be417b8f3ca703396c17a8e4ea007120c1a5828320054dfe2bd80d0a6fb15ec2ce537b8e621e32955c73725554de63b6878ca6ef23ec471537590c224229b9c5470c114dc6022905f09c54dbe2ba859ca6db) (ReplayFast.packedGroup 6 0x516e1f5945ca6a716049a953f98e6e4fe2916c05d24594cbe245932ea4ff017493f50e3836e438a80dc46120354f5e231945aa70b01649eb44f38ae213ca991c3fd270944f63a493228d6f1adc89e42e38d620b8aa63d4c30b3953163e187d70121530e83c84e4a983151c35454bf893a52f60ae8208a977125419f54b9913a498a23dc47b274552de3638630a09718dc36086cb2802412c31854b58f8e1fcaa59c89f25ed52c644e92f6a5fb0e141c1804525fa418281cd0390db9502e02d940aa3e701148f992faa95f18dc2cf54ad899e414a840c059210152ae0b98122a10b14a484253258a764c92848c38306fe42429c9c06927254d669ac92eca95315d428c93e2a563070c958515791761fb497d5051a0a2455aa53c57b0fde4822a52d2710161528e3e789bf1f95528602291caa39b01148e6549f8b12142a7c3cf87113521167df800b1f6d04d609a8844a93b04bc01a52f78aee4bdaa4dc5c326e14a7e03e92a0a4c715dc97650c989ae4322846c1ad24c5201631e851b007e172c0b981c3211a1f84402929ea93314f48585213835a484aa4bc3430469437e29c866921bd52562f78508a59f134496753b98c3615dc42393b8a927161495b549182e62a7aa47c0530a5213b2a43c2a905d2018c01e9486a91b46ac0bc47ff83e2161431c87fea91715ec97654898b0a0332a43c0911f531f5c3f787d910863ea27d3c3171f4e2432910c2f701811b960f892208dbf116c8df455d8dca157436f548582160682774c1f71dd1520e39c9378a9031d041cc54738e7251ca885c0b7016638ce719910aa8ff1d3c09f926883c704dc0f1547d850e1b14466547b88761e3200cc74f027e0062a3cc73328ef0fd43b154758882093c1cb54738eda10bc3c6547187ee4e72a37c3f50ec951b643888fb0ec951ae1f88764a02340444874fff82a60fbc7ff9326a8d305540bc546787da4c4e39b9312a8cb0f9439e83970fa6244c3c654638e621d8aa30c2830561517e39e839890eb21d43c6545d8e6e0e5aa2dc3f928b31d247f741db826e076aa2bc15d0401515648b932ca8a71db483554518936106aa27c49b0dc5512e4369119922e1e627e2cfc51f46446416e543fa5e647aa98cc73126314d7e9af9055017d494e01c806324a60242a1bc3fb0e9a09ac1d751f78a5a47da8efc58123bd21a643487e8a0371d3c0a1901aa8630bc483a542b9f9a1ee20f1c0b70166078a9e2c00d019d46a617691a8818b1bfc06247ff8ffe18ba9d3c7f711890b862058199222e0b8296ec0d125ba0d728f6cf851ead3f2e0e380be858f07640a340c58dea3ddc0628e151ef63f2c1638e9b2256227444d87ef0e023d5c7df800d22a31ac49aa512b8dd250027e5cf771ef63dcc3749401286222726cfd3a70cad24162a38e148dab08bc7db4573808647b223dd1cd1139031637f80c51cbe1c047ab847b1ece0be485787e5113a1ba4a1b447b88f63b640628e5f25f61f9444e86e922a111ee23d82e7018a397c3808f57215e1f9444e87eb0f961fb437494011eee1bdc7bd8fb70d62160c895406580ca4f1223dc47b0daa15cc37487011eae031472f8f73283a3ddca2582ed287e0d6a2b9c0c51cbe1b542ad944b0e023d5c37482ed06b60c4418b85731d351b563808f5705523d0c1d1805b289d15ce03e80c51cbe1c047ab803901b2079c48281bb01761fac3f187cb1f464d7c00782ed1f6e3dec36a8572920b031472f80850e023d5c77e81d51e4e03e417681c70c7216b45924573818a397c0dd85728dab1c047ab829f05523d0ca0483a3285515ce0628e5f214e144ca04447b818a397ca2587011eae1ba41768d9f1e860e8c02d8fcb1dfa06eca27835b06220c5c18c8e9b1ef602d42c9847b1ee6135403e80d903ce429c2b985130ad61b5428645738b4e15ca23dc0c51cbe1ba4482847aa89f031472f80390e023d5c8e587e5113a1fac3e582ed0dd20a7c13a82770456009434b8fb7289e3dea7e5c05b0746031472f80390e023d5c8e587e5113a1f9c3ed87eb0f960bb437481d50216069c0a2814d080e0b847bd8fcb053e09d413b80250d2e513e37b91f71eee23f47b94fcb82da031472f87011eae0bb4a2580390dd20d6c04a808d062e144c03080691d363dcc2c9916c9b3f031472f80390e023d5c8e587e70fb61fac41982ed02261074a2586e91b3e366c1548fcb045e4b9c1b08315062609441f287410732214442d8065011a05c4793544d80fa00d2a25c84d0fca1c047ab80c523b2397aa24c39d059209d2a23c22f05c551163f7890ca8870bd49f453018c6e4c02a1ec7ef271b226ca005193921a1fbc9c640c58e023d5c0628e9b232645747bd86fb287944ee2c2913aa87b031474d87011eae464c0318f77287715ec48651938dd21fbc44d91518dfe50da87fc90d25ba0d6a85fc05728751f3e31e859e88f71bec7bb40c5818a1f3c77e40c58e023d5c793847b0356031431a86e903a6075c76c8f6702e612bc11490bb1142037ca1b47cf81be3c9c3808f5708f6031431a86e9286e229441481ed22a111ee79387011eae031431a86e90f9e015c06f9437113a229485a8097102a20a487f847b281a3ec47b38ed928860e8c0d993e7044203ec85f447b80ae03242a987011eae18d40f39447287a3d9c23d8ed9007605cc11484a90f5e11f423c838f080e)))) (q (q (ReplayFast.packedGroup 6 0x1ad49ac8001000601242818de10cde09dc270835f1c1e12bc175835d06221bd4370435f8b8630949ff81ed1bd509de0248de11146213c44e8867216a1aec11f865109be09dc70784af05d60d7c1ae828505b63e3c39c8741089109de6728057060607641d180c904ee4cd431e82c90c3654540d98deaa6b3226c441889d10f615d411f84e509c61cfcaa1806f26b23e3c27f5359913a21ec27284e30e7e339c671823f2a8130969ac93e71849550e44e887b09ca138c39f889b110615d46738ce3047e1404aa0c5b1233154fe44e8e190ce7133c339525783a6495a612cde127fe37aa467d2f10b391e5e26792f08da7164461246738aea201a338c31301f10c7601f93a3113a21ec27284e30e7e227c3ed889b1106228c46186eb0af24e4c9f193410ce219cc32c817502e216c446488cf10be4fac3ea831d0f2e1b4aa9ec18b08093e3e7c788cd11a22322966c22101f64b32189c0db062554ee3c987b88627343418954ef8f2a1b9a0c3c18729dd53ce7d193e6a20f01442a3910686270c4ca7952a787ae4a9aa9cc437202d04360868034aa6f4074159553580064f9a189c0db062554ce2bc85751f0154c62ce90ada15a0d6a9f4d01d0ec90c4e2a68e45062621f494dc89f24c50c4e72a83131c9e012c2a684e50ca24fa494d95308303013c0c08109028d4a6e72a8e451c9e3424038826d06220ccc19a830911b2498c451884f0a8e49c45d48ac504220d641ae829f25354fa62a683131c9e4fa472a95319cd64e8c44e88432a4b08bc46c8fb6a7d315341898e4f0096138c2e184e50ca254947328e450aea18ec931889d113620542a393e929930afc34186a4a7d3151c44988831a1239149f482d10156446c71c95012833178430353e98a8e164c6848e4500e254bc718908d1c7248ec35286070cde497a256c6e929810c4e1658e550a9a0c4c73593a31146230c44e887b0dd65494732857500e2151ca978e310092139432886a50cde1b42189c0511a1201c41898333066a0b2ca52435f85d64fa218ac4ad03e6089408e82268627164c7228d0900e2153413681e70596498c44e88150a8e54bca648e31283238e20b7c4cf25e2498a0acc4ad06bd03f61898315078501b607e806d02de17940ac552f8a8e3fb2a96c1d5034d54ae1a8834717c554a63ca87b8a9df0e849b254a58a8e52920b0c16129dd549e0f694f4aa4b036c2c880710a9a395493c85351cd614342bc86eb274619bca91c8a32a43230c36852db8a6a23bc96d850caa3f126c19c46d18d621b42a87c02f04e953d60d890d299c333848938497094a1eea670c4a3092a1eea66eccdd19c2145c6d44cdd8a36145466e45118b2214422a6c54d29ea543ca8e48b3845222cc311551d9efa145c70e551b801e04a2a8cc1d30216015c1d190bf028a154c0c5930f01a65452a8bc1b30c35542688d86832a1154560858057016a15442a98035261e08dc88d55138ca216d2a87c0db2a1d5446938860aaa1f53d4733550d809e062408581d5028d542e15f86830d4d458e31c81c30b96458aa84d11b01ae3f62a81c5932a05541e181940aaa0b04340d4550381b60b2ca6454f58a2a146c2a694f51c3153e62e1816d0c0d53d606d85150a9a3992a64c07100a202c4165807124760ccc969c6831fb148ee0c69271223648ea2a6d4c929ea03e42c8851300fa1434342866f0a161784a04854c902705cc84681ad01fe204a2a6cf311f06133c358854d1e0a07b47c1858329f115362678f830d62160c79892d30dd218e4a7c926b0a9a079c45888c101b218b419c8795092a126c3dc88950f123b840e1861ea5a73e0c35892d31ebd54060f6862ea5a7160c96954fb838653eaa7fc10b03a6051aa7ec10b03aa4d92a7dc5cb24b153e62a688c129ef18e431754f5a99253ce06d8e66a99353cc28d8e070a361644289807d0a1a19bca048dfb2992387aa79c0db29e63952a78d4f10b3d53ce289859101b601f4286866f2812391473594c98af21bac3588319299153c69aa889c8da30c6436854ef893a067c102489583a65212425c8951095532636894c920f13a9e0e681bb1d4d49261399248a36f006c8db51d180c2474487b54d583ca53540f053478376187a288c75d0ebe01f42884eb583a2073475a50518b964d1c8d54ddb9bb641448d554eda5c21672a75c75d0a2148e61179238a9d3071c92c54e78afe4d0291ac10b246a4522a72d4c324c5538e2bb87f8a2270e8c889827729c305b414f8094a9bf1ac493554dd83da065a434c38d0712069a223c0c110d2111aa6dc63f0b5d4ffe08581d500b60e8c0a651c98c1e472283cc63b27fd168627190790b4153669a280baa9af007c0198274a9ab042c0d454d38e9a3fbaa68c75f02ce0f82a67c475033611f2a66c75d0d41532e28d9308a993225444d547b874609da825c9bf0f9d15262a4904aa29b06f48a6500987d240228d2c043234945f62c0917ca63f0fc498f465f8a7a197a914c1b32451438602490e09f530ba47d454678e7251ea9f8c35728cd3ffe1088ffe85c30bac170535f83764d7a9ccc58527e14e5e9cc9396a68715d49a147d187ee1f4298ec731263945a68b484f2a4db06cc93651ad85da46b2080c4d10201424601e9090a8eb1ce4a3a454b8026152aa2ec7330ec51ff601d87fca673128499c4107870a041a2dac0490b69) (q (ReplayFast.packedGroup 6 0x482a415c1530fa120962e581b70c35208e94f8e1890370c6435891648ce30e7c202454d8d624b421afc8e71fc65232189c7db1106219a152c6ad27d5025624a833880cf153418980670ce23d7c04a8f3082b3042401a40959c3a00fc0ac8f4905520a9477080550c7202547b684af03924acc2e1835f1e0a042c0e9814702da20921afc63903da549c4108823102a1f6c85293e6812b0a947708055055200fc0ec835f1e0a042c174822f22ee08bc17482a9007e133c04a8fbb02da3df40a2929f071e3e0c12894df10550d7e0ec863900aa00fc0f681b32566170c40d87d90fba205485d93e706be088240dc1d905520254048816d001600240a493e7071e206c174938a86bf03ec86742a5855205cc04a87d90fae20b4421887b055200fc26782e9045e3edc1288f83253e3df403487c30232138a0accdb91b6a00fc05a805725623b8431c835f1eda12bc0e492b30b860564782810b03a643e40a383a102da08a4410882310f61f6c95f806100d254547be80c909aa0a920acd527104220540ac435f9b7236d401f951906be30947828879001207b4a79421f83da087a612c03f06be44d4048808f053e05b446148c9899e1fe2461c1d90746541c0179364901700fc0b991ab0b96070c95147598746076402b8149029a05b40178095053e541a1afc4e509c619442e1835e80cf0c4c2a680670ce119ce473828502ea3f7a319c6e90f7d12c68d585cb03864d3443f40fd8f061062033c06701fa3c649318f63099e12aea6f889a881307b431840fd80ce3c64703831d24c601a42ba803f113a226c44f887b11061f6c27293e301221944337829f01f90c7694f8f5c854b098401a41b18362056620594dc80df01a42ba803f113a226c44f887b11061f6c9f284e527c64714048406780ce01bc0ac8f11054a4e8c79a831d253e3cb218ecf11054a4e8c79a8593055200fc05a85751f7650cc9d287d90fae1ba431a887b11064f94272934127c6170c32885e10cde03f4302840305a60f6c1ea833300f60a2c0c780d90dc201542b1803502160812152c89f0fb63eec796803f05520244030889b099e4a84a6f8f3482b3019c03792f702b23cb403e803f113a228c43d884f11864f9427291ab0b923af415286eb08110a962e1865106be3c7c11f82a50af20c72152c2a51e59056697b8575007e227444f815910f61f6c78f93e509ca46ac18185c30ca2444c75e4409a5423cd218ec3190da20bac1ad93f50c86470a152d29f1e690566034823f1ac6359c01f889d1146226c44f887b109e220c3ed93e509ca4d049f1939301221cfc321815507e60a9433986590dd6232442d84ab0891019e037880b00cd03f637a86a080cf498c01f889d1146226c44f887b109e224c3ed93e501fa01f403382a9012a02440b68173001600240ac86eb063a205441688430b8601f41748251071e052487c81ab03b248fc9508c24863b4a847724159905a0aa4174909106c2084410e857709621d543ac863280cf01f444e887b27ca00fc272873f099e171403386eb25423d32033cd791aea227c3ed889b1146213c44e94df26aa464435986b5012a024438788bd02ea05c4033815910bd03f644e887b27ca00fc272873f113e1f6c421882d099e0c748a882a91f76194c0ba817102e602446d58daf0016019c2e2935505d21ad412887d50e1e22f4428885f01fa0e6420482dc863b00fc44e887b09ca4f9439f889f0fb6226c4418d751af23d1c18e8672a333114c7b7519185524a7c7a65151a72602541548f4690cf4d049e79392901701bc4059263100a219c44e887b27ca170c45288291136015c8a8916f899e537a8a8cf6f1dca12bc31d9527039245447844867900a219a612cf091df20bac7db480b80de498c01f823f0d76226c441889f0fb6227443d84e527ca1cfc33985c3114a20a4402805710163094257863b2a4e4a7c76f916f1e05202e402880aa2df07248a8c1d30216433c1144c259ed601f4229415981fa0562433c89d10f64f9401f84e50e7e19442e1823f099e0d7c69c8d3d0b8a4d5435986b52331202e44e887b27ca00fc272873f0ca2170c44f87db1136220c35d823f06060d7c8e8867325423b7a33ec40b03622d3a339c57500d24f8c048864f854a3e3a280c1b10451114e9508f6a80df33a40378dfa8723308480b8c4480df01bc267850124c6380c02584cf113a229443d882909ca138c32886530caa170c8d585c5108620b485a935505d208bc31e8ce719c61aac35a88bd10d6202c48784531c1e12bc0e4940d0452054c0bd839122dd114e6f0863d19ca107422986731bd5114e0ec82e9045e015408590f9028e0e3c1cf83a502da094443385530c1a183c064872d08a619f432788950476446a433c10b034e4c3c20381e705ba0d2c113467383661e3430f41e9854e07a40bd435f80ae0c0c1af406f899e01bc280ce1f09c34e8c26fd1511139112618c82eb06b901be94f806e86bf07641d1814d005e09f213bc1170f8501be9318e190aea164c672889d1136220c44982770dd201bc00080490a06378433791910d561b8436e80d70f2a18ec31881ed1bd65464865889480df220c43d85750d76339c671823f09ca138c39f86730d661ad432c88c90faa16c428084ff00de3e3a13bc89b1106228c427889d10f6205470c85750b261aeca9f86ab0d66) (ReplayFast.packedGroup 6 0x5552aafc3a3281600bc0c48144aa7f3c7c16782e72a7e55761788f10aab755547418e95059e071c8fe865126ce553aaacc651053e4d9aaabc2f11e79555605c80f0aaa7187c203878908f14fb637486f927da3a926bacd791aea44dc7015551a5ee3a82aa7c2f11d1105661158158a417482c9a9554da696189c961554baa8201d4887554989321b8aa9dc0772a5d0cae195953aaa8f13241be53cb8c6a151c9e5554583aa45229acc04526b1550e1c3838b04e955063ae86a6aa7f502c01280a4aa770cbc1f05533a91626fe4df934eaa4b3eac3629352aa43194491dc5432475547616686a8aa33150c8c847c9808a02f43f387db0a864dc42e187c90ca246427f1c3871fc5220602293670746502c328802f09ca4d94440816d0fc247faa8ac52d0b5d237603e82b90d122372a81c70129c953f638086a0a9e73f343df52d380f64b4aa73c7010d515396263837ca3af21ec8eb4135826a4b9aa70c7110e361d6ca9d54c98aaa42a28d0d4df03a24682a5cc52b0a19526e6d3851719bd4f061fa93c0a8f70f54345542585fa0df243fc87f100604aa9fec66d0d494fae3a69268a79f01dc2875393864e02ea8bfc06322fd4e2e3ad855c803b00bc00e814ca26f1f643f89136a3eb14b48fa536fa15e44248ff536785fa51ea9adc75b0f7d223e472888e864f161c03187e30fce1fbc3ed80cd019e0c9c047534d8f2a1ef2951c7010b1e1a049a6936725460b329acc587064a3e467c880bca69b1c04959533f8f7e1f04970c77509461e828e4d1c903514b6e307872ca5a34cfc2ce52cd92161d1435452b38d021a9a951c32f0f3e1572485c6a90d4e1924336432782a61234193890a9f8b1a0435041b9881606e47e291a0a47b062c2ed860a9b8337040f692cca4771bfc35451c78f1218443e084a9045146e61d194fca3231bfc31f9190863b071c8604067863a019c7af40a58312441a033c06705da019c02280bd0fc60c74052929f1f06133c358926b1f05114624984511121219e433835aa23f145c88f427784ee023a862c05b218942ce32891f2814b029418e80672a3a38747be90b31f060bb46db8db3008a15fc8dc90af26e21f8c3f3888310fa5094a7384e50c8616c439f93eb119142ce7be91b9008a1aec8e5857d238d029618e80a51e6111ee88d9126814b0294033831d08f60624859447b863a4a7c7c1806700e202e4883847aa39b06bc9ad8dc0a367136411c80348b2f17b430340a5863a019c05c80a51f06165c18e80671e6201c4a9790b39dc2402e84487e91753211ca7d4ac58d5e1fe22cbc2cb08f73d242b987eb0f965492052c31d1efa15f42a380a500ce0c74798900b1e9215cc3f488470fd620cc17b8071008a11ec973829f2a5e53ec770447b9e6215cc3f4884709ba53a2052c067063a3cc48058f490ae61f9c43e87e31f460bdc2c98db91b6a011405c84cf26e2139432880a503123b848468f05299248ea052c6511e62402c7a485730fd6213c17b859301720294859831106122ea4562821108f60d62052c5c31e62402c7a485730fc63e8c17b8db91b6a02e40f3938f057e0b4488d8f05035e415c2cb8dc11dc203ec06b80a5167230440a5846b061d402e6dc8db51e6201c4883950303123c149208ee09b8306bc91f45979f4606bc3fc82db29b911ee14f938e863b11ec28d85971c0e019c23d85130b2e0c746e084cf008a1644038850b0bc23d8c78c85790c76071c05d87e30fca224c44e927720f137062cb847b104714547ae431d88f6145418e859788f6145428d91b30dd6165c4118e1e8b2f47342c8847b0a2601c428585eb0bc246cc37585110b2e16643748067008a402c6e08f3523961f8c3f48893108e071ca7d862f0c3e3b9431681e70f124b6c3ca9127092a1ee28e8c7450cd9402e2c8807120154736033804508f614548d986eb1f02472c3f488470fc63e8c3f588330a2601c479691cd1e8e0bdca7494fb09ba3b7c973829f2a5d24563b289150f3147367968db11b5a01c4883950303123c0c8468edea38b19bc8e1d1c5239546f61ce8404a367019c05c80f900ce0bb48d98067008a02f43f2889d238615e4033847b2366011405e87e5113a46f48e185130b2201c4286866f238b54843f551c3a0f23cd28dec47b0a2a019c02280bd236654cc7c087e3099e46f28d9c47b0a2a019c02282ed017a1f9444e929f20f23cb28c8c60b29c21aa28a8d2e126dd0c4e02280bd26e21f8c3f385c3062501be44e889f236601ba23dd15108f6019c8c88f191c0e3d8c2bc9308a323381c18e930b1e3145de17b8f46a2cb18dc83b515180ce0bb489ac045017a444e3f294b0a19f15dc9844fe387f20f827efd49b0c1511ee03380451fbe019c23d8533008a3f8c86786e90dd63cd42bb863b29ca41dc32882f70d520b2c7a650cf80ce4ff48e6889c9fc74a7c23dc06708f601147efcf19038e3f7c05d4fc785964e3a23dc067008a3f8c7e3847b1f013f1e7f195331f8e019a852c5e10c053f1e022854705da02f49b890770fce1f942e1863510fa227427293a326de19446e086e9247a06247e34fe380ce01147f1857500ce01142a382ed017a4dc483b87e70b8618d443e84e50dea19443058189030a42469ea86a89fc73cb48e58fdf8fca52e26d7c63b20ed36ae0079160984b537c43c43a78bb60e9c0a54867853e))) (q (ReplayFast.packedGroup 6 0x36be7988313862636bc7d6c57f09a24bc49a14ec38f123ac63ca87b69b5f3ac46d783129d630c4c4df8ebd0a2a46d2189c3130482380472f4e298a7a539a189c241062655e47144e3b8c7a500a714c0e11c023852189c24101c20c4c6fa8e01858a376e3808dca8627090475e82c5039a4ba41894dcb8cd214f43544313a5f61f8c4418f27295219a433795888483038412083131b963b0c7878e01237639326e5c0e10a2a376c6e58e291c7601a435e4ddb937e14548da8eb08627090426d8fad1bb60c4c12080e11ba601a428a8e310d7b1af48fd53118a2a498c94dc0690a2a227444d889f10f6220c3ed84e529524c540484ddb862609046d7ce270a2a15fc98d431384820c4c17885150afe36ba35ec7db25350c4e120831301c255a407085151bb50c4e17885150afe41dc31a8312848309047a480e11c06146403486bd1c5238ec0b9803b2622023a35ed5791e210906ac282412a9e1af4ac6c2f11c89562e14f95028d7b553c7228519007a15fc26880bd29da1f8c3f6888329521af444c55898a7a1a8aaa7d5790a3201a498891fb1c614c4628c857f2621090679882411ccd40f61b380d89b9b23ec99e44eb83da553c84642419dc23734ac2903d02e6071c01e80690afe134435d80c10fc61f9c44187db100247ec0468513053e090407d84d309ea038405a87012a821aa4353910f0cde0f6c1e4807b052a14140c780350bc213ac30355878c76538aac2c0e11ba603846f095711bf53b0684d87c09b9b3b042bf8dcd00d23ddc28c95851c5a38fc0b99311011d561628c95791d6e444c97d55798a3215fc9844dcd81c237d46e695711bb9490e3289242a377145c9754fad81ba1b226fcc2ef2af11b267bb91bb1bf2399c08980690a2e012c2bf84d11e6236cc6db9307038e47f482987e30fce195432985c51106224c3ed93e3011e024446486c902e2090c35787c30e1e18e420481069bf3012c0708df91ba2071c2bf84d11f5946ee7bb95830a2e01a48dd558381c23872ac0c7e9108e49628ddcf311cce46ec770557f89a2537aabec4d12ade4c1aabdc10b2a5955e620582e2aaef19bc14f86a6aaeb0fd4158556daada4232ab9c4d300a6424aab8c4d1211255bea6f87e2a29b453444d54e383da06bc2c191cd017600443f187e51126538c44e86310d7e41e29cfc043273d4bc635892f0aadb540440e88c4aad726f412689ceaacf011c0e0839502450b8e11782e2aaaf0e5412c4ec19d8238b40238e4a9d83010c0208ec0aaab34fc69d83e099eb33d467983e0aaa30144aa1554f902a22fc31852398a8e1a9a420c04b108248e2aa6c803106154fe23e94cf03b93aa60e88ea8aa670bc46bb55199aca35a41f055159ff611d24dfc9bf26850f0e0ae8204872722f41c983c2a93f003c12c53fd8eba1c4438e93fca7db093480b4ffd8e363ff29c9c437165d4dbeaa0910e9bcb071c6f25253a36a3aea8fad1b51bbd4626235814a85830bccaab42b985820ae41f0508783d6421c9f3513783a2071c78f452f80ee14bca4f4d3d8aea4cca68ed33b052e0f823e4c3c91a3901be2ba93a50aea011444e889b113e1f9443d87db231201bc27284e311921cfc2e282a4846708cc07687c89a730bcc7b647c98f9208cc69c91b51d7a54cc7704d399cde34e40768ea09a733a0c0df82cf21121f948fe889d0ca2151c9f686a884671f24a8a87c92a320114267834300c6555469c936f215e4dc43f187e70fde1f6c43e809109ca0fcc39f823300c6480475e4d39a36a1c0c1a18ebd038e34f469c804523fa494c05d865104960a7c3f29393226e3b942c091f51dbd54667378dd910163a0a119c23304ed54568da8de0a7bf1624a8a509f83d6427a9e5c58911e5482e2e190018a864f7a68ec3c70681346e43588e30ddd0c4e2ba83129103346c68e872c8f9322043e4900101da0b3c02280bd26e21f8c3f387e50b86220c43e889d09ca19449e585472a5e01dc9058f7ca6b30b3ca9d52fd8fde220caa6517f8d624d62800c7c9110203b47509001059e011405e87e30fce1f94441887d113a13949f686510a8e54bc351806100ee19bc2818e9ea00315e42ba8ea51aeb49e474f47c9910235d480087c9008a02f43f187ef1bf6150c2c2920100d638642c492b6a00335d444090011c3a37ec2bd8daea003044c02290af00c61f8c3f792011ac63cc46b390009aeb22046ec917f1aea011406087e710fa138c2e184e50ca21f6ca8c517f838e3a0a6bac045017a1f9444e955091030bcc6ba88812a7e0d0c74a917f01da383a8bfcd8b1b1e0b9c02281c723fa02ec92986510fca0a7c1258f3d226e4e4c87b858123313f6e2c2917e9aeb35d4076953e9aeb35d41628fdb110235d414f82c52a9e071c9294d798fd2211c8604d759102559c7ed83432a7e2204381956b008a133c03181c725fa47f405d92530ca21f941258d751af24e4c2c08f4d23ea3d1aab5c0451bb2071c8fe80bb0ca21f9c9b387db1d12092c04880090a862c1c0ea91cd1ced220678f953f01da2202ab4c2f11bdd22067418881035637ec92991fd053e194412593671e21220644082c52ab9556e0dd8eee91033a0c1738dfb11025572a9fd5552ab654fcab495331ed94f2e9e593a0aad30b3ca9982f11e92559e9b38651038e47f2ab2c1892371558e29a850aaac30bc47a3553faa7e) (q (ReplayFast.packedGroup 6 0x6ac5d48d511a8a34bc31e8c491b5e186a624c061116222d47d187db2836345c038807d19aa35c45b0c51923f519f66c68c490ee635941a183cf078a132c5d4859501ee034c33e4aa7954e084c1058b60954f2b641078aa68cfb12bc392871907120e1c175867d0186453a33ec389071a068433e8d4e98931dcc6b284af06860f3c1e284cb17520f441c4838700e20cdc69182eb062e45c46288c490852030c59b5171879e0f1426587250e320e241c3914f8f264e5266dccdb055235c2402c5d923091dce6c18773100a35926a4c0b329c52ea605984d300b2424a402c8051a452a962ec9384900b15ec4028aa5035e2ea48ed80ba97532a9440281af27a52a965528ba900d620142bd92031a9e02fc0d590a299a314541194aa5900a0b9c6688ce5154a54ca668c0b90b2a02140784ba99a9e2ea440290a31a9233443f14d498356451c6724ba9900a2ea43f18d4f016e428c0d580bb017e00dc02182e722e22a946b84ba98fde480440283d1079e0f141e98061000236b46a781c7016e02ecab995930fd236745d49554900b342405988051a9201348b8921500d636b26a4c80519a348540318ce4900b3424977889b116255dc40290a31a9d20160d5857b0c7a522c289880519a24e946a4925b27092016a4585130c7a06ac0e98805229e4e12402c3d1079e0f141e995551b3a2014672557781ce3422aabc22f2aa3011caab52efa5de3422a71c04d22e14bbea718d3b01ce3394977851b258e3672a71c0b30af603fca71922919ca01ac02691711b59538e94187fd0a26146c2e193851b39532e117804722f9476e00080032451428e1e783d307120e347fcc2090341351e6a380cc9b2748046a3c7ef1136522a679c2f1215d33ae3f587cb23b52a9616195508ee71dcc6b24aa38fc61f9c44187db0a7a140cabb90a2915f146c7fc47739b06566c551410383da18ec2bb803929c647340d78011020a040c8a387e30fd21f947d188930ff242ec44e94dd2a0218c43b9822524c612043cc8519123622bc2f34aa3879e0f4c102857701c202d41c5838d154603746a38aa509aa01f48938035066201746758cf319a2532c6a44ceb89aa02d41c5838d00fa00d402e803701c206cc0f68ceb1b2633f428d959e9b27135431d85772612144cacc4ceb8c7633aca718cca9a8f03740708ce50aee14649848d08954b18ec2bb838719b634046a59309038e451c28d87e30fd2364c7d190bb00ba17646e04aa381c22a8c6678cd103da415c06e8cca9547037407083d3078a063c31d857707120e1c0ee959d1042227445f92630a261464aca81ed19e634a4753959702e6351c1148aa3083e2a92acec3d1079e0f141e987e5102a567467a908d19dd56866d79258ab37360c0708ce51b06566c2bb930901ba3422acfd2f7113602d41c5838d09aa01f401a805d00aa33f426785312812537c687559b816a0e2c1c6959b2b3e146428d8dad09aa01f401a805d1b39567e0708ce4ab37037468480e107a60f140c785130c7615dc1c4838d038e565c0f281a110d2079c2b095992b3a1fa442394e90b86566aaced089260e333aaccc0b507160e349d8807d0bc200d43178037224622faacbc1c701c20f4c1e2818f0a2618ec2bb9599199e42249ae87e30fd2170c449884721821e24acd93b1286a565aacdc5130e560f4c2cb5599838e03841e983c5031e144c31d85770e56451c28c87e30fd2224c85d884729d243042e187892b2a079c2cb959787120e1c893836306d211d2acac62f1f6217849d88d30a0e70104839517187160e3426a9170a9671f6ca59559389aa0e2c1c6804f22e156460389572ab1f0f94053c41f20e2231a04ec09d014e424a436c73d0eda21c4436885510c20e64835811303220772ac4c0ff2451560e0d79582ab0b1f8c9a755839f4649ac008923eaa5b042c208952ca50b1644292807d0a1a176402e84f10c92135405a810b250a00d2825d04b260d55e61b69126a52742243f490bb037e4a4aab8c74d0e5955be110862f2ad3224c40f554f913a54a685a94faa8830e3ca20531ba13654a43165315802649aa859d0b329cd468688d83e1065a0362120c0e102de37ec12085190afe134435888c9900e52c2120cf3102df03740b78241234203844648c250cd2380c988c2f109a255bc7e551a182de560c0708e15137e23260708dd289bf0bcc8d0416f91920904963857f09a205bc28c84df25d905be0b78f76a5e319a4612c05d0bb214f427848c9a5d61ac42bf84d125e2399a364c2c50cd24d9a0b7c0dd02de232435884db048215fc2688c2525e21b247264c25807e145c26882c526ce194461284e4a5e3451498348c981ba23240b7c6b10a2e15fc0b748c98d6215fc7b68e6703a2418446487e2a5d715fc28c91d325d94ba628a92b0a4a723e43b051f5807e4c423cbc6b10f2d474e44e91bb89a2474a709c651053e53f26efc5191be91af603485190d7937462e193849b5f170c29e93848483037412043138f121eda120c3131b5e38bc0708dd11c86090494c8e5c848338041204daf862609046d78e1301c2377c8fa851321664ba2709cdaf062615fc28b92530d6213440e3914520c136be120831301c236bc7008e129b5f090416283132376144c6d78ed70cd2539a6d7d5711b5d4ba616294e6a377090416283132376376c76b51bba5d6) (ReplayFast.packedGroup 6 0x70c0359288a17b15d48a790bca2433c7c7b58e0f00d214642ce8f6723ae396c2b8857525da227c3ed91fb2241475e7b591371e3e475c7d48e0ea3af3c7c8eb8ed121121f8c3f791e724223a528f3d0890fc61fa4423859d1ece15d471d86e90fda14fc0298d911b1e362c6c680e100e23d443758f6f2a164b3c860877302021aac39d876b0b8623d43c69083294a243c3288669053e21ac79e9383046220ba8ebc59d1ece3c7c29f8053017217640c4908323ae07840a3814900461d34058925d23cd475e2ce8f670bb2420c0c4853f00a615d4085814b0e9a475c79e8fef0086181c1fd80bb0bc23fb43f187e500c2220c44e85050f9e19bc92551d78b3a3d9c2ec91998cd2420a890d22d1da116768eb8e5b1e3e16744df8f6a8b3b4484707851b0b2a16748eb8e5b046613d403e91992242383c97ac51b0957133c25592f6a413018c1929390a3af3c7c31d91211c1e3c7c2ca859d0a36037474a93a111361fbc890922b1c1d44862ca8cdb1d2a475c7a8920911361fbc2bd8f1f03e244828ebd1d70b2a336c11980e71cb5482697b91d78b2a336c74a857b0a2a3dac93c8f6f1e3e07c48eb87f12411475e28a8f6b23ae3d44167953b1da254a478f51d78a2a3dac93c8f6f0b2a336c74a857b0dd63c7c0f8907925e64ad27e2c57b00c64bd49d2414f8dc61b74188866f029d16767a88f6d00ce3a542ce91d71ed516767a88f6d00ce3a5428d803f26664e8c7b7857b0b3a1ba4031943b0fe21fcc43d87db09ca0244328829f1f894cce031857b288a226a8ebc0630a3600fcabb94a923ae227444d889f10f61fbc3ed84e509c64e4485e8fbb0e7e0c6c7c751d7807e146cabb94a90cde15ec9a0933311fa189c374914120821fc414f91d70d4155de0318889110e1f843fb889f01224e441a688fc9f4b48047d29306a3b716143f787f9001a480286dd08d0c7606b40b990daa29706ec2c381eb22961f8c8ed9304aaab0bb47a855338a5201dc1658669213a45b684293fb0a9e45b2a96c16d220d53c62a090b0a10f2274843889aa9c707ac57952cb807a0aa40484d319a620aa4174851325964b9aa65c0dd00cd4dae154936aa98b14f435354b58d72197aa48c53125454c0e2ba85192605513681c8336854b134401f851709c613947dd85c50b920a9444c51438d0251348a154898b1623caa26c3670d4d507e29b9384a4db0174936541b8a72416a9e9c52d20b54e5e2c392b4a6fb17b4304534b83a24e7a98fc7950c593bce77981f71d154c2e1f38c1c867f128419f52ef890e4c7a96ec88d12014636022918d09cd49b629b926ca567070c947529b83ee460c7d092c2a4db17648865215a9d2071c94488bb00021fb498250138c1e54b20dfc1bf20264222901c1f10c6e186c45888bb108e1fbc41488a101a208941a79400a30b03fc9364277807609da8bfc1730dc945c603380f2a2b73e7c172514f8dd61fbc44d87cea10f20543f79086a24b1fc4442889d22490c9e3f187ef22ba0c9a892d52526f921264248898a1f71bac2bc859ea16f00e406050a383ae42fa7a7c1eb2585206e174881a9e7708449934c1d872e215c1594b4f8eae190c8ad4b4b96960be417b8f3a96973d3c17d8f36969330749cb8b4f169210845a54b4f8866109c5a74e359c5606dc71a505186a212ca7d4c5192615058e2df81630221247e02b891e9b5f018ca444d9785da3f2a424c81d109243ea6bbc09d1b2d35c689294a89abf01f42c8850c9a630aa46984d51a7461bac44e94ed1086353e0028fb69a9703841194d498fde351644d92f69a77220497b4d3180c63ea49b44d2f8a624aca694c51b27464bcc8ae4d1785da45fa1c5c0b507160e3426a944c9a271fc47c24cdb81c2019a66ac7e3282931469a586270b350d6e85b835a98930f4c2f64ac18b861dce31b935c813b16543b98343013a2b040338d9d01f22ea605a9590974f0bb46844ac18b2a1dcc1a1809d01e9249e3d087b6910300fc94d48058ca24b9a394c63d20a119f618b81f125b9027633e8d49013a36743b983430b2a019c6b28dad1a4614547c287ef1136498a33ec09d0ee60d0c2ca80f700ce367204ec38b070e016433e809d060619a413e409d8ee60d0c33e805917520f441e783d3013a1ca40388337100a080449388811aa234bc68b8d45062e06b40f580c315d1249e1c3838d03b202640a248818cfa2ea43948071100a35246b283d1079e0f141e995551b5a348ca658d4e900b075c85147299aee19f440287291ac920160ec88048e531dcc1e283d106860b4c1e9818f0e5233941548d3b03865242394c0c3013b31442ca8773068619f45d48061210231240eb81d9013a03dc03e80d507a60f140c78773045e1ca46698d5f1a8634ac01d82a909a2146407f94c48e5318f43948881199e34c4154803d0aea1464a0f92ec910305cc6724729878a0f441a182d307122b0455d8927157e0b6c66d834d0aea53c204ec67d210207640eb81ab0ee60d0c5d4806109a602cc1e883cf07a63524038809d0132080419b93850b861ca41178d5f1a2a350c69584d11f0a03fc02394b48e5318f43948d291a2207ac18b8ba68e5308bc1c380470e52344c6a5831709a23e1455f8c0d0fe2045400a47298e521c9438c872b01fe186c4588fa30f86506c268888098a31dcc17382e9189319f484081d903ae))))) (q (q (q (ReplayFast.packedGroup 6 0x355e0e381d11aad114eacf849308a645247e944538ab615842294b7989261052578caf12b462de43158b88ab4718a43138b7c95e32bcc578862515f9567e1fe8493075a56763898414ab372c945978611164556662fc850d0bd905862498fd704120584265807b01c200d402d818e9faf08dc7eb549da492534a147c13b29390a2e147828aa52b1db4245932d252a246219fc28d01ae0cfaa08c40327aa02aca0855978ee2245c18c93369ba3144c6e8559584d20c1aac9c57520e54a3694694b783e215ec31e87f1113a22fc06894b70f9d5646a7d81c3117655de4148220aaab070c92c552983864a22a65c56d11e552d61839080a93f145486b548b8b1a23ca90bd2172111114e2a98452a8c7156c4795445a9261f8a925c585249550ee03187fea74b15bc47953a18fee48aa7edc1f11fb5053e0358581029d439698381c721c94e0e0f8939698a315ec43c887d0fde220c44f8c5125854dde1338fa4a6eb10743c6428b851600d29b0c11b29014ce62e5935c82530e54023949f0251479602281d123c94cce611856aa643149c6af52e38c7a4b8c9765303a1e202c297cc73725564b6e94a88f884b700f4046425384b6001412952d383e239da95bc40b1df92f46325823c976f0a942058eee976b1c4c390866c97632f3c5da86c717a12ebe1928bb7175e1b0c5d85053a0a61d8a95ac23d24f6192c34f525d8ee21e62774cee91cf949561f288c7083e401ca4040a787e21cdc05352338d8e1e64378919191ca2472229cfd3082a042c3078452a31f0f541e382d29a6300f469851698af6421ca4551218fca30cc8905153a5864bcc69e5121913a34f2873c5e10b0a071c92550dba9261f8c98350d780d6364a7d0c6b310d506d60da8fa1227504968a98124a14b01a49814c33a5fa1f8a611c5552969307e19a826c887f183c3069130887310e460f8445087e31d260fc4391866110c60f4439887210f421a8c22a0a74ddc378504b8eda1e349ba906a9fc30934a9c4fbd85060d147f04fb98e421c8c2f683db0d153e961fd9458896f12ec1d984b698df11042178c6e9f1f1cdc103c20725553dbe210843b086631c27b5d26d031d3d9e9008f51a5e641e279dc03d05523ee278fc0530a5201dc0584ed183da436a761c2f32aa93a561f78f3a85770aec96943a780b60e9a036c1ef00d9204e01d88129cb7074c8b446d585d21b52707c0df299536d608593209b1f0fd4a314d8b82ba4ce26b0c09d1ac1167604e8db488a702dc92a40938076024a152c59d054a3d4422980e51ed924e67b682a50e063d42152c2a508a6150c7b642a5854a114c7b680df0b390a9678f859d08a63db472d913701c6383c98387e30fce1fa43f688930fb621f442389391ede114c7b6859d0b1a363c6c5863f21ce1bfc7b38e951ed615fc1524e958c7e4ec42f085830c724304761862c927316742298f6d1272038c707493988a63db42ce854328123dac268904b20b615b42b78f671cb63c7c28b9137260e47f482987e70ca2170c3ed91908b3b114c7b6854308a63db42ce856f1cb615b47b3854f1d2a3c7c89b90610fc61fbc2c281f1256e4b0c7b5459d9d2a114c7b6859d1cb624e47a885851e3e07c489b8ed10fc61fbc95a8f6f1df318fc82d4ed19da241847b34ed188a63db493692fb1da124e62ce8e5b1d2a24e478f8e0f1b23018c7d2493988a603b47b6459d88a63db474a859d1ed624e40748e0e927301ac2c08d8f1b1636447b3803f0a2e3c7c90093990fe21fcc3fb887b0fb6221c281828512723d4415482a509c613942e48f8e9b23114c7b6926d1da201ac78f8d8d82e64aca698cf851f7a34c22cec4531eda03a47078e9500c6412c78f859d214a1ffa2cec4531eda3c7c0748e0f0b3a3d9c05985c300c648043f890b50b0a133c2298f6d0b1213546c88d8d0ffe18e4a7d88070c36178476886ab036614242ed85d30ad63be433f92daa097114c79ec63f1ed924e622980eb1ed916762ce8f6f08a63db449c80eb1ea124e62298f6d01d2383c9368ed1007645743f8882d1a62437c79e45d181fe06dc9b0459d9b1a36442298f6d0166236c9c285d10bae03ac86b8f51127219242ce493988a63db40748e0f00c6162428485e10ffe3c7a2cec4531eda49b47688d911b1a463c3078ef901fe06dc18b936088a73c7c890859d1ece24e4707852900ee13d42bb904b1cb644dc919850b0bc2492c74a80e11ea249743f2889d08a61f3a92ec9391c1e038489b9555017d492e95b87ff0fc64be2919c54f0b22523c74a91e78b864852825d1211272383c2bb859d1ece14a478f8571270a49fc2e18ed10386496445887ef2096163c2c88f6f1d2a07c48ed854901a1412e78f80db256e3a5249ccf1f224216747b384d31b22363429291e71d2a02d42c893b11abe15dc31d904b0ae2236c9c2927f0c92170c2f985ef231e3b440e1817324b22aac49c88b103be1fe43079232a09744842ce8f670a4a479c74a8f1f0c7615dc9d885eb0bc2357c04285951b22363472d904b226e4c1c37487e30fd203e444988470d0a18b430f87950f1250aa8f3c59d1ece448478f863d00c607c490087f10fea1f9485d93071f62396c76891d78ae249fa8a7c79b0db9114e22986eb1edd44868eb8e5b2242453c06d8e94a29f16747b38f6b23ae396c8908571230e45cc2e18f1f1da2) (ReplayFast.packedGroup 6 0x56da38ac25d02c20dac24b81a50ab6068401183fd290a0eb43a68715101e56cc37187b70c0217dc57c466b86d6125c12e95b302c20ff40d5866b0f6a2764a4281a1034a0eb42fb80230ab6159438a874d0c021b8c57cc50b129f1a2c34f466b83560dac24b8161129e52143358e3293b338d4152496592ca184c30a8ca892cb329c30b8cbc909713cc95c90808cd7253c0c4866a8da302ac352466b8cd606aca3f816106d6125c4a794850276020c1fe86d10ae22c2a3bbc06701ed1b460d580c901ee4ae42798af88cd719acad986ff0f6d1126368884b089119ae0d583fd28b2020c0b0836b092e253ca42812f027651fc1c387770156099c33580c90ade2c2a3bbc25d06d6125c4a781610356521404187b107fa51643a487930eee4334059812f027651fc1c389650cd603242a785510ade27649248099161703dc57cc067037b0a940e481bd1dd5276635490f7015a036407b496581061ec41fe836b25721aa405685430a621a8407b88f50d15253e15281cf03923af2326cbfb0c2e301a1b5c3fd0106132a12ec08307fa078e24a84ca8107097467d89750aa2155c1fe8083293a078c1b594170276355c14594fc86d7078c12e8cfb12ea020c2a88557046e25520f1c1e30bf2253c0b08ee919f625d41b589790c9a2be24aac3fd051e00d4a0b8051031d0dae12e8cfb0106153c1b580a101b10dae12e85510aae0ff467d8975010652741b583652b621a820dcc2f30371028624b82048107078c2fc894f02c23ba467d897516f625e4050947f068619341bb89d9047e0ff40c7853101060a044b28af10f4e255439a93c1161a2c2c3138ae496f7193477481e30bf2253c03d80d315f127661bb83fd070e534c7f787111f9a0a6ca7e4297892a0a5c7f1497587fa04bc806425d8e0209724b8c42f1649252e4ab82831299097612e93d703c618043db83fd1fde1c441c38fcd09821c4ca6982cd29fa1a0c3d0425d847e3ba4326834328fe25d412e82c512e109764a589d902c204bc7748979016a2dec1fe8387051e527412e82371f9a1c04a66494b96f627640f185f90c0225d411f8ee90c9a0d0ca3f82c512e20da44a5828f046e2be25bdc64d1dd205844ec818903c617e4300812f1ce22dec069897896f7150c078807b15f356cc5784971929a259c57c87352b624f04142897095f3255c4a695ab12cd25d64ec8ee90c9a078c30085f9170a2dec4b295b30c4a2e7a4b2c64d02c23ba40f1897712ea17e45bd8601170a04bc11b828f00f625e43138af892ab2dcc584959f16e9252e4b28975129656ac4aa4ee999f63aa609b81de9cfb0ff4ad44e71923e0dcca0b813b019133ee05b81e302c20ff41c389d9025e04dca4281a7092e25e42b0860f0c0233ec7e682cd00f6355ca4e94fc99f71c04388875b19f527660f183fd2b6d1936380864c8e3708dc13c464d86ee19343a689d90e361d6c4a78cfb8f261eda4ecc3fd06ee19343a683ad025e534c1398373221606ac0f18161015a14c44ec83d52b5a032406e8551010649224ecc1e306ee0ff432694d30e9a0eb4056853102c20dcc1b4812f0356276434782732216144c7f18cfb1fb2032406e80610a9e15544bc8ff90dc223ac71a8f6d1d521e547388ee91cfa2ebc7904ea98c6e4bdc44d88930c623ba4738cd93036639c271ac1c9037a3bba326c6a1299a0dcc88581ab03c605841fe95b1015a063c2a18531027638d406480dd0a9e15442aa8d572b66020c371828f0c9a1a2a71ac12f03560ff41c38e3301e252140d3911b0ac2355a0e5c1cb039a3aa20e5c1cb1c6956de2a3818e929f18040f1d5b722160da41b983772b6e078c1a1816128fe0ff44b2894b12aa253ca2c823f2b5625d24a7c94f0549570e14193c0ab570a0cad54df7848237daae0ce4704823902adfc68b0d4956de38095b69d9b073476655bd96462d442178b749ddb3bb47b655b7ab6e1d3438883870d521304166510fab7a10bc5ac8b35221e2c0aadecaff16322cb4887c2832b3d141e3718fef070e1aa4353910f293a198428385c0ab6f0ff47f782c52a8213041fe83ad025e41fc7f78161070e3f3411b95b7065201ec14785590ac203640d38204ab6f0ff41d68189070e56dc7e655bba8de56e680e9574ab6f41fc1fe83ad1fde1a9c6ab85590aa223cc48f80f0ab6b355c3534cfb81e238cc03d81a70ac25272335d0810cd638ca4ecc0eb01ca56b47fc8e3292f3125cad7494f929e2764512842d12f119ae67d866b034d17062e087870e5956ce3ad84991fc50abe1fa93bf055d56c624a875d05323f8a546ca8d151e4922ad7cff9040156b624b94851c6556a609b818eab4f420c0c7559d826e07920e5c1cb039e06f471241cb83963aa2806c3ad0e2e04427fecb8f16aa10bc5934d57852a355a0b0c3fd09260584ace8fee9faf185c30a8a529aaf0a6c1474453838e37d20b0c493201a0ff46ab8453082a3ff47eb802702c1567eaba87312b513f5eacf900d07fa124c20a8ffd0996355c38983ad05021c6c86588911fae0a3c38083fd09960e1c15c8343047e51fcad38a5f136e2a54ad5c735278156a680e8760ab4f569cad2d5a512ed569e398876111ee23fc48b883b2aea26844d98fb31371569630b8a5aab471804354559f87fa124c20a8ffd0996355c22983290411355eace907e99f7355c67c81c919f5)) (q (ReplayFast.packedGroup 6 0x16b42e08eb695fb02e4054808307fa04ec09783a309e22bd4354837b01721aa457cc0c50dfe170257ac0ab06ee419c16980f90b1a098447945c181f2336c07a44498152020c1fe8449074602e42e08960889302a41fe816d071e4f54ad3844927520bb47654449808211242e580c50d5117061c384bd06f624721d2c1c72ab508ee3da891c8153020c26386010106117c230844b08c60ff405680a9031e0e8c1d28ae706d608ec169864d049617022fcd081019215bc07b8e0f1e851706ad9808307fa02b40c783a308be118423184bf0f6e3f8c0b085ab210203dc7078d6e8477180405685f904761eac2e0854301f117060978fe5019215441308d570d4108ee1ee812f1fca02b41c387b702c216ac06480f70aa2154c2aa807b0b8208ec14740a987fa04ec054818e95df15bc064496580ce3d5a1b5c96506d52b9eacd8aef15ce310a577c6170c2a30da326caef0c9a18543088b0895df30046038613162919363268b0c95cf184c61e497581060e94097813b0896118c1c3875d1fc60a542b385690f0e43242af8d568ad315a4a1645678ace158401a491d923a1aa24b8c2d5160125861768fea923b3e7434f423d874608f4147473f81ea026406c411182c604442dd86028e47071c75d466b9c7e070c7164449839a4bec8f8812a881f16ec2ef436b971e2dc43088b7e84c3155c2a8828a818f1224207408387fa020c063825d87aa132a0edc96112c600d20b0c0ad0b5603e2063c08302c21ecc40787490892031c0ed866b06d6125c12e95b315e2062407791270bda1c8c3c941ef8d8e4cda0b0c449018e076c335836b092e56cc1fe8261257224740b08af5172218a45bf4161a8fe058404195b306d611fc24b866b0892031c0ed891d04ba25c40f7947f15f21cfc314861116ed1cfea3f8aee83df2dbc5c28b53170e2e2439f876111ee245c7d9932d17061b345c0869315e62e1458681ef171125c65748b470c522cf248ec2610892031c0ed866b06d6125c12e95b3010605843da891d15d22d1c31585f7167524761fe947f08fe4ae44b8891d17222dc45c58b8d1f66212c888491d87fa11fc95c89710e7224745cb8b5715ee2e6c0f78975162107be1c0875305060fd4a3b88f7122e216c99681ef03ea0c64773491d87fa11fc95c897115ce24745ae4ae78e7211fc1c0891d173e2bf43a98975162e0a0c1fa947711ee216c0ab85f716f925d613380ab231d24763638fb31236247447d88e50dda1bbc2ca834d267a2c4c05580f892e32d6c5d08b45171e2e645ce87710d8e2cd43cc42618892031c0ed866b04ba56cc0418161054a25c44ba82610f6a2b9c5918ec31ca92c8e5988b2b0d8e3ecc581d1910ddd0986a3f95bd12e209843088ae796b60b545974975854a0bac4ba81610cd6112406381db2b660974152897106d6125c5978ae716622c0c5918b250f6a2cac7d98b359b9a246a591c629166125d64ba82a496172cbc5918b31163a2c645968aff0e76565c47b947692eb112406381db0cd605847fe83fd29a609ac11f947f02c219ac22480c703b656f41b5849704ba56cc425897496072d645ce842f165925d64b88975173a2c543aa8b2e92eb443c4ba8ae716622bfc314834d21e62c924bac42f068a2c0a4b8cb35168a10bc58c484b8e6a1cec5ce4755868a570a283c3f52739031e0638749227a1e4c39187b10f660dac407866b092e0974ad9808315e217b40c4912701ee15bc9ef40c7818e0624063813b07fa51fc2248ea9109619ac04181610a0e0b4c135823f04ce03242b780f71c1e1d545a88b5916b62d5439d93b526791d5695b82a48a0f0dac1ec80c70276112475489750cd6125c23f825d2b66020c0b0850712e21d5257dcf6d1c1614647b2475587fa51fc754884b15e217e457c875516ee18445c447558eaa2bec5c28b5316de2bcc5bf8b3d16ce2c3499e83f50702137414188f710b607bc0fa8eea95f718a4577c61115dd2be65c38afb0c522e824b8c7b52b45141e1fe947f109602cc3a692b90192153c2a885530aaa15bc07b8e0f12e21ed4300850692e303143db426196a625c45c340c787fa1124754866b04ba020c0b0818f015a505c4ba826107fa063c04283ad0e9a1cbc11f947f1096031a4aad38f2b7d031e06393d512aa2c0c58082d515fd25564aa8b6b16e62e345a18b2d09ba0d147ab49558ec20fd447f88f91076229c1598283167e2cd45a29473163109861fe818f010a0eb4397941700ae08fc05993d50192098404c895512ae25dc4a682830ec20fd4a9b444986d6125c0b084490aca06940d4907f026e1d34a0b93d51f1a46da38ac2a505d63952224c66b06d6125c12e95b301060584a3f84a90e2a44f483f81371cfa1c5c3a6941715f21edcace93d50a8e420c028816d0c06036c7c6809901d246dc13c81a90ab617b4acc866f1f320a943748b0b1d463a3c5b684491d092db631c8229018a3a948b7881e96172c2c5b68b7b8c7218dc78b4b6d818a3c6476581f12b212c2e17583171826306c3088c1495f31c5409b907f0e9a1ed430090908e2b1c543da8af907fa05841b58497290a0eb43a6947f0342043c407866b2b662bc42f684f527aa063c0428b6d16f62e145b78b7f16ce2c2c5864b7b8c522bbc3088afa96db2e7c5bb8b6d17222c5c585c4dd28f24b7428e4af982c20dac24b83fd290a) (q (ReplayFast.packedGroup 6 0x1bc404f8617025e08f43ae826117b230fc61d8c271872363c24586c328aa23da130c617089610741578d86847b04bc0fa809f0c2e1bc43d68083097e131c2fe845f089610747f1828104c2021414b82af0a0e08f45f68c870cf7363c1fa9028847b19ec3988cb5047a4cbc65588632b6224647d98c608cf71db43c6904b121e122c47d8cb51b1e300a283c1b31e310abe1a9834917fe300c5f68be10e6256c494a86c317f90a5e5ec8c3f1876363c3b4873125b5098604184bf1fc61ed4263812f0abe00643a683fd031e18041d1866b2b6904be0fa809f0c2e020c26385fd00321d3422f83fd04d650dc300813b025e0a5c16985f70c7e09848f7866b09da0a2c4e38fdd147d0a5e00c8189286d08f624586c3265e2194996409f810612fc26385fd0032118c1fe829714ba297c1578c0104d650dc09d812f05163f8c169871d013e08f2157c083083a118c2fe81f5052e112c64487ad10fd0a5e37887ad0106117c2258463052e30ac6478c91055e19ec5f742af8106118c2258297144e2894263801907fa09aca1b813b025e0a2c4aa42978de21eb43da8083097e131c23183fd0a0e332439a82971fc61d7466182af07461c7c4aac18905a51c7e3009540855f020c2318cc908be311c00c83fd1ff650dc0c7823f181602141a98285055d0a5e04184631992117c623801907fa0a0414b9437031e302c042835320550a5e1ee808308c62a6454d845f188e0ff409d812f052e2bd2283c6f103ea1eb43da8083097e131c00c845f08c21074245877112aa23dc28387991232218c99781b3037606dc4b889751fc61c7ca1b828d027604bc2ae82610192391a4bac74d0e3a34b467c83a30e351c7e3da871e92e307d40db81b30f5a1ed404184bf098e0ff43ae8fe3053625d40c78ebf0c02542a283c08308c61b1c36189710a0e31acad88cc092e30064041846307fa25c46338c0904d60a3405582d292e30e1cad88f9d17cd2556430891712a91bc60fa87ad0f6a17f4041844b08c610744b886f111ee218448b8b0f0c2e331c4aa8c8c961f32c46428771265e031c0c880a1178925c6662861719591bc604185fd08c61ed43b087350e6232ba0fac083083a118426384bf0f6a118c225845f0bfa1eb43788971172e2cac5cd8b990eda07d447b8b2283eb122c3a9838110c2245c16a932f0f322d040c886bb01420ce457b8281051a07d458883f510b525c6041841d08c6112c230845f0bfa1eb43788971165a2cbc59887310eda122c58788f7122e1e647d986c3163256c45944b0f8ec22cb24b8c97101061074231844b08c217f43d686f1161e2e745ba8ba1109644543b8848b122e0b543cc8b450d8656c45ca4b0f8eda1e34425873116e525c6041841d08c6112c230845f0bfa1eb4378890f122223ec4728971161e2c5c6c782d5168656c458a4b17810617f42308463173a141c5ba4b1586a6363c5c98b9f0d861bba587cb2d1b1e2cba4b8c909122e0e1c1fe8083083a118c225846108be17f425f87ad0de22c3c4b88b3115fe122c9968f9d0d862ca2587cb1517423e7424587710f321b0c5ca49719212245c041841d08c6112c23085fd0f5a1bc459a8b1712e2122c99695b10d862c3a59ac909122e0e1c1fe8083083a118c22584610bfa12fc3d686f11f3a2cd45c98b9f09161b0c9964b35921e23ec591c7310ec11bc65ad8b5d16a22d643b4884b20221e3233dc35307ea141c47b88ff11a220ec4728b2318a656c464582850d8619ec15a86f10a3218046414b2386a62c2636386ee95eb0b5463649558106118c20e848b0ee2031c9978799032202845d88bcf2b621b0c5e6487f996e32cc43f88f728dd21fe3b88861018e4cbc5e381910141216639a87608e3f1804353471ba10219b214bc495052e4cea335c4d309b219b2326c0f715de03ba2fccb5305aa2cf2224c0490b6a172c43f40a9961219aa051cea716250066224808308be02a409f93d526460ff40c780a30e3643dc00c91b7236602b42fe85f308c2112c2fc8979276225522fcd5b308c2112c0d085f91d4e2bc22fcd5b308c22c4c57844498106117c054813f27aa4c8c1fe818f01461c6c3a784612102177c38f84bf1fc50dae0d994e2847708ec8188eb6847706cc0e18eaa8153020c231846108be0ff442c813b025e0e8c22480c915ea2b9c1b58387015208ec32681890bf12bd6041845f08c2216409d84490192154405980a909e20e8c1bb93fd16452b9e055826105a50dae04184610152118c1fe838706d608ee25f823a889302a442c813b01060e8c097846108c60ff457a8449166a0daa224c3fd10b204bc09d808307462bd405484f10892117c230846315ce392c3268b35a7560624354837b01f12b9e041885907461124054813b07fa04bc57a845f08c2118c7278b3527561936573824b0c992cd61fe8859025e04ec04183a315ea02a49d485c0964f038c66d4b2390b202a404184bd06ee0dec7f18d570d452c4e58990151c4d2c4e0e181b31c492c2e7af82e91e912bf624b820890b30ff40c7809901464f5405480830d521ed430186a50eba117c1c384bf294a1c6c34283af0e2e241a224c0a90106117c230844b08c60ff42248afd27aa063cad386a906f62162584c1c7039a3ada42cc0850d4a1aa4ad887ab16122cb45938aff16322c2c3998858961302e457381c7039a) (ReplayFast.packedGroup 6 0x182a22ec19b093a1172603c46d26ed300e133940e86df0ffc1b784ca9803120c2594bff87f2117c2654bfd850a0ad25fdc34528c12fbe29f909c97db48dc06c4be787d2517a5f0c121023a24b20c9c193041e3bba5ecc94d12b209344b74bcf8146383c11d47418e82093460e4bcd82a64fda5e3d0250ec5081e39b811b040d2f163ae829907c12ec60e181c91c551b062bd863d296e4d5436086bf01a22ebe9d38630974315ec843859e8e0f0574050465b8cb61c1c32e4b9f83e24b7a09ac1350da92e763b692f892c303a446cc96111b2393a5cdc05322192e663af8608968f18dc2bb83310b262d1c31881e701b2018428192e525ed2d1e4608b468d0f14cc3439420972b4d142b94b9382ce17b254cca990ae52e463af875d0a112e3e0908398971b05742528f9c9717100c3044b89a312051a5c3c1d9217d2e161c782529703199c8644b7f8aa215644794b7d87d63e3a5bbc56309b2135c2ac86670d1e453c3964b758e920eb25b9c5750a324bb25b8c1d7060242025b7c2870d9a23325b6c137282d2d7644890cb0f752d6e241931896b31ce43b586450e1d2d5e2bd8d4696ab070c8bf4b538b862d4631b93b8968f228497b4b458f2a1b8a59fc0770a6a02c259ec51920992cee1f69050818f1db40634b3587fe0a341694b3181ae4082597d55d1c892bbe831913a882719a429e84128a9b0b5c17582a485af0bb4722834305ce0ba4788805705ae3bbc0eb90a321022bbc2a78f271e62133c7078e8301ee0c5c2bd8b2f0a261454796927900ee143479a866f0dd61532597c57b062e428c2a981d7166203440f392f722922cbc44e42d785da39141748f1105ae3a0c70794991e4d0b5e17382ed1c8a0ba478880570686032c18b82d7166a03dc57781d90ba23af259ac51301d23cc42bd81f70c6e47ac2e887f50fde3af4460889b03b218bc87d90810bc23cd4793917522a63cb216bc31705ae3cc4a1f92f696631fc443d91ab1d7a062416588c2965f4d5c75e42d785ce0bb472282e91e22015c0748aef1bf607640318ebd00760b5c86f8f2685af03fc26791ab10f23e8c3e182d721c52cb601f916b26d12ca6115882e8d130204344850c964709a434f4b178a2a31421adc35b0da92c56267881a961f227442186d495f3416c340949495eb15bc9e54af18ada522254cc7eb0f961b5252ed251029528fe8b78878855f15b41574a2585da353c8e549c7823605e481192aa92f308349934975842e4c6239fc73f01f125c61f8821b262e4e724b5c73d086e0e5a1dac3b50776255610e84b49233504411f901690ff11ac7c648778336219606b820282d305a49c4486382aa05ea22ec45d2205212e0a3814b074607823fec7890ad11c760da84631b391c6e28b823288c7118c2ce46b98a2e4f8a330c08b21c9192e1e883cf078a0f4c0d98cf488c7360c07284631b06192c2c486608c97118c6c1864b0cc336b428b823301d63422325c54307a20f3c1e283d31a46546407590db1a11118e2318ce48bf30c9402182f11f21118e6c180ed0b3906d66c181b508c649b42ce446388c60384076809d1ac2347c69a81c700824c143f187ef211e48046a68061016e55ca1c6c1f7175d06d62ce8d8308c6039429c81b5199a0e3402e910d0b864854669438d88c602e41e783d3199e0734104863f04e615b429c8725079e1cac1e98389071a16bc82d855b27a21e840d481dd15e106d62ce8d8301ca118c2b683cf07a60e241c682090c9617e468a926d1a5606d46a194630351192e1e283d31ed517e66c184630b3a4c1c3f48847241653a22b4c6372315157e2fd87c088c702742318d0501da039467b8ced1996141c9368cee8a0f018c6c6446381d61672207d2831ba21ff2157c53709dd0a3e2958d5e84c300e413080bc84e71bfc2ce4265863e161c87f4261a212447a0b0d46d096904ee11f830682233e7c9c8409f862e347a04cc877002e149c8ba85550d7213b427785b72261020e246815310b500661fe808308c6118422f80190e9a027c04c818f027e0e8c08881610276193405a84bf0cd63f8c03d828f0c961c6c07c926d0cd905863af871d0eb6180c38d81610f6d044626380828133027c00c808308c2112c23184c70132141c13082650abe0442132c3a30e9a00c42b086f1034e028c2b489670c2225ea088c26107fa020c28383a3003209cc1328099097e131c04f845f08c2112c01a826504d61d341c386690cc2151c2078af92a820abc088884b01c6336c7bb8f270c7617e2425c10f0e5a183c42542af855e218c071820890c71704054440fab622be4353426187fa020c28383a3013212fc04f846108960e1c011807500e244b4ad989791ff21d7c0518af0813300643a6808308be11841fe80b3009a032404c8551081e3fec130871a881f020c22f8461009a03242a88099210202cc00c874d0746492420780830746117c230804d0192112c04c8019016615449248553015a036c25f809f0c06058c425c20903491c7e022905f09cd0abe051810f034a183caa0874d070e4b2415746f189ae134c2ef456992da25ac924456784e609943a68387249215a42b382968bf317e4592450780320ff40c48ffa855f0e1c7f1912d05390a5e3c390c884c3192c147423d89a619b20fac55509d904be425873116e9027e2fe808308be112c26387ad03ea)))) (q (q (ReplayFast.packedGroup 6 0x4ac652684dd14fd4a5649984dd12794a0e134866ca4cb0fc420f9312a4bb0e1c3a4872ca2fb1dc424584d909aa07bc3cc917d13c5494621989c0940728443128a0282770f9420f88c7072e0d0c09d5237944228a40f789e0a44f489c50552339506497450e52279422136426a81ef0f32277c35d86c31f26282290ec41f054947c6506843313ad47ae89692ab0ec61cd450051dd945210844ee51b7890e1204514519193ba260431589caa3132e4c302518382861bc28bfc9930c5629928bec6bb0d863e4c51a513b89b2135c84d913b0e5945ae00f803112ce051c0e5515792061d928a1c3cd07b2132a89dc56100621dec0d38e32a25b04e4894c7470de13fe63a38cee9c4b38944b64a85950a3fe45494a858d8e1b345425121892e0574ad7511594de29d4502873320a1407e1fa8285203d443e314862513362e4c535510d84de3a32885ca752b8627b2884c76925f1440e39b90509f3b3e744db4c83995e320a87fca81140e10dc51950f793a6110450550f389b2135c1c39570a1df120482550e3a19632ba86dc9c3086e26f2657cfe5195d43363ad87b8a12337ec70a92b11bc141c6101816a9deb09ac746c74d0cd535f677a8f611d1a07dc8338982813f027c6be506786320c94746505f91ca1bb282dc5990dd932de26c84d5196d41461f59330a09b323c4de4c3f8ac200c461f81a8a08f2a5c3128a74a0630fdc3b1502f87ee0fbc51c50298e7a1cc450650238d9a4cda810c28d297540761f884b910e223ec3b187310e662a02745ce8b0a2a3a325c9c4d709aa2e4a80ac085205540460c781df02ba5412806c15d15f93ff63138a6c9ff31b1454548df91c6237c47d89171b1e27d47d98a969fe7299c549862b132d3fae481900f1fb93f9621b842513f53f8e511958f1419304e1f68fe310e23f746098a23056a40746c74fdd87da3f72609c3ed07760a146098425143d3f8e47d88391b1e0ad41428a869fbb12042128c129f3f120421284b29f3b268c21b89a6891f123c9194f99847e092a7c7c7390f190a5e24c82969ed700fc9e34b8d88062e325c7c743171d192e0e3864a96630db45984f6587d2411a79fc3f728d131be21d8c6e8d0f163c343417f8cd205fa218c5892971031e21880c697370154a7f433f86ce0cfa15dc333057514ee29d8b9a8d13163c3444d7d88c635f2037c51500dd37060d78dc081a7034ca844f218df2450a436c42b10d90c9e01c83269dd718e4ab74ee98aea44a2394c1c30e512b1601d94aa843f160c56241ad835a087a773c1a701453afe51189d705aa27d267accf51362268c127899e9d6f26ac4f389c91d6e280271ace3514a53ade1f3885693e30a0c14289f09d5307dc7774e2789a6135c0a18e26888b11144a9843113811116222842f12b93a9e2258566852f158c2b083d909260a5a751ca5f09ba2a02742ca51150613745304e7d93de13744f34e71932613744c64e5794921a4c4d44e4b88b2432a723c4a5078538f671585ef141a17f45348943042e055459a4e3589ba29ba716ca7d09ba2962715c4d309ae389e3a785de9c4b28140908a5297c32f84500811b1269382e01881ab0ac2069c5138a770326266a6e8cd050bbd36b64c281211319363627c8a849ac3134c26a8d611ee63c9c77e8ed905d208bc0238f5722fa35be06e8e9a9ac3134c7a1424b89b2134c123824b141e2a043a6866c9aaf0d547ab4d4f823e3b626a6d4131ead32d6019801f0e8a32d26a3c2c529ad350e8658c8e9a5b158c2ac84952a9134ae1278f429a3f154400f83730191341600f8031028a17f40a64cfb9cbe0bc47a14cf989a6135479f8f410a3237fa36bc4d909aa1b5c7c94cf5aad6091c1258a0699e3432c5114cef8eb61dd4864496b87ca25aa676c61112d92d2e5a58e571ca20bd47254cd3952a10ec51c4ccf936609345054ccd85da4772664c04b09c9209641292130426460a663c01f004e489a629c56118a5331637594ec99871fbc4419524998343bc3704cbd8392311a65bc2910d1532d63a4827a9967151c07c4cb186aa0d44525869b136532be4fe842b142532b69328a2c995732ac210842513b532ae4e1842f147532a665489c3084e27f2654c421083e26f2653c931084224a2646c9871436084c4974b6d885e26ec4cf89bd13020a0c5b689d7191a24a2648cc8f137a283c21789fa991f323c4e08441144d323e213842b13b532363a983f51b1e2f344814ba18c7a2e82645c3531385322628a912120c1321e4948953023626f2642c519290d0ade1fa82b6990728ec507841f144d31c64af8a13086228ea573c40315cd31b60aa83f7205e1d8a635c0772ac5319ea53889a98c32c6c9c98b1e98a700c40d18459035131463cd8786988f15f403581f1019a309e90e90d2896333e42588cf097632ec46134c438d7e201a310d1570c4130fe24b84ca987b0faca2e4be7823e2f9a61dd027180130e624a8369218d081e1fb8206986f10f421a8c70984f3ad461381cf1c4d30ae3bd879285af0b5c78c43bd8e624c643b183bd2049309e6138bb1838e2ec2613ceb51c790ade9df82b6821b02dc039810c983b0fdc817939c9837039412048a9a0e212da431c5b110c622a42e748578e7a091c1cb885717f52cd61f4811b0e7a110c7f9436586ca2cd21cdc1130735304e1ab84b29817066c20d4c098e9e) (q (ReplayFast.packedGroup 6 0x3624467416186da078c14181611456291452683f10f46293c704912d0eca240c80792dd12e2262c993841d086e51fc4ff497186da29140f18a2b050605843d18a4f1c1244b4019801f004e00c44b8861503b54b76019801f004e00c410d821503b6262c4b8c13902ba4f544d4834b12e14b265c98602a25b135c26a93c89c13182c51587a3149e136426b8e09086e10944ff8a150e9e3fd2704ca45149a28ac3d18a4f1266087498e8b5b131625c659889e482c328ac5228a51090e29343dd83f11c1225c4499821d02c125c65228a5112e229042f987d092e30fc42438033003e009c018939d12e223dc48181db201e4ca410a898b08ba2854acb8d8b13c93826528827309ae13544678d891c1244f44ff841f142a11744c589070c56290a704c41d0066007c013803103b610d421189ff142a1d246154d89883a00cc00f8027006244b4a3f81db086a27fa467c4d90066007c26b80270062182c3a38b990e5a1dec50a841f084627fc8c181da8507078c1b687bf0506078c1b687c085070a0c0f18a2b06da4d6c26c84d719de426c3a489ff243a4b22141c1e31456292c52684d909a613541c383890e32118c4ff8a15069e107c4f28f95202e08fc336869e83c70a0c3d382830f62233c141836d0aa215642d7846703c60f141e784ca83c70a0c5288a4b149a158c2ac8d8903c6279437186c7069a0d244d489c5196e301c52489ff050e4aac47b88d1122e19dc38481ee83c70a0c467855906da15442d784671c120ffc0f144678aa2007c23484671f6703242e04e0985060db42ac85510b5e233c26c801f09ae009c7d94d89850629441b68a4b0ab215442d788cf09b2007c26b80271c123a446c48fb3aa82426c0338c39016203da748c4d909aa1aec3618f93149136261ff856309b2135c2ac81e321364db46c44e09850629441b68a4b0ab215442d788cf0ac6136426984d713ca1b8c3638d892136019c7488fb3053e32dc34f86510e8a2cb433682cb1c113ece26a936f04bb0f2412e48cf85060da41b989e5138a114416a8a148507233c141836925b90a0e14188cf06da1eac3ad84d909ae13547d989e51f2a4b7c3cd89070bda0f4c396874b0d3d4b7e46787ab1f66279426a84d91f2a126419c828d0d4d3ece14188cf09323ecc265911789ae13541e585ec9f67233c52687ab149615641b685510b5e12645228fb31266445c4e282d7069218f47af4fb38506293c1b68a450be618445204283949e233c52687ab149615641b685510b5e136426a8fb314923e544f286091f7a26a41a682830cf602143bb92dd93ca0dcc26389c505aa4b268658a149f67233c1b687ab0ab215442d78fb31f7a182288bc41d0066007c013803117fe11944ff820703b53ef61bb80ab0eed3ece33788cf0f561a9a467c36d148a29443e88a51148a18a45c9898a8fa31894521436d86da1f4452688cf14a23bd41f883f707d628ac49989ff0032057c0ae8a430c56262a77aca4d1496294477a8a2b06ee1ecc1ff8a4f0e621da43b188f711f2245c4538fb313ca12549ba84ca9deb29345258a5109b2135c25487b90eca23dc47c890311a2218448b9005201e3bd420e8fbd142a0e243bd911713fe1d2439683d91121445e7de8a150ef6107452885630ab210cc4e286df223a1b8c4f28a47196e2dbc5244fbd883e10844ff8c0713893bd6243932909660d3c1aa89e5138a301c36f89ff142a1cdca2d83990ee241ac3cc86d5222e4232467c7d1149a1e943d68a4f14561cc41f887631206403c467834306e20d9c4e289e508763002467cef506da292c3e88a4d0f4a293c3d68a2b0e620fc43b188f9200a233c481900f11fe239405584d51f7a271421d8355096e3d7437991f51c0d3ef6134910d282227fc08984370731233e526873107e21d8c47f88e5119d3bd6526836d0fa21eb451583f10f4a293c3988ef514821d8c47f88e5119e29343d28a4f0e621eb451583f10ec623e445384d909ae1d2c7fa8a150eda10943c64ef5926628ac5278a4d28e223fc47c88e5200a4cac4ff8ef5119f292c26c84d50d3e3e5465b89e50d760d3c37747d1949a0db4354836d149626a43e88a2b0f661eb45278a510e62363c3b488f711f2245c4538fb313ca18fc4674e5786a61bca467c49506d2293c467878c98071a9c19b86830675233e00f8027083a431c05887768fa326a41fa836d14960d5c1ba8a4f0f4a294424387651206403c259841d0e8a1f444ff910d185627142108a148fa310743a2841f185628521bac4a907ea292c26c8033003e135c01380310f12363c86687b911f2240c802900f1fba28543c08ff521e61d2c4ff8a41086e4fc480c8b8f090a27140ed898b08b2105a1b6c5ad0fa226a452683f50f6a1ebc3d48a2b149e294424387310ec623dc47f8903122e20ec807932d06da291c96e92c886db29344d483f50ca20db435285830dd2133436b89e506961b2c4678f5e86db0db41ba89e51f7a27123e8ca4d053e395c26b84d50f6a1ebc3d48a2b149e29441f887310ed2121c3b188f711f2240c48b9005201e1e6481186bb13ca0cfc4c5862b148617dc2f785ed126629040a88e9504224cac20e843b0fa227fc4e2811318054b763d78a4f0f6a1ea45158a5106a21da44e2910d13fe10dc97c52c9896610ec21b89c5221a27fa958d2b114b54ade4bb84351419) (ReplayFast.packedGroup 6 0x17cc3e68115125d0a26481900f11ee22ac46893f3077e0ed42f3892f0be62862132c653048a012c1a186e909aa33d434989d110ba4fcc33a82890dfe09940338e9e90bb133427c84f709fa272c42e87c70be604544944b5d88b20a9249cc8a7200a06ac26a8a6f140a3e244e680c30f1a1db450d83b708b2396428a8938966308545ad4a53a8d6283228fc33d06c20a0c0f1851f0c22172c53a8b7d1409147e81482730f460d0c3ad8a5b07e21d8c47c88a70a3e1a6437f89ab06a2272406185c08a3f40a426c84d70ea21cb43b3878c85070d840b0833d0a3e0a0c7138e350c22296c1f887310ec623e448188a7201e4de44aa878108aa105c7388a35842a4c9a4aaca1709ba28723e8d02f12a90a0e1b086cf067a147c1b083f10e621d8c481900f0506302426c84d71fea1f42141c3f102c225c446789790505233e4b384dd12dd147e1b0833d0eb643cc3c0851f0d9e1f4446786110c2a259c4b8c13f1c55233e39883f10ece286c4b684810ec64c6447b886120d91f463e88a1b127625b424089748fa318544ae89210902087498c46cf83b629d228fc33d0eb643cc3cd874d06c2078c28f86cf026e49a4a1b846b136a0d444eb46cf94ea0d0c26b84d50c22296c0a194370c1226d42f6834b254e27d228fc75b21e61d9c25cc3f10e620db696d876286c3058419e87a303c61d6c54a8a7707e21d9447b88ff11f2240c430888b200a403c1b0868d151212e43678a27090212d410d8215043a25ec4cd8945094a2e4c53584f90a3e283c879876706d9147e1a1945b16fa08fc0899411136e0d4415489db0a3e030c2ca85c08d9f1e8c1a1875b09b2135c3c08ff521e61cbc3a58a0f14be2df47b28113128a24644db83510696276c10089f689731e8c20e84b9144e127c5ae44b9883e32ac8868a0e86c3058413987a3152a29dc1f887651206403c47c900511ee21843ad84d909ae135454084dd14be0d84507874f1fea1cb451387670f3a0db420e842328fe25ec0a183c3875a0f2c9be436d890241ac25a8191042a08744cd83c312890d861f887a306863e244ed836128b62df41268113136e0db425a8483090227dc1008a2686db087448c894486c323440138559083a12bc21a841f12f6289c3c08201082e27dc06c834b136e1a4c5448287119a0c7c741433d84e6058419e8a3b1ff212dc656433d9462058451c81e3097228cc99e88f711f24014453833d11a228cc26e8a2d0e621ba426c84cd09ae1e047fa849f0e9e27f41f59475138608044f1836d28b609344d383610f1a1a4c426876b146a201c14386cf119912e6518878909b2135c25c436d883a10520f1c27309b2135c0f18a3114720db425b8a3b097312e47fa874b0c2228b225cca3b067b0cf43088a2d0c2a38ac0a1895e86db078c0b08a391466137451686f5267a23e445384b904e613745168ff906d912e61398ff9147628c426c84d70e9e3fd45099473138612e4152861508d6257a25cc41d18e2050c7c6436d9476467419ec9fd142632bc5ce42018f02432ca288b3118a5078e0b084d909ae1e8c0f18a7514ee0fc439882010dea29bc3b184dd1206294c8078f9f14363fd43a78a05086e3f8460089af13da0de4146951e840329d43d18a770e620fc4139875b067a1d8c52988f9120640148078f9f14361e0424f90f3140a10dca2f932b09663004712893b090a27b44c880d70336515a0f1c16103c6135410a84b913322e4c53482010d1a2a1c27c87010dfe18f47ad42018972078c10a8999043a250c0ae821b12ee0db409c93d5094a136426a87010dfe1a9403385c11f2a0804061819b1d7d12e60f1821d042a0fc43b28903201e44b425c88cf0fa1235600f80270e021bfc34c806701ee08240ae80b0919f129438086ff00ce08240ae86088fa30fc43d1899b1f3e261c37a919c89732e4c2f9892286db05840f1821505074b2473841e384e605840f18a7507e20a0c19e8a530e6a1d8c481900f06d912de3a28cee86db12dc25c841d0902432c50d433d94ea0fc426c84d71ff21d2c53b8ff50e62286c3b190271f3d0a0e53a83f104e629bc26e873314a63fe480e87630776121424188f7132227b44688b930dae298c19e8a7083c71e8c0f183ed07e240bc1f289b5152a250c50682831446109425b886f114e184452d932304ce09ac4eb947314fd0a0e3ad84d909ae1e047fa90f30e9e4ac20f1c7a303c612dc7cb84b9083a120c240828313ee260c4f0843d0f02105c4ab42838f46078c25c84811f2e1b648ce89871726362c30441e382c221c446a88fb10721d940f1816114fe136426a8283150e1a4c7ca89b50e021bfc4fa90030a363d7a141c36d0a2e4fd4141436d97fa0a0e4da83790dfe019c81d89f5050e4fcc28a8f5e83c721c447d8765107213543468a8703c62ff434c89b483c7146c28b86ff1e55076e30a897682c30db452281e314560a0c0b08a4d07e21f443d18a4f119e51b4019801f004e00c47cf84b71f2e285420e843d13161e0420b81da919f293c5158a4d07e200cc00f80270062086c10a81db131612943b28903201e3e7c50a878118151f465158a45149a0fc4019801f004e00c43dd87d10436085410e81db131624cc89e845d13fe47ac50a9027118d1f465288487148a29341f8827309b2135c25c887111f64e7452088cf0fa21d7c84d82a4919f))) (q (ReplayFast.packedGroup 6 0x93c20e83990226078c232844d12f609340d38e0b179e44820f1ca950e6e4aac47c900507d610741cb87c10ab215442d789db203226dc7de81e2849f12647b68d43071e007c0188373218e08040a282650c1508061b990c7003e009c12741db822a1f0424c85590aa216bc0a18161003e009c0ed8a7507d64aac47c900505060cf41b990c712760804221824f12d90806173873d071e194426a8f6d07322f9c28a82010e3e030c72c433d939a11041524283a55623e480283eb0e7a0e3c20e83990402113c5ce8a1a8403044c1328e2483b7050c39e811503b62a3c1f5876511f24014100841d072e08fc26c823d0e96184452c4201822a076c0a187c1071e080487b82a4840312641b990c70996445c30441db822a15642a885af028619440b085990402076c7b6842b19e1076e2cc87c1098e0a0c23281da8507154400f80670b8203240ec81d71e623c147508ee103d64382100c1430e7a04540b092ab11f240141f58599040210741cc8113072e08fc3e085590aa216bc0f18fbd0506119413286110c2a259a141c41d071e136426a823d0e961a9c7ca86111d6d078e11f84d903c608f2126c113071e09945f089671eca2482100c1150f8212642ac85510b5e050c00f80271eda110c2158d4306e6431c100824f12b9080626c84d71fea078e3a5860a828704540b0855109b2135c2ac81e3040212643d685af0286282c8148a05141a16643b088ff11f22394453824d1eda0a0c4de842f0de627ec17a8ff50cce3d22141c01f004e0dcc863861512b2093e061836f016203e2126c24f08ca0932127c4c7083a154400f85c101921e34227876d13f5050e2ac81150aa208043d685af0eb6007c879879b02860fe43a684d51fde09ac122936f1f720f6c00c86088403078c08a875b02c2080414189fd21e61e043cd8a13067a0914655824e867b13541b042838402078c19e8a0d03c60804141833d822a1d6c26a90f30f360cf41b0c28925710cf63ad90f30f0204540b08245049e10ec21289c085130f241fd936e8507078c10090e3219627ec3b684b88403078c14189fd022a282c0b08a0d20520fc43b18903201e23fc47288f711a2107426c84d704021a4450482890e121db44fd8ff50e96280430b895908b226f41aa84b30de60eec28a86788513107425c4201941a282c26c84d513461a9c1ab8f950402277a141c41d022a0584122824f8eb643cc3cd84d909aa3e5465b824f146e2a3c4f989b306960802127c75b21e61e6c65b84d509b23e543c0824f13c627d44f089a11fd6363a127c75b21e61e6c65b824f069e0d344d3424f89aa13643ad90f30f361a2c1408cb70f02093c51c89a71b1e19ec47f851b11ca1bca127c201144626d41f68fdd10e221cc41c88e5056a146c37942018e620fc461d876283c704543ad84d909aa2a4454a8a0f21e6078c51d879b07e2080420e82451f2a32dc4fb89b7069e3004813946e84030804122c74d09b208f413586a684031d6c879879b0f02289c26c84d50d160f2495c8cab0549078e3ad90f30f02289c3a6811515222a5426c84d507f2078c20e8fef257208fc13589db136e1a9c21683531f2a25ec4fb901b2b56297a0f1c115152205842a8801f0ab21eb453b85af0b323db40a1c4c708be11847d941158f561ea40b08361067a045421b8425087a091421d81e3083a1e8c0a18fe5137a294c3c0849f040223dc4ef88d106963e743498a09050e093c466869921fd093e35d87a08287135c26a8283049e1d3c0a1947f07850a0e3ad84d321e61e045da826f1381093e0b084d709aa38d44aa8781082e39c412784dd0c4e241c532424f939208044f3834b1356099c7c542458eb6136426b895912ba1e047fa90f30e9e233a08ac361067a0a0c81481150d9e0fc4122896d140a093c1b642658e961bc2127cfd707e209cc3ad84d909ae1d9c3b6872d14361d2c53787632a722df412789030386273480784b50402120c4f6424586c20a0c08a8245049b18544ac4245867a078c1b08283022a1b3c1f887651206403c47c900520520d0c4b58399047e044c30a861112ce1bc43a5896f17b23e244a992f90eda2574100895709061f44a088920822b0d841419029067a078c1a1875b09b2135c28f811514ea28341f2824514461e047fa849f0e9629fc1268265051221c442a8f8913ae11647c6424d893e1e0419e848504990a2625a8215049b302c4cc424589021db41228a7f04ca1e34487891310aa403c4b587d1047e09344a19411136909961f28113027252044a1900510de1f42122c48104e6136426984d70e961cb45da823f12d6401443787d1128604e42ef411586c20a0c814833d07e21d8c28f8361050609cc19e875b09b2134c26b88f91206401480781150e963fd43968bb5047e25ac2ef8a0513f604e424087d112590456481900f11f2229c47f88cb067a0fc428f85c306c20a0c81481610f46078c49c8115140e1e34384876d0cb227ec1228cf5137a0d1c4ef86d9067e28d44c242458f021164100841713be2cc44c2411591f2229c80283f112d60e6408a91f30b6a21e426684d50f1a1dac3b687f9143a2d744e78cf5068e1a4c4f78a7b207613dc7078e64822b23e480283f1073225ac02588a711ee23442668fe11f1209143c6870b0ed61db41328b5d134a1a4c50f828909f213dc27e8a191132) (q (ReplayFast.packedGroup 6 0x39f20edcf2d0a2a1bfc798419b82fa4ac40cd8a550e6a444408a808302c23a14751876903361aec3cc9337090e12444f78a331ce21ed46c5860a83371aec08a80831d0a4ac40b084dd02fa3a8c3b4933d11ee234448b8799266e0eec4f388cd0dae295a0bec11509ae13543d793c8822b020c74292b102c2158c2ac8e2d022a05f465683f1090e050c35d936d0dc6066c26e945d11ee23e448b90050f321d9c3b8836f12aa280436f8f891391066e24383f114aa216447b89170f3248cc3b386df06de273c503835508664c4a0bec11501061ecc2ac85510b5e158c0a186e306d2119c61c860a82871aa465b869e822b1a7c95881611d461cc40418e850ed21ee435483ff06ee32dc35d8d2d0996107408a8a550f1a243c48488fb122e51741d9932c822b3a8c398876925b62162041c17d0286020c9588161022a38b40ed875b09b2135c26a86a90d3e3e5465b86bb033639c43d6879b195a0fc42428e7d069e118c80e872d04221cbc18d905301561654216431ba52a24d20cdc17d0c7e2e4c0a181150d3e1aa4041816109aa181c0558b8d115e526a0bec083022a076c2a885590b5e13dc3e08fbd0c15020e0a181150aa2076c3ad816109b2135c2ac84d5033616bc3e083b50932117c03384f707fe3ef434f891d1f2a32dc35d879b0e5a1cbc3a782830c1202140b3817d14ea29cc50289ed132224ec3a9876106fe0fac47b88ff0106239437686ef0a2a0c6c74f417d8c4e2a3c50689991286416c1f4817d101a238a313c76111fe24044728ff720b625044cb851f87ee05f227eca7f127a29bc4c983f704262f1a27bc143022a1aa222fc11503b61f040a193ae833704540a184d909aa117c0cd83d50f3e253a22fc63f0bfa10b407080e7198d10b60b0841789aa0a0e14185170a2a3872141ce190a363df20cdc4170eb60a0c0cd43bda1e21aa2141c3cb003e009c31f85fd00ce4c0c07b419b8f5a04540a181db082e1d6c26c801f09ae009c26a819b0c7e17f42f7806701ee0214058842d08be1a7c15f8f950d161e6c396874f0bb60a0c51c8e3d12ed0a0e39c87611206403c1de895f12e625644ab8ad5086e0a0a1dec7390ec223e480283bd13fa24c41f5844326c10ef621e8ad5077a085c0e18b7d12590ef65ad83bd1255117e54a8a3b12f629ac4a2933d07e2055410b9024885b2a045198a7f127a25bc1f8843d042e0ef20cdc5fd1c4e1eb408a814303b6105c01380310c7e17bc03385c1018624740b58203299e066c1528caf191e283a20bc63f0b39078e26984d71ba1076e3d281db028604543ad81610aa2136426b85590b5e078c1da8ff9213638b471a85991eda107c8658954876b156408a85510b5e050c26b84d507a61aa42f6809d02c213546d3851719be02ac30441e383b61d6c3ba836f028604540b084d909aa281c50584dd14023fe4231834f0d3e3e544ef41db8eb61dd41b781e303b61e9c4fe436f89b2135c92e41e38f4e28e20edc14302c2076c7fc87a71959076e0b081150286136426a83d10f4a1e9c9558a31146e23fc2cc88e50d3e1a2c35d86ec828704540a181e303b61e9c51b41db828612dc1c4811503c628843ad877521e6282c0ed841f06dd078e0ed8143096e118c3ad877521e61d1426c84d303c60d5c1aa83b5137a4a0c4d143b586de107488e436f8e8a1364269836e83c7078c0b08115028612dc3a2855109ae156426a87a50b5e28c42cc8da70a2e337c1da86f127910ed63a2833d89b2134c01380a50cd9078e3d3814283b7050c25b8463022a2a3c3a284d909a61e9c51c835706aa26d494189d6828704542b084d909a6135c0a1838f03b61eb40f1841d067a0ed45478a39152a296c1f2874b1fea288c23a84770902030c2fe894310da177c74a82832af6266443289f4876b04540a181db0f5a078c20e833d076a0fac26c84d32556405c481823f201e105c33682830e96296220bd2ab1206403c5be8113202e08fc26c84d309aa19b43a589e71f2a1a9c1b3828d123224d474a898d0787035c82243b589b2134c516874b06df405c11f866c867b078c20e814303b61eb419e836d14710cf608a814303c61d0c20e83e5067a2a3c95588f9200a105a19ec143022a076c3d681e3067a10741b7836d07ca1d0c20e83b512860f0c4388855082f172c1cc43c3850612cc4fa84851b1626621dac3e50e860e3c995811f200a22a47f1886f0c2e08441418977133221dc4fa436f822a050c0ed87ad03c60cf41a1834f06ae0d541b789d713ea26d41468269077e250c1da900726550efe0559438876b170c20e89431d2a26645c9860686df10741b6c5cb16f90cf620e8a91152a28ec42c8b7d1206044c08f8121201e25144bd833d06860d5c48c89b6867b0fac51d841d071e4c4c4638485144e266c22c94cf1c8d0a0e1a78c0083c705840a181db0f5a19440f1833d152a28ec141841f2196289a19ec7ad071e0cf451c84370c7e0d8626a82e70ca2134c00f84d700623db428a851b1c1a0d8452d871f0bfa1d2c72c85df018605121b0c01f006213542e185cb206e3b3a19ec38f0ca2438c141c4d51e7a093e28a8b7d1e3a172c2da81c3255d078e0a181db0f5a078c152824d871e110486d41e39476276c21982a483b7050c08a81610ac215442698559006216bc3e081db15222a5453b85990e6e0fac95588f9200a) (ReplayFast.packedGroup 6 0x5840ed87b9018e0acc13484c7097e2ffc1b2c46509b2134c27b866c85671ee4263841d0ac61564159872f0e9a1d2c33386910dba13f41b2851f14b20db4505451f883a147c5448a8b2212282228fc5590ac61b7428f86c30769147e2ac85630dba27e44ee8a8506923d8a1b2d021164e0d921dac5510ab2135447983b489fb15642b186dd09aa2a5454b8a8f150e1da4361878d076a24442ca905e8567158c26c855909aa08f411f826b05961a4436e84fd202e2a5c54782b3150d13f62ac85630dba13545088a0b14120ace3618f810a2e387a063c08303b61edc3dc811509b2007caa082b30e32031caa1823c818f0e1c23280c70e320e1c0f142b38106076c3dc84c7097e04542b1856109b2135c159846517fe11343c3872d09ef1d2c063c0c7096b569454a40c788ca031c1bcca01141e185c4ac40c788ca007c018814d0ac211340d3841d09a62df495583eb11ee23e4430900506f22e3c5f08bcf142e297c89080c71b590de62e589668567020c0ed87b9098e131425f841d022a05842a884d9003e1a9c1bc8e8d047a1cbc3a582b3089e032446c89c913ae26f44a9812116f90ace2a8856309b2156426a82b307b61a2c371833711e6019a159c7b709aa0f845e282811d7e119c1fa947711fe20ec24b84b505660ba44e9834d137512d628d8517055218fc7a24497a02a117a233c9b7137244244d1445f8c7e1dda1bcc02d004e00c475394d683b7045426c84d30066007c26a87450cda066c0ed8343058a0bf4a8184630d4e5504a24832b1f25076e08a874509b2134c33685510ab223cc0bb419b89b2135c1e983df213505de03385510b8203dc85f8303059611bca6b4115822a1bfc2ac81150aa2536a08ac16109aa0a0c0cd81150eba1a7c3d78416822b16740428177022a066c3a3808309b2134c00f84d7004e00c439687670ef6117c0ed87bf21361bd43808b270bbe044c4778fed031202948f186930c123fbc7c5833b08ce46dc56a8ebf1726135c26a837902a217b21bcd33d11ee240448b8ff706f205ec3cc892b0d9a24fa233ca39142627f46548b7c83b704540cd874709ae134c0ed85de88bf066c3d7802703360454269874709ae177c7f682cf057e029447781130bfa17bc26c859d0e5a1dec3b3808502ee020c2b1801f0ab200c40a186bb0dc61ecc84d8b270b82478c7c58fef03a6080c19b847f087b10f451c8a2f12621ccc636443d95aa10f44a1899923e23ffa21ec733267a23dc47c8917200a1e6491391dd073105de08a819b0e8e134c26b81770bbd105e3ae86d1173105de0b08177082d0fa6380877682ef044c0418115033629fc04281db14660fc41f387af14de1d944808ff702ee062449e4177843a05da1f3ca7f14660fc404286a90f7e02ac49e85ef0eca299415ac90102aa3fdc0bd41db804e23bc0cd87b10d52050c1bb8d2d08ce132a0cdc19b0106045426c84d503b61edc3dd837b0dea019c3bb8085056a17cc05586a5201a1a2c1ed828100320fa421e83e722fd10f6502862913090f9e1f389af0c5225fa1f3c3e70e810fa654b8a8314224fb44dc43b3876629e47fe899c87670ecc4c88625131d0ece314862b14c50ad61d9808303b61eec0cd82b5097e0a9215ac08303b61eec3db837b0dea019c81083ff0d2609cc0cd81150aa2007c01887770b82132c04283e901922ffc0a286f10e221cbc30490f102ce054427e843d056a2a544a18977141a2cd410c8a74856b1d8447b890111a23fdc15a8378887b27d449589df040e255a1f4c0850f6e1a4c3dd827309a6135c06181d9089e177c388872f0c1243c40b3815109fa3afc3b088f7120223447fb8379056a27b4314898286f329e44a3851f13390ad65b78a710c5226520edc0830ac615640ed87b5056a1aa40a1806710a61b8a18dc44f0191076e08a85fd03b509ee4da8b7d1345076e0b080830f721c043bb86f50dd213541d9829f059623ac0ed83b500ce133426a83e90a2a3d7440d8f468337020c08a8161033609ec3dc831b07660de437a86350b861354475806709aa076c21e8ea11ebe32f47be443d89aa14547ae8e9f085b072490143e99d422c2c8338b9f1ebd0ed67c185151f010ece00f80270162539c3bb431b833617f408a427b8336107408a87b5056a17f413d42b58f6a4eba13dc01f004e019c07b80b107fe132c6968142833710740418115003e135c01384d50f6e1eec1bd877703360ad420090c70272124c61f81de8337020c3db87bb06f61ddc20e81150066007c0cd831b12e202ac863827b09260c1c222431b8f6e1eec1bd801f09ae009c26a82b581620ffc26583d726f9066e0418a7702fb443c54d411582c2020c742811502fa1c0475192b1003e009c0cd86ff00ce170407b82b5195a1ed471a933d11f2229c3148e71092e0c6c20e90c7205a132a18dc7691f1d0ad60b084dd0e621da42b0803107e2121c3b188f91206229c80794671392030c467843d12f212d4738821704060c6ca5f81a68337045426b84d5033616b49e4419ba56205840418e85022a066c0be87011d461cc43b480670ec223dc48b83b30d4a1b5c73e9337010605f4958816114aa3a8c39881151d0a066c380876111fe20ec03380f711ee245c1d989b107ea021426a84d90d4a1a2c14082b50dae39f4013952f0b960c7c73743b38ed21a4c53d90230676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113418d413b83c6007c01380b101061eec2fe813b0186091c51d8a2d0c2e257a123c4b503c6077c1bc83ed0eca23e480280830f76078c1238a5f12f610d45c742478e6e0fb43b288f9200a029c08a856109a600c44b58437047e0e645da868d018e068ca2889f1092e0f0c1a5812112ad077e4db89ab0c2e253209dc1e3003e009c05880830f7617dc08a80a704e6154426c84d3006609d4064866d27fa1a3439781610276147c24e88d48277021409d8a8713ae28348f88285048e4c2a09dc01f004e04ec24d8877294a46441408351092d058651d8a39134e27f44e18247049a405a097c083022a09743bb81e3003e009c058818d1fda170403380a70aa213642698033053a04bc06482750cda1a3437a872f06763afc0ef8c3f0f762fa40b08a3b134e27f44e189e318de215a0b0c13b133e269416a89a0827727c424b8351220904be0418115014e19440b085610062030c0d382650f7617f42fb82030a3e18941b083ed0eca23e44819005201e093c4ac895d025e04ea127c24f084630da127c4d51eda093c4bc898484cb135c26a87b504ca4f2214ec25d022a0a742e080c306060d9423b429d80ce09740f180a704e6045426c84d30066007c013827508ea1a3437a866d27fa0cec3da84bf0e960a74a88877684bb078c08a8651010605842a8801f005a009c01884d5071e4434746825d0ace33740588fed02da170406481ab089234dc28a8d3284bb0454886874d03c6154400f80270b821ddc06480b108aa41fa0f1c0a70d320452063c0a7022a158401888d5252e080a053c083003e009c06381e304ba1a9c05387b90f6e076c058845e85930d5c6454289929a257c1ab8972814f029c2b1825d022a1d1416494d70d4e078c06380830aa2009c2ac84d511e60eec371828907690eee2a8855911e6019c0138299066e0f1c1dac3ad2a5e1dda164c25d09a64b3214bc40b1381097616482d10156078c06381150106135c26a829704ba0adc3a583d70b2d0a5e14b8115066b136426991d085930a5c08a81e3018e020c26c84d3231e474415bc7b907fe132a14bc1e3018e0454041866705960b2412e829708be1efa159c2b3202e107c92842b394160d544de42978aa215643d985af0eed09763dc84cb079e0a5a0f1c34308c6029c08a808309b2135c26a82b304ba078c3a68e8d2a821a9c11f872d0ece0adc3dc837d0ef63e4c35d833507ea455c807883f2aea0ed41dd8a3d13ba477459d43b587ea55d41dd8914866b2a5c51c89d7144646dc210879920ca2cea15bc11504ba078c3a6834308c6136426b80830566550439687671d1a08fc35381610ac6007c0138559006213541b486e30d160f6c1408019016256ec5468a9713ea250c363848f0116145470d425d81060454159834308c6029c0b0856309b2135c2ac825d136a26e44d9874d2a821a9c39682b70f720da437189a10d8e0ed215bc76713660d0c3bd89a5056e1ecc1b489af1342166424742b78916267c1a184d909aa0df44d38f9307e2108435d944b09650ace26c84d306ee1ee43a282c50cd909762698033003e267c13a89b513464b344db844108cd078e05380c7022a020c2b184d909a600cc00f855909aa0a7c13a866d0d4e4b34397874b0f720da426486e30d160f6c14081e30686135c26a85ed0c0e063c04280e720562ec40f2897683c70a7c26980a70066007c13a92cd01061edc14f8161004e135431f8fed0505029e08a8651010605842b184d909a6135c013855909aa0b9c15987890e8a4434336823f04d25504353825d0f7e18d415b834306c60bfc23186e30e5a1a2c3b3877b0502189c2e185df03c61c7c31f81131fda06ac6e79033014e022c19a88b28c4f0454159874509b2134c041825d056e135433682690d4e15642b183630dc61a2c140954109ae0d0c231872d0ef61d9c11f910d018e0db2053c9b5134a269c05389a286db0db44d289a7243a268a1b6c335147228b4ad589e2866b46dc1f682b1106a20e448b8871246e231c91342b7810609743df811505661d1488680c70616030c0f181150566031c1b680830ab2158c3a284d909a619b413484d507aa4dbc371830b0186128419a86bb2a82135c1e7872d0ece11fc1eb825d0f7e08fc88681610bda18945bf80f7010a147c1f683610eca0adc47b911914c10d8695b8360856f216439a88f7056e245c1ab8799152518965178a3d0c5626221b6c08304ba0454159874509b2134c33682690d4e550406381610ac615641b68b270c4a300c3714625964e158426c84d7006213547c9868b07b60f44396877b0616030c07481a72b5e17b431288231af9189628f84fd1fe5147e4d689b90c5625fa27ec34d06ae278a1e1c9ab145a0d2c4f3436d818e0c2c7078b7f01ed097608a84d905661d14269866d04d2031c04185630aa2156426a87b306e616bc033825d26de1b8c6968c0284bb0dcc12e42b3818e045404187b906e6565406380830f720dcc12e9143022a158c00f85590062135435381db26de1b8c69684cb17fe0f14159814b1f1a0db41e144f7931a252430b899a8787158c2b084d909ae3f4c3c3872d0cce0c1a1b6c56100620f0c0d142b386e6132c1e2825d2286158c2b0855109b2135c2ac80310e961cb43c38fd3066e035c0d188f30401076e2b184d90ab2135461c90c70dc651ea063c1150106) (ReplayFast.packedGroup 6 0x23ac1d086510e8a19b434794d7227a203c80d81d30c0a080c2f083ad071a32342058e75287637a21c6c2030ac615643718e831dde0e3479943ad875a0ece6f58dfb22d237621d6c4d5007e139443c887d1106227c9a0859b0c7a3cb21d0c5630ab20da437184d909ae1354a7e868b07b617b457e83b28567158c2ac809f06d21b8c26a88eb09920dcc05380c7004e0acc07080d917260e8430283ad02ba44f40c78d4702260cd467a91152206280a1d6d04714d10e8626a8083014e06ac28987890b8652b4ae092e302dd0ace1598082814f031c04f8561006205dc3df83991a3e0da41b984c7240e114471980a68733072c041437992e625341a689568397151c3bb417782ee0fa2097cc2b049e1892063c031025e031c04181cb08da1d242fd8601003e051c1d88551004e0de4707891f220e03da1bcc561006204bc0638083039611b43a485fb0c02007c0a383ad079a0dbc3bd81a7180e1ebc1d88387047e1ecc89d85c122d625dc4a6828906c61cd44a593c0825f031c0e5838710fe030c1bc83cd074204ba1bcc083018e072c061846d03561ebc60382e70e9218d404f85130f12158c2b084d90ab2135495c8c2b0b8253541b186e30d421a2c1ed83d511d608241bc90770b365704861889c86f3170426a816f008a462a0b7d5c11cd205bc73141cb8106027c063837907321ebc0188601003e17ec0a3880f0aa203243a48561076a0eb41e683fb06de1dec0d3916b039625f44a9828912ee257421092ee876b031c01883790106180400f85fb028e0ed42a880c9070e18d428987890ac2136426b84572136069c1dd8651014647f425843bb8066007c13c82c50b810ed63a4838709b2135c1d883af079a426a1ccc0c706f2020c00f8551019200c4300801f0bf6051c4078749070e1ebc51c83990bea28ba1ccc93102aa257c2b1801f0ab200c40a38a2d0e6a0474a3885b118da23dc04288ab227603e407885e726da09046a04379818e1d240418601013e460c3d787b306f228f45168a39126228dca3888f7122e45f4509845d0ef626241b7862b0ebe28ba1bcc0c708de1d243d787930ece30ac3d994e123060e1c0418601013e13542fa81770eee0d0c11a839906fa0de47468b77076a128406b92bb06810ed68ee91910842261c3158a1887330b147d24379a3ba46dc26c8033003e1354a7e837d04f23e4c19894590d764b543cc91911236108447d8a23142e51c4497424d86a20d144f140c78106180400f8031018e17ec0a5824d06cb11c47c6424d810613540bb87b30f5e00c4300801f0bf6052c0638635013e144c2b18559049a1a5436e88eb06c3134c26a825d2122166c44e8881216a3cb418dd4fb1dbd09361268777054a0df48df829c849b136426b847129ae0cd4a668cf5213602746b940c7810618043d980c706361dec2fd896712b2257c4908743049a3d9480288f9255625da18dc0c706361e3c4ec40c78106007c01880c70c0205142fd836117c2027469a43618062007c0a2896712b2248404e811f1a69031e18d87b3013e020c2b185590f5e031c9b686e30dba1a542a38027006218042fa8777080a0cac1989070818f0d8418d87b3013e020c26c84d709aa031c1ed83dd07aa426c0bb85f50eee08141a18625049e08d2063c4d909aa1a2c3d783610f66031c1b28379053a11cc152437986e21dda1b2c6a1223a1d1426c84d308e61ddc33683632849031e26c84d50d160d843d9808309a602bc1b28745223a11cc063866c86cb1ebc350436186360e2426c84d7083610641ec909a8637158401881a70636116c903431b8ac221a401884d909ae0c6c84d92068637154400f80c90c6a020c28987891a0a12c48da8d3e8567151c078425d9e6238744058ee0813f020c12e80af013e09961a18776813f099404f875b0eea0dbc041825d015e1ddc05784d506ee432c11a829d9952284c92889fa84bb0974132c75b09b2135c2ce909a84bb027c3ad877506de535c19a8cf50f46136426a86a11f2a432c15287a706fa32a475f8f390566284a04fc7a3013d078e4fe89a30696277a04fc75b0eea027c0f180c302ee45c41a1837108c6432465a830c83c7027c3d3875b0eea0dbc04181e30e5e1d1c3a2801f006205342a3825d0eee03741a1837106c62ec45ec894d12ae570c4bb425d89aa03dc1a190cb046a093c4fe8a130852257a127c24d12b2108c4fd424d886a107c4ae41e38eea1e4a04fc7a70eb61dd41b7808309b2135c84d879108e2118c1a1806706860f441e783c5083a154426c84d30a8e03cc85f866d05a60cdc0f1809d09fa027c4d041e3951e282c80b8ccf14f905de2a3808282772a4451d8357136d04be26c84d721360c3208ac115147609344fe4115822a283c21989da822b10ec86d40c785fa05da053c95312ae0b544ae40838aa2007c0138115014e1c0409786990dfe020c88680c7016244f47d940c7822a029c380812f010644343a286ff0f5e154400f9171019244f48c1860a8107029c08a8701025e1d1434c866b0066007c13a86ff00ce1bd434687b10106158401380310b8205dc061920706763f547ec813b018e129a09dc0a7022a1c040978699003e009c37f87770162019c3d78273010600c493881850ebe56bc1d9412f8aa21564479825d03c6154400f802700ce17043bb80b1025e04ec24990c7048f)) (q (ReplayFast.packedGroup 6 0x14642b1855906c20ad4534893707ee1d9447b8901122e3fdc0bd815102a6263c8a78767067e27a40f78a6d0f3a43c215ac51909f22a1c49f83f7056a1d920e5c0830ac6134c26b80270ab213543af875d0e2236549b6816f1b4a177c0e58b990c7e366428c8cd91fda0b3c6bf86eb06c3363453341cb89a6135c38885df02de13540418d950aa215642fe81890b5e05f666c85191b3105be52580830ac6134c2ac875d0eb64db45248a510d86369204fc08309a635da041c16f013e02bc041409f81060ed404f817d0f8205bc34a85130ac6027c1da817d003e156401884d50c6a18042d487b90702072c1b883670dc223ac8ce83a106c20e240a382a503b203c460d8f7d1e5a38649848e6484bb18dc8a9416f876a05bc350866f0106027c0be87c10f721e5431a851304ba0fb41bd8d3d080a227403587e50a8e072c6fd8dd9269e2d1c60d8e0f1ba90dee04183b506f6151c70e44058aea34f4972850287db020c26a85471c31097626a84d9076a027c0be87b902de1a847ca866f01061f0430086350a260dec00f8031007e0e040e5837d05ce09747be8f2d0e5215dc76f9075028e030c732425d876a027c0be87c101060dec0428381007e180431a8513003e00c41e1825d0afa051c9f181ab018622148918e66878715d4440859a87770d2c4f943b581061c040e5416f82de1a5c041416f82de0e0604f817d0abe020a0b7c5510ab223cc0b7437b813e05f404185a90f8105be04f817d219a136426b80830d361a3c3e087b90c0217d465c837b0e9a43cc7fa87670f360ed41dd816f147226d4547894314d2288c54383ed02aa0e047ee8481050a3f3a0b7c0830d3605f40b789a7134a109425c416f8e6209bc17384d511d61d3404186010c6a1a3c28986510ac2007c018947711f2229c3c691e5083a534c1d881470186535496a841902de035c1a1859b13e222749e0887b19910eee65c809f02fa28ec52f8945136e2a545358a89144e0fc439a903102aa0a141c092c4876b027c0be80830f7243341bd90f309aa1e6c47584d90e9a1f0431a8513047a0ed41d1854706c10ed626c809f02fa1ee426b837b0e9a3fd41c4808309aa151ca4b81ca871305f404f8cab1426289c21d89c086f7027c041817d0f821ee4300868f0d3610141bd90cb093e1e0404f80830bea05f486685630ab21e84370838910ee035c104847d07b60d8c19b43898712027c041860102fa009c018816b076a0cac23e841b03ae17021dacc5328a10dee1bd809f02fa020c34785130ca2158c2ac84d5054a11d423b82e70356030c8fe85c105fa0d8c3708e6b1c9e399460d8841064a388a1bdc17d013e320a11ac06b0ffd05f60be808306f6072a0bec3b5046a027c04187b702fa406c1dd83c3039510662a8855911e632ca1f4c74b09b200cc00f823d0d3609d20bec3b5013e08d4041817d0f6e0fa426381ca87d3126415283e908323e6c222895d06e610ac5ff89588833158401890cb034d0fa6152856109b2135c018844313b2069c7fa874f0c2a28121e1c37706d2539415290cb19210eee1b98465277905f604f8a95013e0ed453b83bb0f5605f21ddc083046a027c2ff894507ee1d9404f8235010617fc4a285f114d60ed453b88ff12023fdc1dd8a0f203638ac4bd811304323cfa1ddc8e51076027c04182350be229ac2ff894502aa0fdc1da8a9114ee1cdc1dd897b078626dc1f4824d0226440c63682a90c6e1bca1f4c09f136e276c7cc8bfb03960da44fb43c381060ddc0e543bb87ee08644e343b5846a17ec04143ad92ce2f84490811f12b108d611a81cb0105092e4ed824b136d09362328f8c839715442ac88f3039508d612685510ab20ddc1b48373075a1eb426388f30686020c26a83b50a8e08d21dad0cb013e0ed41a18c9107763a3411f878b0786184488589ae8787296c4e489ab0eaa279a1ddc09f076a432c222918907750ed61da8a948777007c0198279191e2db450d8611142d0eb61b9803306ee0d0c041824d013e007c26a8401015a131c8658b7f046a324400c818307524fac13c438d871a297c4bd861314ed0e367eb8ced12cd093612680830b520e340e54177803e00c40a5817721a10e361c6824d013e1ed41a1837706d20dcc26384c1075a0e621dac9b714be27dc4ed8f990e6a1d521d6c5630ab21b8c04185a9013e0e841d68a9b15221b1c4fb43ad810613542d48563054a156437183a1076a039c2fa80dd0a2618d4475836103a6080c8c88fd3075a10bc51443ad8106158c15285a90ab21b8c1d083ad076b151c2d484cd09aa03c41208e191cca00fc26f43ad810616a42b185590dc60e8415285130c6a135407380dd0bea23ac1b081d304063f4c8c88ff3085e1b1c4f043a189aa3e0c79a8f81268626fc4408e6b01ce387a1ccc94d12e625f44bd895711be2c221c6c24d0106180400f80310356051c1c684c71a3e2ec21c6c24d010616a40e542b3910234f2126c083013e09343db837b0395093e1e590e8848f154400f8246849b027c2d587b682ef007c01890a0818f25dc4af8959049e405a04fc09f0a86020a053d105049a26cc1aa89a6813f031c04f80a702ee1efa053c2b30f62029a159c083015e0ddc3bb40a7814e0d0c1cc40a78106072c2b1837306d211442ac809f0dc6029c23480c70106144c26c84d309aa0acc70780e7046a) (q (ReplayFast.packedGroup 6 0x135c84d86a9018f2dd404187b30ac2134c0188745066a30ac11f94d706ca069c0de80c6825f00640b58607067a027c0e5816f09b2135c097818b0306050c0be909b0e8a05f4864876701060cd40c584d509a61ecc2b08551003e00c457d8c2b033634140d392b9037a0324a148952833708fc0c1818b004e156409b829d035a09a40618d8b01e203e40f0834323420a041b6417d8106134c26a817d1b29050e2b1855902864db40cd41ad8ac20a7406194d483370cf404f85630ab2050c48e86e324c20cbc07b412f867a00640b58607013e15840cd812f07960f5c0ae81ad112240420d6c0830ac2134c01881a3037a076a097c16f09aa134c19e80830396027c0b586070032066c57d87b30ac600cc00f8559031e4f541e483fd0d524dbc19a87450dc609d46c58365025d066e26c84d72136066c1e6818e803305ac303833d013e158c2b085510066007c3dc81ad04020ddc07c80f700324f54a0883df049e0c0c85f844f08c21e1c5c0827c8033007c01385590062060c00c814d21f20dd43838c3901b1080626a84d3067a05bc0d6816b0c0e020c3dc8401013e007c01895410d4e1aa41b0936f07b60f540c78019029a0dd457d82011922535c5da841486eb131c0ec80f886c3020c26984010ac615842ac80310d061b8c69683691872362c1f080f90306091c3c381a9219208ec3338d61232209340edc94912d218ac4be41ad8f7205ac303833d013e007c01380ab2a821a9c0d686831a5a52920d6c1890156020c3dc84a902da072c31a84d909a613547c9837503b60d847948edb1eb206b40e18eff06f208a40eb882124de39821bac0830f72134c1a180e7098e0794054839886c3020c3dc81850032062405584a902da072c19e863509a6076c20e824506c23c9476b81ad03863bec1bc822903ae20849378e5c86c31bac5478a0b152644245484245867a072c041863502de134c013855909aa3d547898ec91ea60d8474580db01b24a4c72841ef838e48120e5c16b225905be0b584d709aa4f240b58a41149a1cd452581cb02de0cf43b0809f11ee432448b8767048a33bc3bd8a51142a07bc24589e51d221e62122c16b1482293439a80830ec223fc465833d09a6133426a8245148e195c7b98f770c8a15d44644245949e072c0b7833d013e43243b3816b1482293439a80830ec223e4453863509b2134c26a866d06ea27147b98f771e4e1e342ba92f70c2e110421d889b114a27fc5158883105209143d682250cde294431584fe86eb08fc0b58a41149a1cd4134826f135227fc1ba861720a228ac4b1811304990dbe3618f7a83972934397876111f240d447f88cb0e5e05ac5208083003e00c40e581130b9e1c342d88a430712293c3088a450bee052c3a6836e87131cbc041874506df195c52341cb82de05ac520808309a6072c1b78ed883970cf447c9035149a1cbc0b58a410106134c26b84d5149e072c76a8ed70b9e18442ba85b1148a166c521889b0bee17b4441893302a24d0460e436f8e261c6404184d909a600cc00f84d70e8a426c1b78a4713fe04844b18f8d138a09f469541cb91fe232c0b58a41149e072c20e838913fe048422089631f1a27121c4c72f01061d34523865d047e503c35441cb82d6293c47c88a71482185c4b181cb0e9a291c152948308aa28520e5ca4f02d629043088a4511fe23945268a4b0ea227fc08f893325f21db43b48a1514a21eb48ce8a2b0d760dd437789a9068624620b5c08309a605ac0e5872f0e8e1d2c3a785db149e293452389ff07d61d8c47f88f91db2232c453865d0cae0e54384878c839705ac19e809f0396134c26b90c90bbe044c1c485fd149a24cc1d083f709b2135c3ba87ad1fea293c5158a150e621204212876312ea23e44b190051c4e517c4ff43a182d60e242fe8933149a0fdc2f78a430396292c19e809f21921d9c00f802714a23bd431580b11352262ca3788f7122e07bc4f28e9101ae1e6407b848706d228aa1c4c16b148a18dc0b5833d09a6291404186391e490cf62a8855929b50ad626a84d301063dca0b5c4d50106134c7b985510ab205ac2fe85af0106134c19e8d770d521d2c35385510ab217f42d784d50396136426984d721920ad49b78f9307b60f241ea919f071206242ef4389a192158426c84d7004e1564018818f02720e2406c87072026069c91a8ff50f6d0e2607b8d1f01e10cf62a8855902d617f42d780ab07010ad626c84d70ab21e6c1d088f1213630e43df416b8aa215640b585af0106134c7bb82b50106134c1bd42b582d6007c01380b126e60b4416782b507120cf437843898396135c26a8143071217b41e983d703363fe426587be8713135c26a83a11892432215ac2b50bb60e2219ec5db06790e863cd90d8856b15442ac816b0b5e0ad20b5c08309a618fc0b583811eee0e2626980831e4e15d400f80270162134c2e180831db2070c3b982cf1cbe3d5c06d92031d350e0604184d3056a0dee28c8e14856b020c2698f7682d705ac04184d30c7e3dda0b5c51902d60ad21b0c4cd067f01ac7b3830783e21b0215ac08309a638520b5c5190106134c31f8d770396176c8648767022617bc26c84d7004e15647f682b5052232dc05288ef0d220b3c47886bb0f3605ac48e8fc108fe34b424d87b921360f9ca2c8307087905ae013803107ae05ac06b8336856b) (ReplayFast.packedGroup 6 0xac00c808309a6107408a8a8f06a604746698da11eae2ddc1b48f7b0d8a27d208ec2e70056107408a8a8f013e0a7c053866f0106158c2698559096e1b741b78a96822b0b9c04f829f018e535c11f828507ea4fa401580190a260ac45fd834319620d4c4f98a37092a4342063c2e70056027c00c84d909a60cd45da866d1d1a0fa439780c7083a04545bc8c90818f048408e80c68243020c26993bb141904761a9829f05ce0064289808309a6135480c83f528ee407c5078a0111fe240c472900f1ee63d0c1528f571cae1bbc30880690492131c60d81611d36429474a8b570975031e54790191415029e26c84d3003e1c64aa1866c813f0b9c00c84d9003e00ac04f8719047a1a6caa1409f80321a6c053801909b2134c4db89b5013e0a94063866d1d1a1d2c4d1827b13564be408f81210eda24944a689a50c02113c3e040c79366029c4db809f054a020c2698da105ce00642a8801f29ae2ddc8798f7b0ece1b1425c89a1134e0da423080ab8192353204fc08309a626cc05389b71b42006426c84d7088210bc4d189a50e9a3a347fa8b77013d029e173866f0032020c2b184d3003e156434b83350d36550c4d984b70dba027e1b789b880571a5c00cc0190106134c0624019828605bc19e8083039600642f0816b0bee02ac04f88ff111615645c980270056036405380c70a3a134c11a8e9a818f020c26984d50a323c8ca1d8e96814f020c2698f250a4250ec74c402b82de020c19e84d300563ddc04184d309aa3fc2015c16b02de072c00c85f70156027c47f888b010614740158520813f21643b283f7126900ae0b5816f067a020c0e580190bee135c26a85ed0156027c1b381431726134c00f80310056250449a89230e6a216447c8903114e403c063893107e20834490811d029604bc09d80c303a624a41aa80a701b63bca09dc36701f204ec18289288277020c2698027220e2d2a097c031003e052c04184d303b22e241d18cfb12510476491820d124204741aa892901863e3462981dc823b121426980a7096607c420e8e8b01b60792063c7b30f5a093c4a28947083a41f2015c16b0396006426b84d50bda0544055809f06ce050c5c983f70eca23e448088a71fee05ec015898d042228b43d987ad049e297c530841d0ed24dea015c1130156020c1fb876511f2229c0e5801909ae13542f6809f06ce050c5c984d30e6a047408f80c7025e00ac4c48949130a21fc6ab89808057072c04184d709aa05bc00c85ed013e0d9c05583f70eca23e44538b93067a17dc0a180c7025e23fc46588f7122e0f2c26c84d3004e08444af89fd286e21fc51989c30cae3d5c1c0865b0e121a7c37581f3220e0bd43c68f950f3200ac54d412f8f661eb4127841d025e25ec83e897c825f1074227846113f64de450740c7932e25cc5058211146e1184127409f8156135c26a8083039605bc00c85ed07b62e4c2fb875f067a027c0b584d909a6007c01380b10d4e1aa49b78f95025e135426983d70796054404184d909ae04ec1b183690f72426c4488afb018e044c0be8177194e24ba0bbc211145a05dc4d3417d924626344bf81778116307209dc6bb02a203e4053813b132e248c4c6897f01160d4c60e8981023a030c4a4413b814e04ec4a08935128e249442c849106ae23dc49889170f664cb44a2413b814e03e41eb83f7041608443b288f711f2245c802813b049e0a2451b89a701860b2209dc0f90106158c2b084d909ae00c420e909b0f7205dc123878703524324879872f0cce33e46b0813b018625647b28966827727741258491265902ae26b84d50106072c0b780190bda0f6c5c985f7067a05ac269801f004e26644a1813b02fa02c44da80ab01164dbc6fa8331041608440f680f912ee28e46f381d7049d05f64a18a5b07ae020c26983670286082c1088977147205dc12784611a9e28320a1c08309a63c9a09dc1cb003217dc4a1808317262664547856309a615644fa813b042228e43d68a970dc61b1c7bd413b82de0cf404181cb00322e4c4cc85f71286156401380d9015604ec4fa8a8f02d6158426980311cfe331c16781f71e263bbc1a48b9b0346075c7c689d68277020c26984d501ee0ddc51c8211025f3c8c6ef8f248157072c0b780190bee250c0418b931332134c00f8027016226d40458df503e2375a00cc16f067a00641c082b4814f020c26984d51c0a3d5428c8f528033072c00c87ad0eb605ac303833d013e136400f802709aa02ac3538f95025e04eca8180a702fa542c3cf94a4827705ac30380ab298206240c6813b0e9a09bc1d7413b825e135426c801902d6181c05586a71f2a062404281cb01061eb43d2833d09a604ec629819b035a039c05481dd028625320d6c559004e036404184d30e7e3bcc06184f6833715641a1819b0e7e030c0ef413b825e107426a84d9003205ac30380ab0d4e3e540c281cb0f5a1e943ad833d013e129493882092a1603843d0876702fa04ec0f1819b25f226d20cdc4fd077628da0bec16b0c0e06240b6808309a609147ac412f89aa136400c816b0c0e02ac3538f95010653040c48185010a072c3d687a50ac2134c01893eb025e3e340ef8143015206f406d81a70346127c104414386f225ec4bb894b0cf504be08a82a4803305ac303812f015655040b58607025e06240c680ab00320cf404f81cb09b2)))) (q (q (ReplayFast.packedGroup 6 0x19dc323935482ab35a40aa408f9e5a05bc037808f0a32165479a82411d06330c6a241bb85de555a0bccf2d02de01bc04786e902f23c9a047c03d00d214646b888fd286619bc44e889b113e0a7c155887b0fb6023c0e586f9298a1aec28c8575110606ec9a041cb91fa226c3f785951e6a09049548e8280df01bc7888e0102dd055604e816a80df3c9c0aa8f2d1ace358c722863700dd05567938f2d02de055437481798a3234ea0aac1cb05fe0d0c1628f270a3215d447e889b11064d0444f87db1ae2015c03484d1007e531c9688f6b286619441f98155050a09e4158822b107a3fdc13b81788397146478681cb0dd234ea0e5c575007e14646b89433298e19bc70941ada55246ec3f8417d807a1464178915082df3cb40b7817d1e322cf4722417d9e3201a42ba85190b2a3914788854d0072473ca7690af053e0d3437487e30fde4e446e58e8302ef019c793416f9e5a05bc0bb8f1882df3cb40b794991e2105be0b78f190aea14642ca802d0fae1f6c44f859b1e4e019c97e8e8282df14642ca817d1e26019c73d81ad0dd205ba0d6c03f1aaa354c28c80cd11f905f60be81ad0a32072c3748d3b1e4d072e35d80690aea1464a1988fd1ae20ab444e889b113e21ec44187db2682023c0ddc1551e4e0d7ca63417d82fa06b601f8f2682fb05f40cdc6eb1e6905f628c857511fa226c441934100d2227c3ed808f02aa227443d9433055a35c479394c7291a2024468916f11cd05ee01c803f1c7d05de28c94b3005905be5bd83c282d7006402c8c230ae202cc198859302d615aa088c325022245620b5c57100b214f432f88db0efe48920b2c60b023e1822066c0630af6226c44f87ef0fb6033c066936923fe0c8c19081531f6905861208f2c82a303846fb8dfc82870c6415482e906b504ee00c810b00ba00d2097c6db25c104ae1c183850f85049e0fb858503764832090caa7042a08441068aaa823f1d2c87e411d8a5e508c992853b0d2217cc78f4115872a546caa840c7807e139a055c0190216015492b81a31b6a082496a815d02ca47a41d58144814f04ac0018126813f01ac2c092290006483a049d2f32705020e1fd826b29a500c600c8295053600d2016c5191e7500ae29493b0804f14ac9d8401f886e519200ccb7f0106134c7bb84d309aa020c7b9801f0032151c70a94a9110e227c26984d501063dcc2ba80190a264bb4793401f8032144c041856309a6156426a866f003e03147b98b7f1eee009c88686a1015e0dc41fd82671c2a3d5c7a182d300d24b2c14687db0dc2227c9d18f7a804f009c01689db13ae1cc404184d3003e3ddc01889cf0c8600ac32b40318106134c06289d31b420e1c00c8e8d0d3608fc5bb899f1ef60a14a3b86eb2b7100b600f83870e9233bc013866f0106158c2698559018a1b747bd802d221a301c350402d93a61b0c4ee401f804e020c26c84d309ae00b404980311b3a368400f909b0186074c1528efd1faa0a5a018c02d013e030c00fc0190106134c72f89050cde134c04180c5004e00b40d580a70d42366c26a8f731b42367404987570032144c2a884d9003e15640188069007242dc3f387db011e05b40a5874b0cda08fc5bb8f7b0afe0c9c74d8c1b1eae33144798f76814f134c26a80831ee60064289829f015e3854034803912b642da04fc0930226009c04189d7137a276c39b92ab16fa23fc47c841d21b64134465900527f208fc04f903f139d027e2698bb516f1024e01681ab0cde020c26980c51b3a3b6404986a1013e030c72f80a7015612dc12687be8157030c00c87c106e61062053c4d309aa020c7b980190a2618d42d495931eed027e33784d30106031404986a1004e0064a6b89bd066a0fa44ed89c9023e184449486011399024e269808309aa3dcc01681ab004e0064289829f0d3602bc70a803b00d202443ec87e5216e397c06189d7139e26f432187331b3e30f2016c02d0032007c0188033829a17fc0a2402d8106134c76c80190a26020c2b084d909a6135c01884d51b3a36847b9803302da18040568e15007601a404787d9102a00b41c6909b054a073c4ac89670232481c0cc8efc8067134c26a80831ee60314013866f0032144c2b1855109ae156464380332252177c47985470abe1d2c7bb8e1509520dcc350803b00d23d5c14f809128661f7c375884f19823dea019cbe1075900b62ff80188057225c92940278cde009c17380830aa2134c00f80c50d4200ac7a182ef054a33ec06481d703b23582015c4d3010600640578e15053e0b9c019801f04fa0b1426980831eae0e3c26a8f7300d20b9c00c85130aa2007c6a682eb01920a940d583a303ae3b647938efd02e603fc0494027813e0a7c1738019010615442698033003e00b4013803109aa00ac05380c729ae199c08e8115281604840978b770276159c3ca8f731ef63b642bf814308c2131c05541438032144c04184d30f8211e431a85a903563ddc8398f271cbe13ac0eb8efc8277136426b8ff508961ee2097c08309a63682090c08309b2134c26b8da12135047608e82e7013e0a7c0638667014e00ac33780830ac6136426984d70ab22a3c1a98121096e1b7454b86c31b4a426c7b44121951e0a7c00c808309b2134c01984d7152a0a947ab940b098e3b643e087b9147218047fa89431e4e05cc609411d818e0b9c04f829f014e) (q (ReplayFast.packedGroup 6 0x4ba42d086550ca634846928e6f0b8617140c48b9b1cee06cc403861f0d6a2d643ea881112121e34a2194f503d20d6a1c6c0db1d350e267528cdb1ef50dc67448cdb1e85045602382f502290cf628a8d9283c701bc19e81e306420dc21c1cb7101ed0dc60378e1506e20e0a1c3cb7102aa0a921c1c06b019615d46f583b32b12144c5528de086e316541b88e0716e20a940e492110fe242d4ad0437181960d0c07b408f8662023a0f1c06f067a0dc404e85951c2a380c6ec8ce903c6381c120816b1c3d078e037863d013a078c70f8381961e43ea0f1c0590ae233a405985930702144c9c284ef0b86078c9168deb230a37821c0c63d0aea166c44e90b5258e37840e195a086fb170ca8b437180d214645b9889f0fb647ec1b8802d06e635bc2b880dd06f348b47374375a45a3b921b9cecb258e3d5a1b8cb7300d2146444f87db23f63d0c9638ec4822b070408a436582e63f6a1adc4af0a010cf6037851521ae01bc19e835b06ca0dc406e8dd886e31be48fa806e86cb16541b2836f9bb20db61208e1e86cb4d0c44e887b0a2a012c27185c50aea0c8c32a889f0fb6226c441859500d252a4048836522de3a921b2c4d1048236fc5a7835f8d6a201a1add34306be0d6a1b0c51500d200fc85294a9012219cc272435f8df22204701435b8b2a3a241208f4c867b145419a90d70b2a019c74443358b2a019c28a90d71bb200b4747430582da0c12193c01b25ad0c8e28a93430096530a190c51900d2364a182c5c31735099e1a68c0e83b7134484680ff2ada205c27d87c682ef1ffc0acd28f25121784a7c402d96e644040164151a4be181a094c5d903124f0a037c06f1e59043617980be80df043403786f902ee076c2a082cf02b20434037817703b6099c0948f1100860384741806b0df21504167954109a20274aae822f017a1fac3f188330fde1f0c9618fab01f6079c18882c91d7a03fc7778151087e068c0d481e508b2113c1be42c980a630942ec81890ca2297215ac54102b319a435441518a820b3c088c6f90d5101be0bb81db021a0b3c6ed810d00de16540a88e8300d63cd41338f112aba0442086c15902190a0629f807100a6164c05a91870312176461288ef1fda155415f86990d224db481c860707c22f440b441599e3205dc0378267050237ec03881591e22104c05285c30ee63af20acc09d00a635a4611853f00e20bb405a80430ae61fac41994070dd223d4a859271294a0a7c87881591d7a1dcc2e184f10c0e1944594816882b3014c61180b5184a19440ac4281850204362ca812901e9006600c810c856300648c0429d803234720b4c01902d10a2e00c828a8537006492442978032424a14ac0190ef1097e00c825e851300642b5412d803204b201ac01900690a1600c854100a60b2c058866927f64e6c11b82392b7d0a06133817700de37ec03882810aea3c6479a819b0a7e19a416580a51d7a1a9402091c485033c6479a8a991e2109e62a086691f8d05de037859504ce05dc13c8f2684bb013caaf417784ce09742ba85951e323c9c16b81772942145483b8c331d0509f600c88f500e202d402781592a5e1944878869f021249f20acc019009e01c447a952f053e43c40ac825484bb0974793426f8fca210c512425d84ba04a4037859504ce09bc13ccdfb19b63342137c27904fa3ad428a8ee91d6a47f432886e904dd09f62ca827b84d603d213cc5150aea37c4176916484df0b2ca60426b80e2029212ec25d06861344094806f04d638fc6ae8d591bea3c3478d80e100860bec0e88e7f273e01ac3f187e90fca211c44e94b102224694a008599259e15a430d86b50d661e2c37785b3111d09ae12e806f04ce09ac13782778a2a352a137c5150aea01bc6f982fb22c909ae6f78f0b01c207446448e7884cf04a4722425d825216540bb80f4849305b49b94245a0c644ca0efd54d014d04a609480e703b504a60948f18833310fc11e41298252077c2ca80f70332097479685710a9a0c5c7c287f1048a3bbc0eb90a3108601ac2688571013a35a47888f7f087e08bc16e8407230e069c75e80fb008e005211ecc230cbe10443c78c5083333cb412e81991e4e145458b82492356012c75e95651e21066612e8eef047a3c9a094cf190332077c2ca80f704ce15c412e82a50a9a3cb42a094f11efe4e1432885c30252344a133c25d1e5a15347938515162e092400292f700d6227444d88430fde3e9a124d1ab09c6092475e4129905a025c78891871d7a073c094425d83be3a0a126c5cb0c35092e6a48f848493170c0c48b9a848f227444d88430fde21120ccc1df0b2a03dc0cc81df1e5a3bbc74182458ae24a6c8c38ebc83333bbc0ef81991e2a39ec11e8f128333077c7968eef1d06153418b8f85176e0664152423d83ee0972105c6b106320bac170854b1b5506663f888151086066400782dc840320640cb41e3803210fc99941df81b6076e0378dfa839719bc8974179a5ee055e01e806909a2226c095889b02ae220c3ab94a8811f1d749c5406f811e01bc7968e45007a56342ba85190c6e41d20b7c03d113a226c44f887b0fb613942718091048609da0aac2ef0221023e037816f1e5a14640bc808f0d76359c6b181551d064bdc0abc03d00d215d428c84d1113a226c44f87ef11061f6c7d592c329524d040488287091a055c155885f11ae) (ReplayFast.packedGroup 6 0x1ba12ec047254909160358244830f0c040ec9080822b0bd415240d3868a315a00ec02d00de045400e818704ba0b2c33485410222165407a857500e20aec334854127f60b2c028863d013a30940698bef162605b42fe8dcb082e1ba4a5287cf183e22940f3957681a719a42a093fb0596014404e82bb00e22fbc2fe818d082e52940698c1e84bb061c037802d022a007412e93431cbd097616c8e23164e397a0c3c02d022a00740c3825d00dd0b66917889a84bb0c846e9418780de00b408a801d030e2dcc6e94187805a045400e8e23113e1f6c44d888300de00b408a801d0d7608fc04e81871ba6343403494a916c20cdc3378e311cbe42a402d8c22830f227c3ed806f005a045400e81870cd2374c0348b6105b1061e0168115003a16540338e5e82b308ac01a401da93201bc00e818704ba14541918ed90386054412e8515018a144c165806b0aea3e143f98887247219bc0ac850486470b2c31e81130312039c1b988c3197a0a9212ec2cb00d615d49768b5722d2226c0f387ef11063eac9a983110cde039c191825d066a4ba48f643359f0a3b2a12ed30f04ba22542ad856521961b9a191cf851ded061e86b851506f50076a4c833500de027431e86bb047e3a6c97493431cde227485a83371bb20b2c00e82a5030e0c8a00ec1d907460974a83801d06fa39da0c3c2cb2686229441492e91cde1454693863d0392434c25781e7045205b42a380a5064e01cc03a818703da39da0c3c1d3112a061c5af849307c10cde9a1889f0fb6226c441889d10f6145431e806906c200fc9f294a909ca02442e4864e866b526403780dd01b6164c31e85750b2a019c7ab80c51c2a14640348b73113a226c44f90b511061f6c2818b610cde3b6419a82a50eb22e1c2e185530aaa545c3708efd01ae4c3a19ac06916e6227c3ed8b611db2146445288290c7a0724257940d045205b40f68efd16a62e6a12ec1d30606097208ac115005a0cd419b857500de19a47358e23217a395416292a90fde226c5b987cf095a374a19bc02d022a0cd40378e6b1c46397c9569342866b5264268806f066a3eb419f8e9a866b0cf4752411580de18f401681151cd616541208e5523a643ea08ad49900de0cd419b8595022a036c70a4337a5d601ba19ac595066a04547bd43358c7a08fc5b9889d1136227c43d88830fb60cd41a183611ef50cd62ca830f80ce3dea142c0b500e20a1216ccc251c6108f620391c8822f045c6ff41e983d2385208accdb06da019a016c02d022a01bca4f8e5f047a01ba163c159046908f672783211ba615040358575047a38e411a85e1058e06ac0e18e3103124252163d28929f24a3a159c1890216075484b423d845e01ac26881b31e9e07acac492290fe2080471880fb000620b440382d90591078e1a19381061e088a0edd22d0aa655ea0ccc815211900b608a806f1c46393c0cc8e5f03c639ac0378e4f005a374c029854103b6038418488d91caa18f46868575013a0a046118e310386088c20e823d27f6170c30d884711421f3c37488f50d3e0ef493d8018847b01c46858d071a1a15d4268823d0f9e1ba447a950b294a2f4400c90f0847b070c44e90b526aa496486086b30d6a171c2e6924e84470a940f284af072a2c7c58d83f90751076e03785751c9e00b46e980e111b2150431e809d061208bc1408e39036638c40ee804703b62c820f1ce4f0332397c0168dd301c2395431e8380805b18f42ca8b73005a00f444d8e55214a220c1208173295239ac718866f299248b20ccc63d0b2a336c19a8dd3048239ac37c82b2822f3a1c0708f36822b078c0378115022e066426d806b00de15049c285c32512070c0738372833308f437490bd068615c4065863d009a15d404e85411efe4e142e1822303e2484490187f50386072446082c7054a18c43ca81990eba0f641ee83370ab90b1e6e28ee503a60e64a5a42238c7a4e142e182230aea480c0e18aa51d59088e7a792872a2d06860e19202822f01bc08a81e3022e527c0a8c0e71ead045e037815100d618f42ba84d1047a1ba4a4f82c70386011cac48efd06b610740eb822f121a0ba418b87f10fea42d4421801521760b7407d84070c36187c0d085cd022e079c877822286b7070c31e8c4705490b1e85e833d068601ac065863d0aea3b641638efd045e243417483170fe21fd43f788431182226c16f82dd25da1aac2038513112a495c0f3855b2a1618c48228b44858f01ac31e804d0aea3d3c0f592290fe21fd407d90b521760624a8b940d0b860b1c152433d80d60cf47bd423d8aea3e1c3e7415180d60cf47a1411583c605441ad80db064601bc06d8d270a824e142e185711efe1944026809d071a1bac75283a11cde070c8c28e77087e08f41529259117222d44198801022908f66938571013a08f21d0c57102260de21c6c541270a170c2b88f7f0ca218f42ba87cf01b622744528d27216a025c41688292a2e39dc21f838d054a0e64aaa8e6e873317548099130871b503408a81e7261e39ba1adc0db1d1105460f1859506e216540a881e919b60c8e0738e8e83d33a6c0708f5682a301bc0f486e9071a15d42ca851519b60c8c02592e926861944737889d1136062443d88830a8e1a7c271866f0b8605420f4c06f071a15d43e788a51052228c427889d216a18f404284d10b2a145466d83230096))) (q (ReplayFast.packedGroup 6 0xd621b0c7ef062e4dfa19ec5b5116e093219ac63721da5002058c58100d602c2164c1f11d510aee82a81b0856b43c4a524117a5fe4c1477740b183d60802016c0b7021600d200ed44d0dc1006627a8117005a0064058801d0cd230946f0829d9582104a111c0b702160d0c0da805f05fa0e8c11191b30cc64cd213cc2ed1c0d045e28c8575022e0072058c01d016214642ba84f5022f4c2403740b1822e02c2135c29d17d902c60168e14806300c4345402d805a0ad49788018805b007427a826b003a09e40708cd10162031415a801905861aec27a802d0a26552c052402d803a09e40708085068600b405891250fca02fc173801d04f2038466882b500320b0c19e80a5004a502ca1442b584f200641618ddb003a09e40708cd1068602c4042833d005a02a476c8041077109e600c82b50cd2309400e84f504f209ac15d427980320ad433482cb003a15d427a82791d950ad6058801d0aea134427a82c91eae09ac15a42c98162007427a826b003a16547748c890dd60c8215dc0b1003a15d426882b58d620bb48a280be83c70bb46a841798dd61ac40f140b189ea0074135801901620aec00e8343010a05e415a92f11dc90ad615d801d01620d0c042817900320b0c2ba84f500de38ec37482b485770aec058801902230b0c334854102210aee27a806f016202141a1801d01c233440f4806b1b26144c13e427780d6485a058c01d09ea09ac13b8f63003a46a405842858596372a058c2771d4a02c400c801d0aea13d433482cb050a3b9413cc06f095a38ea13bc0b104f20062111d0130bba4ffa058c01d003213d408b8f571ef6088c28980b11d3646a4135c1c700dd02c66d082cb013a014415d807104d601bca5280b11db218f460f816d2525088e08b801d067a15d427a806f25da22743f28d4d1f9505f63f28d96822f045c00e41799c3e3d8c13b8f7a805b33440f4401989ea00b400c811789ea088a00cc1791f5200640be8179022e14f4140817d00320b1e19a8e02822f3ea41a181171bfe151c140c1c704fb01ac163417d85e205f402180bd06c21f8a0bec27d050205f43748cf300d214642ba8aa285030b24140435b838e0b76ac080ba859300640bc82c90662164c0218595048203841a18575038e18f4a6c86e9260a1fa442387e3112653a486092cf0e761dac6738ce30dde1aac35988e30dc621ac3ca85e30c590b262ca80e106dd0a060bc8043260a1f8cabf8dd904fa00640218ea5068606d40298575038e18f4a6c86e90a7a0b3caa08c23260a1fa442387e3112653a486085c30f1213b41c6854f0f720da4371427d803205e47d4834303d105e627a806e82031c5c9e4401989ea00b400c81791e71006600c82f10201088e4df806e82f313d4016801905da040628a91348033040400c817882b34d54a024019820200647b1810102b23ce20f1d26b2719056627a931100dd049e25487c08203049c1118a99020200647bd4101824e088c54c8127044600642b987e311261fbc3f5883305ee010c2ba84f504fa014c2a0806f0c7a04048c385d90312155c30385e12a0248447848ea5021601c40ac82c8820315d42b982f709ea01bca51863d038e36fc6e1854100a61fa442390bb0fc61fbc3f6833d1dca078c20e8f851d4a01c40bb81c7008653a496785690202170c2e6876b27f61e34328890f105e08c4435427d967a387a111c12700323d34375857509ea09f403741578c7a071ca6c412786b600642ba84d110360cf4735401980323d5c093815700320a041118e9a84fb0bb4a5142238dea15d427a833d00de071c31d809d0b26151c6d08f43008615cc17b918b0fd61f8c3f483b710661f2c7d18893259e42ec2e1873b0d560e3413e83090dc63b6411782230622423418a82dd083a412a1c6c5470dea542c3ca879f0c5a49c4a0c42818502381479b80390a3215d431b943086f7178498f42819e862cf470a4177853e0d5ca1780b08033055c09384f5013a00641bd8f391d1e05dc14087e30fda01bc76585751c76071c79c80431b0a360435d87730ad24b3c080873b0ed61acc68d437b89ea01bc7d48e068033049c0ab837b0aea13d400c82f70ae601bca5186e90fd2211c3f194e9259e1aac29e80530b8613b42a7936d0aae4fec04e950b071a01c447a9271294a2f44303816921e10e3619e859501e90066029809d0a7a3a246bd80710502308c0378ec50c7a4beca0187e30fd21ba447a8fa3108e542ca5290f129d242342e18ef127f62f4400c437b867a0dce2ca80f886db0b741148bcd04490d163c68fa1121d05de021836d25fe3bda095c7e325f5049e0bb81570256049c79b804306c23352093c06b09ea3ce402181271dee0db41a287e286db4bec9a58ecb05660a921b0c4f5068b1fbc908806e8497500c762417782ae01ac27a824b0a2601bc0e3817682f30cf472a415789ea00b2095c12b1c0e055c0958e03235e15ca0abc12b067a374a095c1790d7614641a292f700721464035857509a2227444d889f02ae1f943f7812b0fb635b49a84345807214640358575068a4bdc31b889b20ea1fbc1a480ce868b00e428c8575283a23f4a76889b068a4d8a0bcc5190d760cf40bc8c8506b70cf4727417982f2392219fd3b705490cf605c801d89ea007219bc63721d6500219ac0e11d110c8e6c9806e8643259474742d98c7a) (q (ReplayFast.packedGroup 6 0x176c273951712161944781809b06de1a7a12ec1f10c0e2e6c2f08f030ffe00249f3424580023efa056cebd260a38c202bc0671d421614798863903e209742e0831701a21fc43fa90b521762304a7d940d29ee3b8415285e10606076405680570c9902b60ec90bf0a9e09147be80770a1602bc05688c2848b0e8c0c491b926ca3c1407d81b3048909763bb80671d423cc47a4858504ba3df47a484cf103649e47c1427da4b62e6a12ec04b03e218e42c28db71b66133c11a92c30bc2178c3f887f5216a21ec40390bb118253eca0686311dc21dbc0c485470c0e170c27386190caa194c92741158c160454304425381f64afa0d0c3170fe203420bbc189118504963e084990f6d04562db816880db04540bb806d024a15049c285c300de00642b88577230e036c76f81a11d3d049608a806d02ee04942a080530b3a15dc00c8e651b623d1c31b91770ae62e543f187e90dd6224c4238f8100de071c1fe90c10b861e2427693fb0a9e155c2aa838d244a1ee424a838b01e904962a092450b8601bc00c8e6505da0ff208ac17700da03e42b8922d04a601bc00c8e191dbe3d1c76882a91e0614f446d93850ca2170c09282e7022a075c84042538ae242c4334851309e6170c1298b87054a01bc0e48b5084a701bc00c8edf03862d42118c3b9184905de036817704a653c42b880db00b218dc93c948f0b8615dc11886eb03360dd40e192031d49094e0bb811f01ed05de03680f92a6649e431b81771c9e0e04735417780da18dc07c92792a6614a403b805304a61bac0cd8f4d038e15cc02182f7076e1fac3f485c3106642ec9fd81771009094e31b85772a66014c5ca82310496153c612953b0d2242620fdc03903f508c6a4790850a5213d404284db24fe1104650851d111a24041f1422da76250d489341198f8204bc3df406d80da04641168f7d1e6215c429f91871dc2070c06d827d1d4108b679880db1d4207c42c28571291e170c294908500b2461c7708639038649e42208f8327061fc43fa90b52176230430e82250c621e241d9411980da526470e8f31045a3df470e8571023248b477041198c7201a42688f49007a0aa40b981c3011a1f6485a882d161608bc12e82510232186a116c571016616746dc852524fe236c9c28ee10bae05940b981c325223a82036c28508b2115c2a08f7d1cce3cc47a4804305ee071c31c83fd260a462c2e187e30fce1fa49fd92cf217619443b5822d053e0a84153873b0c72071c2a08db71b660a0475080712a5e2fbc770816d062a01b4114885b095e4932116c043038e18e48c593050fc64b3c3b587e921761fac41987e705ee0ff439d857d1b6e36cc41782530016003c115822d046207bc8e68ea11e0a01c409d8ee10b8e0c54036839288b3115c7338f311e920bdc70e82a90a7a3df4034857d00860ff498281ef0b861fac3f38ea110661f6c05a825b02da05cc3038ee1005e0174612814b0ca22e1222bce671e623d2402182f7038e18e41fe93052316170c3f18789112603e402980770a52523c9fd854f2132142c2f092790d223e0c59f85830bee3ac4316441380ee17ac15a85f719c10a167338f31050a4c1c3f48847082653a222ac54f291d11462948d5f00ee3fb42ec869121050a161428e1c8803305c1a58c3082cb16449d88d5f0bde17cc324840102c90ff60e38639076d0fb623983ec871701c4199927117a200d41fe8606823f01641c5811e889f0a2c1694125807a070c0b99259117222d441988010249113621e86850569112e9d3862e88931e743df43e387c632fa017c02f07f90f8e99e8765255632ec1f18ffb18f50fe626284bf07f111162f993fa883f14c43408d2f0d3e0a7c328841e888714d4353444180ee17bc2fe850f0d222cfa08fc0b30ae21644293938511b601f4286867f2762047c2f9866508030a542f787b70efa1004144443d8bd2357c33f85112136338425f85ef0f7213c43ce91308827170c209443b86320bb413790b8886f161c9404433a2de5612214c04527b507160e29146884f018c0aa43db8a620f6c1f944238bd214220fcc1f91fa602dc14443e78a2211ea07ec0fd07cd02c60d980b08843109487743fd80360ff21e6c75b0799047e3af811e883f146c596413b816e04ea024c0491049106e02d884a883314c47904417a78605241d481e081a754ac0698bf2880b01bc79543c3a1960f0a200c75b0efe1cb42de85b90c0d0ff62df816982d217b21fcc58f0d120fde5c883f287eb178492543f3a4324b041f043ed96923db21f5c01b2a1d0ef634483bc87d30fa45b18b1106962d021f4c3e9069e0d3458243e996020d5c59b43e7a196513c7e943df83fe307a1edc75f29d50f665768aa916d620ac5b243cd8e8e3f9a1e1c3c3272a31bc63a842718fd0f0e2548f6f27290ef6a689219227d0cf60e1833c83f31e1420a416f83f205ba1ddd0cb289e105200ec08100390ee6328907a874315ec1d042a3a54201fc15142ab8bc2144c8ba42a3859a34ba121d4b326d507ee03181ee83f307dc31b8fc482df146c267803d00c618dc97b8fc5113a227c0b781f903f621ec3ed93e509ca4da42e282ab0546090c3e243b58a264bda1d9c4a92699030e0f5836b01862eaa1d6c821103e20543f7908a875714cc89f43a9809e00b21d0d305106e1f8c289949286df49ec016435982ee) (ReplayFast.packedGroup 6 0x1e2496686190bc20a7c2e1860702da096a1bdc36f1cfe50f4904436f8af21f3c44d87ef24123a6a0d1c5790d763a6c90487f10fea1fbc04b90bb113650043748f2725da144c7a1863d03ae0c0400c90a30a9e154c6d08f73058a540c0cd86a70f920a641b78ed88337070c7d881e7034603ec0cd83ea86df36d41f942b98b1e14c4142cb912545048e29887b906f64ec2054ce5f1c2a048c054825d050a0dbc1c091b10af24d2c3f587cb1066074401c8e7f0c7a0ae498443818af23c6c0fd8e9286df15e474381fb1e190ae62b482b785f600e411782e3085610943308250850b09742bc80a91e860adc793863d050a4c22091c1231c290a6e0218ceb2829048e054812304ba3a6c8d88f4284bb00647b9871d1ef63684a48412380323c9c7b980390c7a0e042bc81c729b21ba498387e311264c2400c825d0e3a048a142d3070fd242ec3f587cb1066071c01c86b105e208bc8bd82e30622449c0f382251f620884045907b24aa0942091c513276217846af84c70bd219fc98d40a981521c7409182851cbd04363f2810c850b385414d8285054a07441b791468537006479383810af24c24162851304ba02d47b982b900fa16446af93b129ce042c34285eb05363f34a9e91a0870300647b9929f1ef5048e72f812307020a1600c8f73058a0e2c7bd41238152032c0918f2703d200647b982850c7a4c1c3f490bb0fc60794a148ed91f62079c89394df071b0d8c4a841239c2a048c0f28019071a4a7c7b9438da60e1fa485d863d050a00647b48edb1eea05cc7d881e7224e0d8c1798b25154218042fb93b082473ca46fa8331050a451c3f187e5112622742bb863725ee144c116806e815316540788e5f01961c740548f27024607a42bc81c70c7a006401c930929b21ba4263838c8247385479381c70c7a0bf498387e921760b14a0580251ef60cc437c826d284e5092054ce5f1e4e1c740918ed90af202a431e85951c7641cc37480f10e3a032c0f4863d003205cc87284a9071b097428982fd1ee60b1436995030b224ec414c832d023217dc8de83f28573040c77e4123867a006412e8123071a3b5476d8ddd00fa2374198930704da0f7c88d87e503fa0ae4261889d225650921c6c1230152006417e80411ef6164c198838d1c22237489383e709860e743fe953e871b4bec3f490bb0fce1f6c020863d1f6205cc0f380d900c2562c0464123815218f400c82fd03ba048c6ee81031d55048e97d87e70fd22004423812306620e4c0f3838c87274bec3f490bb20ae3ec46f3438da24e3dca091c0411c2e3bfc0b980ff268e4394091878928810e2e37c8d2e8703385476c92fb06df1f8c3f791391d350cf62ca80f085131e1414441a18342551219bc1c90c7207c4613938286431a4c34c90990a9e421218dc0191eb90c5600c8e64861f3b0c38a43038dea00b217bc2f91f9202fa15bc0191ee50aae9ad8ec08517010c9104245863e161c35882ed04de3e443f88244850b0744766404d824a249a016c057050a3d7c78c80191eba00b42b8852524fe047c9c28ecb1d1e170c31d81c32a52186c19a800d11620c1ca49858f1ec500b67af83211eae0aac2678e0700323d741458ecb005a3bdc0268ba0851700647ae84cf0386172c19a804d860e49e47b1402d8a6601dc02680b32a76042c145802c85573d7c31d832105563d5a142c0f900ae3d7c72a8f1900323d7438e85c11eae0a1477b81ed20ae3b2c22880f4850b395478c80191eba14cc03b81c70c7615dc6c382f71d96422402087730fc6462c2e188930f12523c2a785530742142c74785e1045a18b406b8795050a426414c82f703ca069424d9271056e3c7a17bc0770bb254ec0c482b32106020c20b42bf80ee0eaa016c0a500590aae0f88fc4850b014c29993b10bd6357c288807108990a063ae850e84bb14446ca40938c76024a0d0cdb5297a46e20c0c2cb167d01b68a48db50302082202bc06d00ae00de01b8e9b1eee00647b986370aee1b4c94f866f061e1baca9190fa83370e3c56240379eee00dc70a80191ee618dc031819b1ef63c9ca1d82ab1b25066e8ae92f321f500de7bb819b1e4e3a6c7bb80191ee601dc31b85771b4216742998d5f2762036c93c86851cbe0c3c0e386eb29b20cdc5ca80370f120dc42099106833700647b986371e4e024c04dd2791ef5015e3bb80570136066c00c80671d3e01dc741863705960294a608e6f0ca20cf20cdc09b00ae18dc2bb81a100ee49e4052819a8343006431b857700de0b2c2a38281034242d440a94fb1dbe0624461825d054a170c21642819cca09ec99c8ede8137015c00c86370aee019c036809b06e23a0c74f807724f214d41c486eb21f62e5444e88a31c4642d442794fb1cde54ec14f82bf288600b415282031cee07640f681b315ed026e02b86370aee01b42e0809b24f20a140cdc19b0c6e068485a94fb1dca024e04990fa83373af40cd82810b3e0a7c44e94c110f6544a142d2790a6601dc31b85772a760a7c15f8281034242d440a882d005a15dc142889b210e1fbc9c18f08850b07c431b857728024bdc87d8f4d00963c240d9951727ce0eb411284dd001e0d5412a402d809a4ad401642818a9a066c79a859f063e42b204dc01900de068485a809b063506860f885770341026e0c485471e8e012c0268637216a205443d825d0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x9720aac63700fa04ec1528dd31bf6072417983b70b86149c922816a8293374c1528deb1bca1ac4179840b0a96212208bc71d022e066c70f4117867a165408b8383030e37ec6ec8deb1bc20664a5b4117867a37648eb8527270a170c1528dfb1bc2073c946408783e2021c8ed41038d6217e207fd401113602b63f78325278a537a051c3071bb102266fd8e3b1bc1021e2a4937e803702a407f815501ba02a407f815502061c740a480870036028c0ee81bb0c6e451c3f18893007214949d881630bc215e4a6c86e90112079c0db40898a4a4ec42f485eb1abe164403e8511016a1c74893903d065a0da41b1951d1b9644c493d803509d20a5423c87830511006e31b871d0112144400d80d704ba02b200dc71d0af2144429293b10bd200e42f585e11abe55e4893832d06d2045c98387e30fd2224c423867f2a3a10fc89886650822472400d81c70ad218b4a7487890f2a170c0fa8786822f15e475e81cd25f6022e8c587e30f12224c09140898a4a4ec42f485eb0bc2357c28885790c6e391471881c302e63bac0f3867f2af2449c196836906c6547489886650822472407d878f08ea048c1c788bf012e2b12043c5d90a4a017427893b10bd617846af85110af24a1408b80870072055c3748089224e10f410240898d220ca41968369178a488c33840878c7a017427886510af238e40d981ed2a023bac0ba88bf02da166c40a80890116021c0ca9245001e004412b8e4e822f15e472280390c6e0e9408b856929b21f8c12e87890dd2224c1b4812282d749ec6af41498b2201f428885251abe4ec42f58149176205ac1528685033e035c0dd825d228d06ee71c8e451da238c20cfc1e5016a07fc88d81bb0cca19a41d8927b061a06f40cf81db09d200d20ddc2cd1c5105d60f5889a82d7079429293b10bd6357c2c8807d0a2255e4893903d065a0da41b18bc5054a372ca8e8665076206f486591bf0f71052629293b10bd6357c288805d0bb213c40b5928503c208141ea83c7094a06ec92286650bee3fbc0a4416b8a4a357c02e85d909e21a44152811300fa14442bc912706520cb41b19223248a49ec09d81e11c6605ac0ba82c11542022c57f41759c9e05d471c41db882a1e0c0fc41bd89922d220ddc4f10d1a53ca0b5c3d90af24c24976914d1c7105560818595067a05540b583831d0618f429293850b8615c41bc8e77007605cc0de416b82060cf40aa857102fe15c493f816b1d06070c737416b8a4a4e142e188db0ca215c41bc8e83054a06ec7444155867a040c031859502aa0c041c18187210206ac29393850b864a2475e8eef064a17420aac0630ae2149c0bf9385054a170c0aa81c9251105560aa8f10820705ac08185950481040e08181da837705cc1ca81df0375076e06e8e64820701bc16c81030af24c2400c8e011e8e0a9498387e9108e1fac3e58833038e0adc86041038032076c0818f0283b738040c88f47260e1fa442387eb0f965584171840703b63b7c0b990e5038e53a486085cd084105ae0b5806f003214f474f8e6500c652645528f471dbe103c1c38f0282d701bc98387e30fde00649048e9e81ff02a407f816b0476080479a85252762178498387e5113a1f8c44981c70c7a00e42bb856929ee500431681f316064cb211dc1a302d702a407f8fe902d502b601c914725f6045c056823b044644da12ec6370aee1f8c3f28893113a0ed4116423ba15e4c1c597416b80de0b6400c8db10662164c38e816b0aee00647328039260e071c98487eb0fc61fa42b494d90a261f2c42386e90c36170c39d86ef248a23c447188e111f6229c3b0823b1e8e399415282fb061a275460c87f905b61aac1dd8c2884773d1c20e878d2ac21ad43b694468403037473541eb912606de2bb86370c5d03fe07f80a8834700647c040ff81fe1c740d181b71e6a066c03741b7836e15ec0fd8e6a836f15ec0fd8019033639920d1cea500323a7c38e819b8b1e14945c886f90d02026481c82a281ff066c07f81a303d601ba0d1c63d034615ec8b492810a261fc49c290b506f9068e00c81a31d3d03fe0db80ff1da22bbc74141bdaa2e499c909419b8e3a066c7778e770a0e00642b88f0324fe3ab20cdc19b16e200640de806f1d3e018c1528edf03924a2c72d41eb8ae249fc75e41bd8ae20ae41ba41a38ae249fc737419b833601bc16c81c30d7a05cc74f80630dc9066e0cd81a305723cd20d1c0630c7a2d520cdc2b91d4902a60548e1482eb1ac46fc82ef0f96152c3fd40a981520374793871d015209740cd81a3037a18f42bc8e9b00c63bf421b81eb24521fc41d682250402088400890b502ea201ca8b861f1f3e1abc39d842510e9068e0cd863d0af20c040d181d91d363bf4031843703d606cc3f883ad044a080485a84a92aa5068e0cd81a31db2018c11d929c834739cc7688e6c833703740d1819b05ca39fc2138f1a85cb068c74d806305ca0a940e4928f060a4a22172ce9b0346018c76c833f2539066e793819b0356074c74d8063253a3b620cdce9b06de1ba42bc86bb24121fc43fa87ef012e42ec44d92ed0a263d0c31e801905fe247c2a785531b423dcc162819b0d4e3b643428db50682551c1f941a39e4e068c1bd86e91d3615e4358822f24120c943f887f30fde42d442187db11360b9497684070a26075c180863d00c608fc26384792876) (ReplayFast.packedGroup 6 0x165466d80571d0601bc788857b00ee4a840818f3480af3c6400d80e71c8900360038595018a00341a18056801b001c0438e5f003602142ca81e91eae032c00c8f7300ee3c9c299863b03e200347a182c3243654ec0b681bf1db1003600380871cbe006c04281e900323dcc793857b00860e840f781570b1e00341838f7a81130bac33e4087800e021c00d8f2700323dcc06d8e9b0126026a043c00702a2006a008c0612a59001e2ca80110606001a008c0070036038400880191ae9004600d80870036001c088801b000e004400c8f470af601bc02181c705b2536441b83430d76136c042851d111a23a43774087a4f2001a008c01b01ce006c00392790629001e00c800700223e02003c0190022021c00d808901c202642bc82d900de167c44d8157000e537a04cc6eb1eb9022604380110036036c7324087810e00440374087802200647c08019010e00447ae80931d3d021e04380110345021e00d80e70af2004400c8e651d3e040c7008f46800b3f2c0028f908057226c0f88360802300442ca802b0022165404440118022021c79a801b01c2071c03b85291d4a48542e1948f0a9e0fd42854087810e00442bb801b01c23a0ca9980a2810f00440e3863d003615dc03b8529010a54cc167909d02da021c1638043260a055c2b487e90dd21e2485d88470452496425485c3291e153c9d687c0810f006c03b82cf2a5e006c2948077059e4274a998011038e18f4070857701ce021c0548099040607741b592d315e5026600d852900ee0b3c84e80a9013a1ba4221868502aa06140c683e1013254cc05b86e90036014c93d8fcd006a112408791308153006c2fb85fd08aa31aa043c63d02ae010c12540118036039c735801b01ce391400d80e70c6e15dc04e801b01c214a403b81551c46021c0f8881f11365004183800d00220b3c3ff9229213a178471c816d013231ac11092b30a9e0724718948f07320a92002c005232d028e0818f108113022407a409980ee14a48b6402b805600b2044c02d003614a49c288db00ee0c84346909d0be64f3a015c01b0a52357c01580770d261a34222909c806f03cc60a401b806e02a4051801b003200dc7b980890132526400c8f47007a0aa4066851311b64e1432885c30aee18dc0ac859f066a22740d5882d21020b9c97340cd80323d1c15480590ae23e046d8809d04863a7c2c982e902b215dca98831111e2197a04cc0a30036006401b8f73013239940668513248a176414e8ede819b444c8ec40998146006c00c80371cca45dc85787e5113a047a044c0a30036006401b8f7301125264051801b003200dc04c40898032399401c86eb0af2033433482ed04de0c6404481e2819b006404cc6eb02863d1a044d1c30a2621344334037806e03346ec80a300360564a00809d1c2a33a42bd80ff1c3e18dc44d8099011103fe01b80cd1bb215ec051801b0dd603fa079cbdb185d00de01b80f30ae205fc051801b006e0334079816302b24c020b1c52711b61944744803d05520ba497388331146047e0ac940081e71654051801b068603cc066c037019a149c46d8d5f0d1a047a066c0a300360d0c1b940378146006c1a18595006d028e2ca8265019a058c00c8e190146387c6748ce5292102262c78681254214c40449174819b03340ca80630af6146c0ac9192832b033405185950686019c7528595060505661a185950dd2015a051c19f032a066c6fd86b10336133c0518158832b065406e8162832b06ec2ca819506861bac03381b71b8e37240f88f51272d06de2ca81950686019c0dd81b6832b00640dd81951c3106ee066851b274622743f285950686019c69494a11c4506de68b8dd8833f15e431b879721f5066e066851b099e13820ccc28d17d906560668dd30e3a006c0668163032a37ec1198577008a133c0ab80a31c3e144c2c78284832b03346fd801b008a133c31b934f0fc61f9444e92630a264ec42f08195253e033470f41958af2055c4499276830f45bc8b141758d624d54a5b416f8a265024141416b808a059626784de8113018404440cd819a058e00d85950eed033606680dd02c50336066801b0e3a059400c8e9f0d021be42c78d270a36133c97b889d26aa0a8c355903882cb033400d80630a360c8c37c841e819b006c06692f51d49033600d80630a36364c01f851b1ac6359c06641638036146c0b1816504664a7c867806e82cb058c0b2929f062905960b1801b003200fc28d871d057238846818cff019b4bdc0b780cc82c7006c0b1851b25ea433c79a41638036146c2558e6a82ab1d7c1404123859236ba00dc01b0636048c00d8f568247006c0918511016a1c742938d5f06e615c446d93850cca1a340b241498b2a045a091c01b0b2a03da08bc6e9005902262f087ef1126033c316831129dd006e00d80890151021e3f780868153006470c4089803602a408b80dd0152006c091808882771f9440a95352609048e7f48116811302a400d81170246055409d80890291055608b8e1f0276032c6e98deb1bf6561c02186c9058d05266ea8ded1bfa49046f1413b9c3e15e40a441238152006c08b8155022e387c09d80898af218dc6f08dd31bf6073402090890112462c3f186e90f12224c2638122827701f42888223027649ec99041559c3e05540f28bb11bc20a946e98dfb00824c1417984df071a)) (q (ReplayFast.packedGroup 6 0x3cc00a8e5e8067042c02d81d5074646e49ff81a1006617f40f4404b821e0056025801504a603ac0a8401580960054020823504a603ac0cf806324561fc43f9881510f61f6c0a781b10131053e1a1846301d6015404281d302160ae40a74235808208d4129c0f3060508d691587f30fb61fc443d858503b20154031808501d60c040648555083208d404c828304a648a211ac1d900aa0214085814f85064afa025c0150096021406580ef19ee0ae4720851702f21bdc2c5803f0511051e28b8581007e450482e90410fe6194414f888705461a8a025c1f1002a065414d922b0fee161402586ab22bd012e37e922b0fea23042c2858b0a8650ec31c85e10c6245d43ca814f1cc9005608380f3020e08d46e98e45002a07c471c86390366161484783ad1162089486084a90f121bec31f87c0802b15142c580411caa18e400a82a50392095c6238e64802b161472a86391a16341c6848d0d021606440c4804f099e044c8dc81d52026393c0a291e9028e012c1c785c30ba625843968317045e1a1c96c9161002a399211ac10701da374a083c195056e0c0a00ac7f100d608d485a882d002a17942f1861904b2041c5ac42b781ce0562081c639175d01060818ed90082141c79341038206010416085430dee162c75e943b0bc245d415b8ede8583010408180f3058203cc04280cb01de032c11985170686118c28382b91e590b0602085071c89040e02081490b3a00fc042815106ca0a0c08182b902850a2614487d710f23dac271816d24150ade01f851705121f5c43c9369248613920a7c517029d0a8e33786b88537021414d429d853e548214dc0cb01dd040e1a183028083010470a8041053638640358de10b9654a46fd40f38ade5222020c29b053a03cc76c8f730b0201ac79380e91cbe01040f740f38606040c07380ff01e609dc00f429d85360a7415182b701da0b0475c8ccd1d650b0676f804524610ade151829d05360adc79680ed199a3c6215bd00b05390a8e0a4829d0b9648540a8429d85360a740748e311cca172c03595291c890a7618180e703290a6e93c8e1524f20a746f0858f0a560a6c6fd429da4f2056214dd49322c50a562b6941a8513160426887f90d56477a0efc5390b1615b437b85af0d02077a142c71722f1007637b93d30aaa162c340801d23ed09760908a9d04ba2baa140c58503f6386a137c5c30a7509962c4949284bb05b410e821684af07c4a49881f2819092e04f8efc842f2ad45df821715e5091e2c5852d15f1090e7e18fca8477161c0f8844b2705088e0e384af05f20bdc7e587eb0fd2213c85d8358840306cc0e3817683ff118c66b41f98536055a0fad21f228106860ea81a0815b161c05640ab83a602aa0f9c43918c1077e29181de805f18349ec4029805200ba055c0b7015507ae37c82a28093172c02441e98aa616ba0f1d15b01a1077e2c4850d292a005c9ee41db98ba2f7c1ab8c54839f0aa402b4007800e0fb20dfc0070e4506f60038eec8377001c58541b7800e34e20d1c0071f05067e0038f6c8337001c7344195800e399a0c0c0071e6505fe0038dba82f3001c7214177800e38da0bac0071b79058e00386f282b3001c70e4157800e3d220aac0071ef905460038f308293001c7704143800e3d7a08fc0071ea904460038f60821f001c7bb4103800e3dc207fc0071e4903ce0038ed681a7001c77140cd800e38ba054c0071d75028e0038f78813b001c78b409b800e3bea04cc0071e09025e0038f068127001c7804089800e3b72043c0071b5101be0038f4080af001c7874037800e3932015c0071e95007e0038e5c8037001c7294019800e3a02008c0071d4100360698036800f006c2ca800d19b6004400c84cf000e007c74f927902f20e2200fc01b0056014411f800d0022133c2bd806f05960224043815902ee024c0c0927902da015c31e87cf0b96070c44e88a5216a025c4148623014e08a41af801e812700440ac800d00323b7caa787ce810f00440ac8087054902262ca8011068617040064087802212bc2bd808880df15ec00d80110a9a01bc0ac92791e6a091ca5740578022024c772402b80ae006c2ca800700560dc400d8595001a336c00880191d3e001c0ac9079113a210c93c86d5071100ae02b801102b20044015907880af00442ca801b00de003466d8e831e2249e479a857b1629004600d801100323d7403b80990136029476540118036026402b8595001a336c00382c3010e33440088e9f24f254ec1c48e6f23364222008c01b001a015c04c82c3099e004404e92792a7605d4772409d802215ec00d8595001a336c0438cd100ae011404c8edf013a0292008c057010e026400d863b03e2485c00881be8133165400680990172170404c8057003616540068cdb0146026c05493591cdd02a600d80a30af60b3c93c953b1dca040c762409b8132026c02b40a3803616540068cdb0466144c00c80451d3e15ec167809b1dbe3fb404ec06103dd026e805800c8133015c00d8595001a336c0438e8f0af600647ae863b03e249e47b1814918ce167a043c057003616540068cdb010e006c073809b0036039c00681c30b96026204dc01b062a4d647184099801a133c04e8315057239ac1838334810f039c7114057803616540068cdb1e32015c1198513010e0b0c037953b21663af2043c00d0036) (q (ReplayFast.packedGroup 6 0x79c0a28587056208ac19286b103c5018e0a2858702b2026403181b324524a3c94480fb257901de43d80c680e701cc0e4815080e7054401082b70c7207c40a28587245607d43f8816d216a09f491587f1102a427c04c4021819601cc01080f703a6042c0a28143063e161c0a892d903121ac43fb909722be043a039c099028a050c18f80210096032c0fb820300e6067c0ec833b15d206cc0a84073828a0cdc0a8406f8d62457a010c151028a050c0c181490fe2070c31c90b51086093436a8073021d005628b84e48003008407a804b0002068a002c43300dd000600080f503f100060028015058603d405680b9019601dc299953b243606fc054816d037a00049474005819e04542c380f5015a0224049840503120c9435891b9036e0012067c0f5015a033c0a48189038e045400a82c30b0e03d419286b1255200143f882e705e61f940cf9061074646e4a0581290135033e03581150b0e03d405680a91dde062419291b9033e074417991a7019d045600a82c301ea1ac408a953b229606b420241158d6203d4056914b015103d60768015822a005407a8045037a3c6208ac0151a2e03d200ac0f509b600547b181a31e6a15146668f810b12439c29740f58172032c08a80f482471a64016411580960214056811502c207c40a7926d1eb2071c90a8639037a0684000881f11621ffc9478123044904560be81b924da091408a41b9815a3af20bec2ed004205f402580ad242a3f2c2e187e30a76068476d417d82fa49b42a2804b05da071c0f880bf20921f8c1328f7482fb4e0c0be87f082c33acc9368f12829f02b40fd8ec8804300840f581b924da05842c3814e837306e40568d911d7900860dc802102c107ae0dc8d9102a106e60ac81b9008a05840de8dfa837302b470a926d1bc100862c386b1004244e20b0c12b0096018c2c2803903de3cd2056c1b9015a14ac0b08589288a42220f4cba317ea08545f8411d823a03ba0b0c1b9015a1624a6581b9015a14ac2c48d651e4e172c8f9933902c2194431a87890dfe48ec34f87c1024a0a441ff83f6815b012c0f480ad1e69045600a8f28815b02b42688114815b07a497d87e3009602b479741e983d207aa0dec1bd260907ee8f3853a83d7012c80581b904ee3dd490a826f050107a684481bd8fc606863f781a08373054484487e30fde054402581a303430c9496c418380964e0c0d1416980963d8a0b3c16d200105860e68620828b012c0d1412b8096387a08ad4df025504360d1824102a9041e9ff8056820705840c040f1816a09aa052c5831035000e18c82e1000606e2009c2ed0072160c8e091cb00263eba04fc58503e2040c9154083868606d429e86f922625472039d49902ad012e00a8af1009501b66e985071c61012e0a8804b01e2012c0368099013e01cc0aa406d802a02948c385530bb2420c29f818900960174065810b056601b40a5819f0356020c7f68061240204343f840a582a2012c05280f19b220562052c151009601cc0a4827702a901ce00a80530a7e48542e184ed0a9e439c15f404b802a012c96381948097041c0a88507029101062c293a122bd00863fb915e802b0054010804b0229008600a8021014a012c08783430082161403980f0824743041f7873b10c502960258015014a045606580b901dd0296052802100820d0c23180f18dfa163c2958b9123ee1a048ba81eb0046005c211832f207242ac86a93d3048e17dc34f874d02950296010853100420c0c2c78b910686118ca48404ba4f20082019c3f90555008637a8020804b060c0c5922306564552010c033002a02e406580ef002a02e4010804b01e2078406580330082062402785430c7e01d48009043022a00a40128145014a23bc8f040f18066005405c80cb01de010400a80210066012c2c580b90196062431f88f300ea40042a985d30bb617b412781672a0a30ac3e0404b8066008400a80b90082032c02583d30e5617b403ac63f01de062413f404b8066008400a80b90082032c025863f01de4f342e192151e4d012e05c80cb01de162c0c4863f11e64dcc80085530ba617b40b39545074a41843f18075211e3c0a019c021002a02e40208343009603b4078858100e600cc03a87e32852048a0a7cf2703f63852091d0af08a602fa039cd5b03f607fa019c0210b1601040658123006601ca091c0150042012c07680f104963c9a078cf231b223842025c021002a0104076804b0686118c89b90610fc61fbc03a8f2d2456386203ac8830fde162c479855526da18fc2c0806b1f560c4437086e30cde1a0c3cf85052446178413f404b802a0104010834308c603b402580738a86162c31f84c711e61efc3e0935b0aaa1e7c96682bd244640042e983cd06ce4e1a025c34308c601142a1858b0172032c162803326ce5504328804b0b86139c8c688791bca1fbc091404b85fa0e8c02d8275046e0fac862841b0306488c19584bd28490086016810f002a032c1198283002a032c119851300960104167952f004a0624010804f29ce48e414286490cda05a42ed860680970054020810f019608cc14180cb058a08cc28995410096067c02280f10d6e0d0c38e8189014a0c9c030807500e60e9c0a781d1241a079c8e490cb185650aa0a7c0b9059206f490640f18196160474e404b858a02e417e940b004a029407840158096) (ReplayFast.packedGroup 6 0x1aa002c1590022036c0ca8159002200142e180e107fa025e1768142810f14440434093a932043a044c011000a176466d810e808f4c1c3f4884729d1002e17883fc80130e540e0804705ea0aa40b98009014e0944401800b0fba0232004c173106220cc40187df2ace002412d400180023492040c0011a4101fe0008d2280e300046ec406f80023a7a035c0011d3501560008e8e80a30004741404f80023462025c0011cdd01260008d10806f000473b402b8002388a00cc0010031007e0008ea480370004744400780023452002c01100fe01bc0038005003600ac00f804b033500ae002800700de004400d82e9045e01c4021802b235a0a2c0c080a30fd61f8c3f387e910663e8c4008847006e025c02480d3009e0624a97829f04a20e3c02a814a806f001c0378011000a006c01591ad045e028c14587e9108e010c3f5883303020ba4038808107520624a979273278500ae1d281d100d654340cf401b8022038478c811f003604440e3804505e2468a002c01101c201bc00380051e32047c00d8433022100160378007000a067c0158051006e0224022919b05da03046cb810700d5022617686b1012603fa01bc06f000e007c0bc803727fe061c06640518056001c0378005033e02240bc803702ee0804028806f02f2001c00f86b10b06061c8af80cd103a0e8c0c4930d247d022601586b1000e0bb41d280890127365c3f587e30f964c547db408981fe01148d1402b800e01bc002819f002203840c080a30056066c6cb87e30fce1fa47d18801108e022404b804904f6034a044c007014606049ff8081a9f6034a002c011010a01c41758005030205d40bf80a30056066c25781c91b2e01143f187e91f4642ec4238081012e18e41fe94fb0452434c2e480d302da054c0f383a90216402411c83a7047a111a040c1b10301001600285830416026c0bb84331ddd001600280ff02d605e2002c31905d600440388639000a0144040801f0a8e088a040c58306321ac40088071099e061c8b791610fc608ac6cb83a901990016002803680ff0384181406f81b60042035c1cd037d014e31c8150800f4664029800700d645cc841853f09da153c2aa801101c22364037819502ae00440708043017a1fac0a187cb0daa068a037c0d7244901ae00384a50eb601bc0088ba921e2004400380e10a7e45cc1849083094a01bc0388bef1fda06347fd8205005a1e8c3d594cf0786067a003c01100e2014c29f84ed0a9e0364841806f175202d4003806b17a200d401480810d1a1432035c75f07920f5414c80f11abe00a2003c01100e2014c070853f09da153c06c9173210601bc5d4800707ba0f241ea828d01e23fb40168ffb0022038446c83090c061ed43d7806b03e611f40cf406b83ca07740ce806a800f0044038805301c201fc29f84ed0a9e03648b983092106025419c951f078e020433286992a5e180c1d787af000e11d40f2408180220384016407f8a7e0044038805300fe09b41998c1f00de2ea437a9541056901fe008807104da0ccc2c98c1f00de2ea402980af09da13c42aa82d107c21a649b6406f802203840389083030a048c5f7406b86125452008c001002101560e392748097160c58a40418a86012a010c6ff0f7d0006010800101d60102026c05503a602ac064404b8dfe1a9a020c0410b0e01ac0f8804d01a21fdc010804b000203a470385071d9649b40378f56809b0c94020404b80d618e4020858703e24e5c3fa88c10c620c7c010804b019618fc19d804d00fe1bfc631407f895218fc3ca8632809b01ac06581f100820c7c31c80210c7e012c19d89eb0b0e4e5c3fa88c10c6242ec11d85e10fe2089c0b6804d1886318a026c63f20dd0106026816900d607c4020808101120aa403f8517007e4b0c827905d0fe2239c321887b11a6138c44b85c90cb10206010808124da012c7bd408980fe0104035803f0a2e4e62040c07f008201ac1a1804b00020084065863903e2141c31f808104063abc05880c305aa0cec5d6408180d60104283804b0c7207c491587f52176503476987f30fb601fc01080010ade428c7638d311f76012c03585071db501fe0258f8100422bd40004041808204aa035c0210a860004035865111b601fa035c04d010201ac0208dfb1e323c448ae803d055215343f8882d25cd020601090df00ff01ac020807f1e4e161c26791f91bf501fe010800101d63c62035c04b1e69013601080eb0001010600080e90041000601080410002032c026863f00fe49b40318e651c6201ac3ff92b30bc2092203fc07f0002397a03fc041004203b402580011cd6013431c80210002032c72a823b0342178445894fb00ea38c2026c0011c8900c608585430e0602dc3e08125009a1edc1bb87130e42183c8ce890b0d4e06a402d94bd041200c42f5827e80e70f2c1eb807f07b501b60408685086101060008dd3009639ac0368e5f008239548ae87f70b0e01ba020c0010042391438180731cca14ac2c48d091a1a012c735943b013e010431c85e10d7e1b2c28591ef00fe18fc7e6933f18c501ce0008e450042150c38181f1028d01b6000802124da01b472240638ada18fc9ef870502390086000819500c6054403980e7004101ce0a4850702b1018e01080b301960154039819f03b20c0406480e70aa60544031810b034e4c3c6da84070412)))) (q (q (ReplayFast.packedGroup 6 0x201ac00b006900c60fe80008057035c000402581be000200fc591000100762c68000803301f40004013809e0002008c309001b00340088150801b0044006801301310036000801f035e0384008800d03da006400e8149004a067c015810f02de000400f80e10006429caac91fc805700040088019003a0524012819f0746016c0f6801f035e038400180390bb202ec029813b0fc620847d18dc0804b000400f80e100060aec0e2401d83da415c00f4019802207b400f801920ae052200cc0010022055c006929f00020044006801f01c2000c0aa857d0032043c9d987e311064b3c37c802b0d71006600080e1000600440aa806909a2003400f81af00720bc411790b70fd61f8c41987c301f6000402e85d90b260384001801f00220d0c38e80390df248b4612801d0aaa194412c838f02960064012400d801a00440d1400d8022004c04c8001003e038400180390d6206bc006402f9e4e145c796401f8002039400080dd032900660008c2311e9004e00080130b260cc447880110e0200741a1871d292200640708003032a05440aa8039260e0d6c26880690afa1f8c2e188830ff21aac47a912f0cde1a0c35c8505003e043c2f083cb005e020a009c001002200640ca80e1000600e4380801d06861c7400981a302a2014c2c886d30d0a01cc2c19307038e3f34045402b8d56072a00fc00122362fb200ec001010e09040478174803303740004013821a0002008c0e50001002e05a8001802600ac008800b24da0074001806b000201bc38d80ee8003007400c80010aaa004c20c80ee803b002c008863f279a170c009802b24da01ac028804506b5006e0b391c680330004a448010802700442b785431df203a4000400f84ba048410b821904362ac2005c00f0022026ca44800a801f004c025800f0055004e00580f30021002e005804b00d60004008800f01d200aa007d00b00a1002e0088af1001e002c01580a30001002e00885c321be0144005801a801f004429d800115e20042006d58320b100261a58bf68003003402a8009003e000c2c18001010200ac01c8051260a071c31c87e30fd21fb48c588932176211c3c494e90e76003c037801300d6133ca7d915f0b8a087c02586ad117a22b400c88ed0bce05c411040198022014492380370c7e00c2009c0630021003eabe8050801b002400f80130005002600f8009001a0044075805500b24204173800321be0abc00d8651007a0aa409a400d8012000c035800f002201442b7800d036600dca31804c801b00442b7863f0a8623cc2c48019001a01ba007c01f00d6000c01f80110ade012c2e58a3f22ce4f2c037400980220024025800f24da01aa007c01f0022002402580eb00aa000c028800f054a06ac0e98037099e12bc31c85832a4e2084413881f216a2054403884f11264304a6e8409085e1b2c35f835c80130144001800f054a06ac008800900d618e4a7d88bb105203ac34e80548013014400182a5002203ac0088537270a170c02a800921be006a007c01103b2075c0258037001e170c2e5941f00d5003e4098050801b145c5b3400380e202cc055809d02b202bc0018dfb038e02b405f87e921761fac3e588330fc602c403f8ce319ce0ff431c801d0e7600349ff81d50612380c5928043235a08bc2d485ad1c3e2c8459580bd2812385470c85c509ba4b3c12a876b0d660d341ab82a705420db4387400d82b237ec15284af0156071c05680bf0c721fa485d822902da02c480040038156379405681590b1a027403f800d0616381c6f582a50816000c70f86fb01fa078458e400d9bf637ac20e80ab1bca02bc05680b502b2027403f863903da02dc18480b31b2e0ff404b87eb0fc61fa49af87890e761f2c7d190bb01f6003c1c28105032e0894203840d095211d423c839f0282113c00682df19ce0d12006c4a906220d3c1a5800d0b5a2f7205bcdfb1bd602ac05780b1013a016c1d18e070c72365c3f187e91f4642ec6e040af815e38540ac858d016d02be05580ad1bc2172c05740bd8ada14e402e84ec816f532c0ac40b3813a381a058c0ab0b8602b4057c3fd1bf502b604e8278815701fc6e9409d82b203940384097838e090c30f407f80e2037c0ac407583320f8202fc0970329013e2b6948a80934754316401d9af23f2a003c05f0b16027400393a50055001e04e80ab009e017c05c801d0e560f4c2f6807f0686001c31c933900ea0122055c0b900be027403f834324da0a54024863501de09bc9ae409d80be150c03f83430e321cac1e9929f0bda037c071863f1df22bc42a986030c12170c2ef813910d202740558d5b1a9a0ff2055c3d307a20f3c1e2951900be4a7c06f80e315e2150c31f872b07a617b430185c31df2154c38c85df0c1204e4434809d008a192c16e409d99ee34046658cfd0c9618e401f8517269101fe0da8d8308c60394027405f8c7e09cc03f858d01be150c2d7856d00be35946ce84331a11017e1e787250f4209cc6878d6b1b4618e41898428803b18fc0ef804f08c60d0c00e4013802600aa00cc0190b1a18e4028401980be18e400c405f8a9e164c2c880ab015a019c268810f00be18e404e405f8cd2017c8ca40ad8c721012055c6390205029601f8164813b060404e80a500ad02a60e7809c814f2b5c64a82131779028e0748010813f1c9c9f0409b8ada) (q (ReplayFast.packedGroup 6 0x2ec3ba854300a2006c2a9803a8053000c00884a9004202ec31f86ff0f821dd42a180510036154c80086032792057c014872727aa00ee0208f950096003401d845b0091014e008819480a31e4c7e88100801300240a8402f811e17a431f80070dfe00d47604009800612a40288081002602ec017800880a3004c37f863f004202ec004933f233e00bc252808280970fa4238800d00930124200835704cd01265ee8bd3069e2f52022c3d5078e00da021ce5f0a2e399201ec011007900ee0d58ee6806b19fc04b402385da098200bcad915be0d5c55e4011802200940a84011804a019c02e8005021e01642b88043007600440ab82a90a7a13bc328808b0166068a008c0670125003600680110112526404c4011804a003600682ed00be004c057800d0006006c02a8081086601f2006c05f002602bc6868053099e00340088e65004e02dc04085e10bd219fc73586b10b06015c31c863f0dfe426c75880488023017c0518003002602bc006851700ae202c71883a30006145c2a1841d047e18e431f8c77202e328a007c16d007e008c00b806100d643d499a93d5053e19440a6808d0b8601dc3ec400b88de0e741d18079001d00262d285a30b4e154c012800b00960154004802b00b600d4008805117e22ef41a98c2d008a1b7c5af8c7d034a064a028c35706aa2f5c5d180450dbe2c1c0d2819317d500d65fa8357192900462d1805b0006012c02a80510b4e1694005800900e200ac2a9802500ca0ab41ab82a9185a327c3de80110c2a2d7a008cbbd1c9631f4a6a8489083a11ac639873d072e21443e988611226514ca4186110322325c649801103ba098c138803480cb168c012801317f239140548f2680b7168c2d3800b00960154004802b0b4a154c0128ca119362fdc1a887c1186a2f0c02286df16d206940c98c808097002c2d285a30b4e012c6508c9b042a087410d8bc315ba2da4015800918ba120c65287c108ba44f4640926518f1012e01280030aa6169c2d185a50016016c3df85a50b4e012c25287c10006006c3ba80810f41012e2d180030036025c041829909461b6c025405b801200ac0f480a7055a0d5c1548353192a2ef4616820f16be011464f87bd1c96535463e841d08d61224639873d072e214443094530c2206448348c92808b1b7c23894d48017004c05c8f27004a000c2d385a3008a16943df80b9003a01949ad80ad00a23f7c722400180b6002c2518001021202aa056c4a3051a01c40158403015a02f402d800b0002056c055c0ab00f61b6c34f40b9808a169c2d287bf26b6019414680710056168c00180a7015a02e405ec40300f2056c097807b0d3d02e614680ad094601c402d800b2445029e05c80a71566085456d40b982da029c10e8211178101962d385a50f8101162d285a30b4e000c0128013008a328464d8c5d0f8201941a3871d00aa006c10e809701062b745c687be80cb30d4032821b017a2da2032cc35180e31e41f2837f18ba120c14f817b194a1d4c72290af0fce1f6c048806511ee4aaa022c5a50b4e01143e040a98c224dc2022c5a30152004c0018c9d18aa02e464c8691192e0114616834902c6373447140458152168c00980250006327462a80b919320a446038c73008a1074238901716fa2d7c11f811b015a2b5a05cc66f0d8a0a1c04b801b069230b46038c73255623dc468947d0cee325c320826923a102a62d185a70006009405480b9012e006c1aa8c111646004460840b98152168c0018c5f07e20a442d28c590b4e00943e087bf01720d546088c0718961cdc3488c5b28ba23e480280bf167211c47c581e5047e0e6a05fc435202e081c11f80ad159502f6238804481731c7402a801b043a020c5c68aca815316942d38003069e006c04187c10f7e1dd404083c08013076c0548009193502a61a6834f17e102165638ac306ae2aea03cc085031d00f60428078806f021401e4003806e000a03fc617238d00ce03f803281170ba409a407581160ef200fc01f07ed015e03a800c804318fc0104053974e1c72028c54d00a9013e0458db08087015c0a440158ca2005200dc051009e010c98387e92176211c02e801b0085013e02a804f260e1f9c3ed911f053e145c0e391fd0ca248ec02e405180ba0094031404f809e004c02e404f80a60094028804f006e000c98387e9108e42ec00dc6ff0035020629680808037071ca7490c10b8618fc00d405781124b1c0ca8057000a021405c80788113019c087405780ce043c05e81790112000c05f8057015208c205fc06725e2043a05ec067258e043a01ac133006902ee00e88f2801b00341874075801a0b5a000c075000102de147800081530034054405f801a017a05ac00d022d025600680948167003418140b1845a0002016c00d0059009e0138000815f00346a640ad801a0efa055c00d21b9028e00688d8813b2fb4000409b801a2b9a04cc00d0375025e6af8000811f4ec4000406780020034033408b8a220002043d29f0001020e893800081035024000407fa7de0002005c00b052d01f60068f6280f7002c12f4079801a03e2039c0d9000101c606a800080df01ec000406b80f20002031c00d1ca90176006814280ab003478c4053801a047a028c00d1ca1013e0068f12809b002c096404b801a0ce2022c00d0615010e0068f14807b0034169403781c6) (ReplayFast.packedGroup 5 0x62c3df87c10eea002c1a7800d00920fec00b821d18ca2df46264017959e2df4564400d8052000c01d801b00160d5c1aa863f095200043e087bf0eea062c00484af26b6044c0068017043608540128021153e017c042402187f62df4010402580562ae2010c02b155d005e006802903160f1c00484af0226005c57083fb16fa2b42006c3c7001212bc0148113043a084400b83fb00562f2c5be8bb8801700a4000818b001218fc005800d043a084402c400d80122b7c10a802b156d002e31f84a900021f043df87750052062c00480030076006c2578113009200dc1fd821d15a62df457140018952008425480290096000402d8009000600ec00d84af0c7e0094089877500161294006804506aa0d3c0188c65182a2df46038c4c806300a40898009043a00c460c8abf16fa04dc60640458052044c0068009095e009401b821d006201141a38c69159a2df409b8c4e808b044c6228ac716fa04dc6104031800e11c488e81e10062150c48e4037801212bc65f8c6316fa0d1c63d8c0718810036004800d180e00dc022821b18c60d1c620404596820d1c595403780120d541a78b1904363052006c009095e00341a7803716fa319410d8b42806f0154004400d801200345be8c7b04362d32006c0610011002e02d8775095200a402580010012000c01d801b095e18fc9ad8113000e0074039809d00d601142a1823f00a20034005803708e201341a78057220601865cb821b197d015e0048bbb041a2d32026c009009a2df402acc4d04362cca026c009176608345a14037801212bc1c8834f18322df460640018c7e4d6c001801d051a00842a1803700e200ac000404b80b6000c01d801b095218fc9ad87bf0eea012425180170056002410d8215009600a4003805700e201341499222809700ac57b835715c9012600480030076006c31f84a900aa086c1f4804b0092017e238911d2475012e1a8804a80af002410e821500ad016e31f812680af2adc1ab8aac802f005c02b835700b300ac5e4405780562e9200bc029000e00242548211041a005c911806f0526013458683571705015602a8357069e2f8a02acc6306963012025c34706aa2f9201dc63f0052001c254852b016e009c2f480338f7e1f0408c8775010612941e08075006648f43c9402989521bfc31f80210f821dd4014808107824cfc0414029800612a4010863f0dfe1f042a18007002600a404f83cd0b6e182401d919f07ae0f1c03c403b8c7e150c0148013013e12a401086ff0f82001c1e685b70c124d6c001801d0f3e00ec9ea8b8b015a057404e403b802600a404f84a9004218fc37f87c1000e0f342dd80030022))) (q (ReplayFast.packedGroup 3 0x2c72f8e450012399402192990afa38c400280690c7e1bfc05d8543001a4d0435c85e10cde182430180410d3e04f409c8131027e026c134800f00f50036002803f110a222443d87e109ca0a740484009800a001c01385e90bd6178405b852b003218fc722863900c6343437f806d010e00d47358583001205b40b990011c62176c019872d012a020c05881e7014223148098829281a0a92004c009001a079c0398095023100360008639044e55a4a7b4007800e0012005c0130009002600e800580a600b437a81a30002017405a843a80030024000803d0009000637f863f0052000c0898009095200ec00d84af0002) (q (ReplayFast.packedGroup 2 0xe401194a1053e1f9c91d887d0029000600480071e5a00040078004800f00140408001000a013c0048007001a3cd4007c0470c72170c0b390e4801b0a9400480a50015001e002800700da14ac01784bf098a007a005c00b1e4e002498387e92176211c00580050c7e0314a74831d0b86059c03f40098022) (ReplayFast.packedGroup 0 0x100060012000c0090002002c00284f50036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38532 : (runProg 6 (evenMask 217) (s38532,get4 s38532 0) p38532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h47 h52 h54 h72 h80 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),Z4436,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1426 91),Z5388,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2267 108),Z6798,(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z4688,Z936,Z936⟩,⟨(R u27 Z1554 27),Z5668,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2626 116),(R Z7074 u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1135,Z5074,Z1135,Z1135⟩,⟨Z1787,Z6066,Z1787,Z1787⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7362,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z593,Z4196,Z593,Z593⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5173,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1971 37),(R (R Z6481 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3144 121),(R (R Z7794 u54 54) u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z799 u8 8),Z4500,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1502,Z5439,Z1502,Z1502⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z6892,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩⟩,⟨⟨Z176,Z3692,Z176,Z176⟩,⟨Z990,Z4906,Z990,Z990⟩,⟨(R u91 Z1596 91),Z5770,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7149 u54 54) u118 118),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,⟨(R u21 Z1160 21),Z5092,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6157 u54 54) u118 118),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2939 121),(R Z7442 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z665,Z4260,Z665,Z665⟩,⟨Z1347,Z5192,Z1347,Z1347⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6560 u54 54) u118 118),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z885,Z4556,Z885,Z885⟩,⟨Z1518,Z5490,Z1518,Z1518⟩,⟨Z2488,(R Z6937 u80 80),Z2488,Z2488⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3754,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1026,Z4954,Z1026,Z1026⟩,⟨(R u128 Z1641 128),(R Z5866 u124 124),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2810,Z7205,Z2810,Z2810⟩⟩,⟨⟨Z502,Z4108,Z502,Z502⟩,⟨(R Z1200 u85 85),Z5111,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u116 Z1860 116),Z6228,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2955 57),Z7523,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z683,Z4324,Z683,Z683⟩,⟨(R u27 Z1376 27),Z5270,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2112,(R (R Z6702 u54 54) u118 118),Z2112,Z2112⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z914,Z4620,Z914,Z914⟩,⟨Z1538,(R Z5556 u124 124),Z1538,Z1538⟩,⟨(R u116 Z2571 116),Z6999,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u72 Z385 72),Z3827,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5039 u124 124),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1733 u38 38),Z6000,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2855,(R (R Z7269 u54 54) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z550 91),Z4150,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1227 u8 8),Z5141,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1898 101),(R Z6318 u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7665,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4376,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1393 91),Z5331,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2170,(R (R Z6761 u54 54) u118 118),Z2170,Z2170⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z4452,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u21 Z1449 21),Z5410,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6827,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩⟩,⟨⟨Z156,Z3651,Z156,Z156⟩,⟨(R u27 Z956 27),Z4704,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u27 Z1565 27),Z5678,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R (R Z7092 u54 54) u118 118),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5079,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1812,(R (R Z6090 u54 54) u118 118),Z1812,Z1812⟩,⟨(R u57 Z2923 57),(R (R Z7395 u54 54) u118 118),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4212,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5177,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1985 101),Z6488,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3475,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z803 u8 8),Z4512,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1506,(R Z5451 u124 124),Z1506,Z1506⟩,⟨(R u47 Z2392 47),Z6903,(R u47 Z2392 47),(R u47 Z2392 47)⟩⟩,⟨⟨Z182,Z3708,Z182,Z182⟩,⟨Z1001,Z4911,Z1001,Z1001⟩,⟨Z1606,Z5805,Z1606,Z1606⟩,⟨(R (R u116 Z2699 116) u124 124),Z7177,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z484,Z4064,Z484,Z484⟩,⟨Z1180,Z5097,Z1180,Z1180⟩,⟨Z1848,Z6170,Z1848,Z1848⟩,⟨(R u121 Z2943 121),(R Z7451 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z670,Z4276,Z670,Z670⟩,⟨Z1354,Z5212,Z1354,Z1354⟩,⟨(R u72 Z2055 72),Z6572,(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,Z4572,Z895,Z895⟩,⟨Z1522,Z5510,Z1522,Z1522⟩,⟨(R u121 Z2516 121),Z6947,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z298,Z3775,Z298,Z298⟩,⟨(R u116 Z1030 116),Z4966,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1650 128),(R Z5872 u124 124),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2817,Z7228,Z2817,Z2817⟩⟩,⟨⟨Z508,Z4124,Z508,Z508⟩,⟨Z1205,Z5115,Z1205,Z1205⟩,⟨(R u37 Z1880 37),Z6254,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2979 121),(R (R Z7543 u54 54) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u46 Z687 46),Z4336,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1380 91),Z5294,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 Z2134 46),(R Z6716 u80 80),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,(R Z4640 u124 124),Z922,Z922⟩,⟨Z1542,(R Z5581 u124 124),Z1542,Z1542⟩,⟨(R u116 Z2583 116),Z7014,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u72 Z392 72),Z3831,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u21 Z1096 21),Z5059,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1757,(R (R Z6020 u54 54) u118 118),Z1757,Z1757⟩,⟨Z2859,(R Z7296 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z558 91),Z4160,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u72 Z1235 72),Z5153,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z1903 101),(R (R (R Z6340 u54 54) u80 80) u118 118),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z3106 57),Z7695,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z725,Z4392,Z725,Z725⟩,⟨(R u27 Z1397 27),Z5341,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2198 108),Z6771,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,Z4468,Z783,Z783⟩,⟨Z1483,Z5421,Z1483,Z1483⟩,⟨(R u46 Z2341 46),Z6839,(R u46 Z2341 46),(R u46 Z2341 46)⟩⟩,⟨⟨(R Z164 u8 8),Z3663,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z971 91),Z4716,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1572 27),Z5707,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2677 116),Z7116,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z455,Z3877,Z455,Z455⟩,⟨Z1148,Z5084,Z1148,Z1148⟩,⟨Z1817,Z6102,Z1817,Z1817⟩,⟨(R u121 Z2930 121),(R (R (R Z7408 u54 54) u80 80) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨Z1318,Z5182,Z1318,Z1318⟩,⟨(R u101 Z1997 101),(R (R Z6524 u54 54) u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z840 1),Z4528,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1510,Z5460,Z1510,Z1510⟩,⟨(R u47 (R Z2406 u45 45) 47),(R (R Z6914 u54 54) u118 118),(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩⟩,⟨⟨Z191,Z3742,Z191,Z191⟩,⟨(R Z1011 u52 52),Z4926,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1623,Z5813,Z1623,Z1623⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7188 u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z489,Z4080,Z489,Z489⟩,⟨Z1184,Z5101,Z1184,Z1184⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6198,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2947 57),(R (R (R Z7465 u54 54) u80 80) u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z674,Z4292,Z674,Z674⟩,⟨Z1358,Z5231,Z1358,Z1358⟩,⟨(R u57 Z2067 57),(R (R Z6592 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z904,Z4588,Z904,Z904⟩,⟨Z1530,Z5521,Z1530,Z1530⟩,⟨Z2541,Z6972,Z2541,Z2541⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3784,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u116 Z1035 116),Z4984,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5966,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2829,(R (R Z7245 u54 54) u118 118),Z2829,Z2829⟩⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,⟨Z1212,Z5129,Z1212,Z1212⟩,⟨(R u101 Z1890 101),(R Z6294 u80 80),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2998 u124 124),(R (R Z7640 u54 54) u118 118),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u46 Z691 46),Z4352,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1384 91),Z5312,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2145 108),Z6723,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z928,Z4656,Z928,Z928⟩,⟨Z1546,Z5596,Z1546,Z1546⟩,⟨Z2606,Z7057,Z2606,Z2606⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3839,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u21 Z1101 21),Z5065,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1762,Z6036,Z1762,Z1762⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7317 u54 54) u118 118),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z570,Z4172,Z570,Z570⟩,⟨(R u72 Z1239 72),Z5159,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z1938 101),Z6366,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z3118 57),Z7733,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u47 Z733 47),Z4404,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1401 27),Z5363,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2251 108),(R Z6781 u80 80),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z790,Z4484,Z790,Z790⟩,⟨(R Z1498 u85 85),(R Z5428 u124 124),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R (R Z6853 u54 54) u118 118),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩⟩,⟨⟨(R u72 Z172 72),Z3670,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z980 91),Z4730,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1586 91),Z5712,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2686 116),Z7129,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,⟨(R u21 Z1152 21),Z5088,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1825,Z6130,Z1825,Z1825⟩,⟨(R u121 Z2934 121),(R (R (R Z7431 u54 54) u80 80) u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4244 u124 124),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1330,Z5188,Z1330,Z1330⟩,⟨Z2028,Z6540,Z2028,Z2028⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z866 65),(R Z4544 u124 124),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1514,Z5476,Z1514,Z1514⟩,⟨(R u47 (R u46 Z2439 46) 47),(R (R Z6929 u54 54) u118 118),(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩⟩,⟨⟨Z247,Z3747,Z247,Z247⟩,⟨Z1016,(R Z4934 u124 124),Z1016,Z1016⟩,⟨(R Z1631 u64 64),(R Z5829 u124 124),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u101 Z2740 101),(R Z7193 u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z498,Z4095,Z498,Z498⟩,⟨(R Z1196 u85 85),Z5105,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u116 Z1856 116),(R (R Z6221 u54 54) u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2951 57),(R (R Z7509 u54 54) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z679,Z4312,Z679,Z679⟩,⟨(R u27 Z1369 27),Z5240,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u121 Z2096 121),(R (R Z6620 u54 54) u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z4608,Z908,Z908⟩,⟨Z1534,Z5544,Z1534,Z1534⟩,⟨(R (R Z2563 u52 52) u54 54),Z6983,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z352,Z3818,Z352,Z352⟩,⟨(R u21 Z1051 21),Z5005,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5992,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2841,(R (R Z7254 u54 54) u118 118),Z2841,Z2841⟩⟩,⟨⟨Z534,Z4140,Z534,Z534⟩,⟨(R Z1222 u8 8),(R Z5135 u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1894 101),(R Z6309 u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7650,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z714,Z4362,Z714,Z714⟩,⟨(R u91 Z1389 91),Z5318,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2158 108),(R (R Z6745 u54 54) u118 118),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,Z4672,Z932,Z932⟩,⟨Z1550,Z5613,Z1550,Z1550⟩,⟨(R Z2618 u52 52),(R Z7068 u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3859,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1109,(R Z5070 u124 124),Z1109,Z1109⟩,⟨Z1773,(R Z6044 u80 80),Z1773,Z1773⟩,⟨(R u116 Z2892 116),(R (R Z7350 u54 54) u118 118),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z588 u44 44),Z4182,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u72 Z1246 72),Z5165,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z1961 37),(R (R Z6391 u54 54) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z3137 121),Z7746,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u47 Z742 47),Z4420,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u91 Z1421 91),Z5380,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),(R Z6785 u80 80),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4440,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u91 Z1428 91),Z5389,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z6803 u54 54) u118 118),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩⟩,⟨⟨Z139,Z3642,Z139,Z139⟩,⟨(R u27 Z941 27),Z4692,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1558 27),Z5670,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2627 116),(R (R (R Z7079 u54 54) u80 80) u118 118),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3864,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1138,Z5076,Z1138,Z1138⟩,⟨Z1788,Z6067,Z1788,Z1788⟩,⟨(R u116 Z2904 116),(R (R Z7367 u54 54) u118 118),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u108 Z595 108),Z4200,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5174,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6482 u54 54) u118 118),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u121 Z3149 121),(R (R Z7815 u54 54) u118 118),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,(R Z4504 u124 124),Z800,Z800⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6898 u54 54) u118 118),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩⟩,⟨⟨(R u72 Z178 72),Z3694,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z992,Z4908,Z992,Z992⟩,⟨(R u91 Z1597 91),(R Z5771 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2696 116),Z7150,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z480,Z4056,Z480,Z480⟩,⟨(R u21 Z1162 21),Z5093,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1845,(R (R Z6158 u54 54) u118 118),Z1845,Z1845⟩,⟨(R u121 Z2940 121),(R Z7444 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z666,Z4264,Z666,Z666⟩,⟨Z1350,Z5198,Z1350,Z1350⟩,⟨(R u72 Z2050 72),Z6562,(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,Z4560,Z887,Z887⟩,⟨Z1519,Z5492,Z1519,Z1519⟩,⟨(R u57 Z2490 57),(R Z6938 u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z287 72),Z3756,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1027,Z4955,Z1027,Z1027⟩,⟨Z1643,Z5868,Z1643,Z1643⟩,⟨Z2811,Z7207,Z2811,Z2811⟩⟩,⟨⟨Z504,(R Z4112 u124 124),Z504,Z504⟩,⟨Z1201,(R Z5112 u124 124),Z1201,Z1201⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6234 u80 80),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2956 57),(R (R Z7528 u54 54) u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z684 46),Z4328,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u27 Z1377 27),Z5273,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2117,(R (R Z6703 u54 54) u118 118),Z2117,Z2117⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z916,Z4624,Z916,Z916⟩,⟨Z1539,Z5568,Z1539,Z1539⟩,⟨Z2577,Z7001,Z2577,Z2577⟩⟩,⟨⟨(R u72 Z386 72),Z3828,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5051 u124 124),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1734 u38 38),(R (R Z6017 u54 54) u118 118),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2856,Z7270,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z554 91),Z4152,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1230 72),Z5144,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1899 101),(R (R (R Z6337 u54 54) u80 80) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7685 u54 54) u118 118),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z722 u110 110),Z4380,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1394,Z5333,Z1394,Z1394⟩,⟨(R u47 Z2181 47),Z6762,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z778,Z4456,Z778,Z778⟩,⟨(R u21 Z1455 21),Z5417,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6829,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩⟩,⟨⟨Z161,Z3656,Z161,Z161⟩,⟨(R u91 Z964 91),Z4708,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1566 27),Z5700,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,Z7108,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5080,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1813,(R (R Z6091 u54 54) u118 118),Z1813,Z1813⟩,⟨(R u57 Z2924 57),(R Z7400 u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4216,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5179,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1987 101),(R (R Z6521 u54 54) u118 118),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u46 Z3177 46)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z830,Z4516,Z830,Z830⟩,⟨Z1507,Z5452,Z1507,Z1507⟩,⟨(R u47 Z2401 47),Z6906,(R u47 Z2401 47),(R u47 Z2401 47)⟩⟩,⟨⟨(R u72 Z184 72),Z3716,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1003,Z4914,Z1003,Z1003⟩,⟨Z1608,(R Z5808 u124 124),Z1608,Z1608⟩,⟨Z2700,Z7178,Z2700,Z2700⟩⟩,⟨⟨Z485,Z4068,Z485,Z485⟩,⟨Z1181,Z5098,Z1181,Z1181⟩,⟨(R u108 Z1849 108),(R Z6174 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2944 121),(R Z7453 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4280,Z671,Z671⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨(R u72 Z2056 72),(R (R Z6589 u54 54) u118 118),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z896,Z4576,Z896,Z896⟩,⟨Z1527,Z5511,Z1527,Z1527⟩,⟨(R u121 Z2523 121),Z6949,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z300,Z3776,Z300,Z300⟩,⟨(R u116 Z1031 116),Z4969,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1653 u80 80),Z5954,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2821,(R (R Z7235 u54 54) u118 118),Z2821,Z2821⟩⟩,⟨⟨Z509,Z4126,Z509,Z509⟩,⟨Z1206,Z5116,Z1206,Z1206⟩,⟨(R u37 Z1883 37),Z6258,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2980 121),Z7544,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z688,Z4340,Z688,Z688⟩,⟨(R u91 Z1381 91),(R Z5295 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2135 46),Z6717,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,Z4644,Z924,Z924⟩,⟨Z1543,(R Z5584 u124 124),Z1543,Z1543⟩,⟨Z2587,(R (R Z7034 u54 54) u118 118),Z2587,Z2587⟩⟩,⟨⟨(R u72 Z395 72),Z3833,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u21 Z1097 21),Z5062,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1758,Z6022,Z1758,Z1758⟩,⟨Z2869,(R Z7297 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z560,Z4162,Z560,Z560⟩,⟨Z1236,(R Z5154 u124 124),Z1236,Z1236⟩,⟨(R u101 Z1904 101),(R Z6342 u80 80),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z3110 57),(R (R Z7702 u54 54) u118 118),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z726,Z4395,Z726,Z726⟩,⟨(R u27 Z1398 27),Z5353,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),(R (R Z6776 u54 54) u118 118),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z784,Z4472,Z784,Z784⟩,⟨(R Z1494 u85 85),Z5422,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 Z2342 46),Z6840,(R u46 Z2342 46),(R u46 Z2342 46)⟩⟩,⟨⟨Z165,Z3665,Z165,Z165⟩,⟨(R u91 Z973 91),Z4720,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1580 91),Z5708,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2680 116),Z7118,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨(R u21 Z1149 21),(R Z5085 u124 124),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1818,Z6106,Z1818,Z1818⟩,⟨(R u121 Z2931 121),(R Z7424 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z621,Z4232,Z621,Z621⟩,⟨Z1321,(R Z5184 u124 124),Z1321,Z1321⟩,⟨(R u101 Z2000 101),Z6534,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4532,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1511,Z5462,Z1511,Z1511⟩,⟨(R u47 Z2407 47),(R Z6917 u80 80),(R u47 Z2407 47),(R u47 Z2407 47)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3743,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1013 u52 52),Z4927,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1628 u64 64),(R Z5814 u124 124),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7190 u80 80),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z492,Z4084,Z492,Z492⟩,⟨Z1193,Z5102,Z1193,Z1193⟩,⟨(R u108 Z1853 108),Z6200,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2948 57),(R Z7466 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u46 Z675 46),Z4300,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1363 27),(R Z5232 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u57 Z2074 57),(R (R Z6617 u54 54) u118 118),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z905,Z4596,Z905,Z905⟩,⟨Z1531,Z5530,Z1531,Z1531⟩,⟨Z2551,Z6974,Z2551,Z2551⟩⟩,⟨⟨(R u72 Z331 72),Z3786,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1036,Z4987,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5970 u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2830,Z7246,Z2830,Z2830⟩⟩,⟨⟨(R u27 Z518 27),Z4132,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1214,Z5131,Z1214,Z1214⟩,⟨(R u101 Z1891 101),(R Z6301 u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7643,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z702,Z4356,Z702,Z702⟩,⟨(R u91 Z1385 91),Z5313,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2147 108),(R (R Z6728 u54 54) u118 118),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z929,Z4660,Z929,Z929⟩,⟨Z1547,Z5598,Z1547,Z1547⟩,⟨Z2613,Z7058,Z2613,Z2613⟩⟩,⟨⟨(R u72 Z402 72),Z3841,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u21 Z1103 21),Z5066,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1763,Z6038,Z1763,Z1763⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),Z7333,(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z576,Z4176,Z576,Z576⟩,⟨(R u72 Z1241 72),(R Z5162 u124 124),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R Z1957 u110 110) u118 118),Z6370,(R (R Z1957 u110 110) u118 118),(R (R Z1957 u110 110) u118 118)⟩,⟨(R u57 Z3123 57),(R (R Z7738 u54 54) u118 118),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u47 Z734 47),Z4408,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u27 Z1402 27),Z5366,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2253 108),(R Z6782 u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z793,Z4488,Z793,Z793⟩,⟨(R Z1499 u85 85),Z5429,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z6854,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩⟩,⟨⟨(R u72 Z173 72),Z3689,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z982 91),Z4732,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1590 91),Z5713,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2689 116),(R (R Z7134 u54 54) u118 118),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,⟨Z1154,Z5089,Z1154,Z1154⟩,⟨Z1831,Z6134,Z1831,Z1831⟩,⟨(R u121 Z2935 121),(R Z7434 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨Z1331,Z5189,Z1331,Z1331⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6557 u54 54) u118 118),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z872 65),Z4548,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1515,(R Z5478 u124 124),Z1515,Z1515⟩,⟨(R u47 Z2444 47),(R Z6932 u80 80),(R u47 Z2444 47),(R u47 Z2444 47)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3749,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1019 116),Z4937,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1632 u64 64),Z5839,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2806,(R Z7194 u80 80),Z2806,Z2806⟩⟩,⟨⟨Z499,Z4096,Z499,Z499⟩,⟨(R Z1197 u85 85),Z5107,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1857,(R (R Z6222 u54 54) u118 118),Z1857,Z1857⟩,⟨(R u57 Z2952 57),Z7512,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4316,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1371 27),Z5243,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2100 121),Z6622,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z4612 u124 124),Z909,Z909⟩,⟨Z1535,Z5545,Z1535,Z1535⟩,⟨(R (R Z2564 u52 52) u54 54),(R (R Z6989 u54 54) u118 118),(R (R Z2564 u52 52) u54 54),(R (R Z2564 u52 52) u54 54)⟩⟩,⟨⟨(R u72 Z380 72),Z3823,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u21 Z1057 21),Z5014,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨Z2850,Z7255,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z541 91),Z4142,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1224 u8 8),Z5136,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1895 101),(R Z6310 u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7652,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4364,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1390 91),Z5320,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2159 108),(R Z6749 u80 80),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z933,Z4676,Z933,Z933⟩,⟨Z1551,Z5634,Z1551,Z1551⟩,⟨(R Z2619 u52 52),(R Z7070 u80 80),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1112,Z5071,Z1112,Z1112⟩,⟨Z1774,Z6060,Z1774,Z1774⟩,⟨(R u128 Z2893 128),Z7354,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z589 u44 44),Z4184,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u72 Z1247 72),(R Z5169 u124 124),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z1962 37),(R (R Z6392 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z3138 121),(R (R Z7766 u54 54) u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u47 Z744 47),Z4424,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u91 Z1422 91),Z5383,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2260 108),(R (R (R Z6790 u54 54) u80 80) u118 118),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4444,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1446 u124 124),Z5399,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6819,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩⟩,⟨⟨Z141,Z3644,Z141,Z141⟩,⟨(R u27 Z945 27),Z4696,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1559 27),Z5676,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2630 116),(R Z7080 u80 80),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1142 u85 85),Z5077,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1791,Z6070,Z1791,Z1791⟩,⟨(R u128 Z2905 128),(R (R Z7374 u54 54) u118 118),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u108 Z600 108),Z4204,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5175 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z6483 u54 54) u118 118),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z801 u8 8),Z4506,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1504,Z5443,Z1504,Z1504⟩,⟨(R u47 Z2388 47),Z6901,(R u47 Z2388 47),(R u47 Z2388 47)⟩⟩,⟨⟨(R u72 Z179 72),Z3696,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z995,Z4909,Z995,Z995⟩,⟨(R u91 Z1598 91),(R Z5783 u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7170 u54 54) u118 118),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z481,Z4060,Z481,Z481⟩,⟨(R u21 Z1164 21),Z5095,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z1846 108),(R (R Z6159 u54 54) u118 118),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2941 121),(R Z7445 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z668,Z4268,Z668,Z668⟩,⟨Z1352,Z5201,Z1352,Z1352⟩,⟨(R u72 Z2052 72),Z6564,(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z892,Z4564,Z892,Z892⟩,⟨Z1520,(R Z5503 u124 124),Z1520,Z1520⟩,⟨(R u57 Z2493 57),(R (R (R Z6943 u54 54) u80 80) u118 118),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u72 Z288 72),Z3757,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u116 Z1028 116),Z4956,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1645 128),(R Z5869 u124 124),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2813,(R (R Z7212 u54 54) u118 118),Z2813,Z2813⟩⟩,⟨⟨Z506,Z4116,Z506,Z506⟩,⟨Z1202,Z5113,Z1202,Z1202⟩,⟨(R u108 Z1862 108),Z6238,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2977 121),Z7531,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z685,Z4332,Z685,Z685⟩,⟨(R u91 Z1378 91),Z5281,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2122 46),(R (R Z6704 u54 54) u118 118),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z918,Z4628,Z918,Z918⟩,⟨Z1540,(R Z5569 u124 124),Z1540,Z1540⟩,⟨(R u116 Z2581 116),(R (R Z7006 u54 54) u118 118),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u72 Z389 72),Z3829,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5057,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1735 u38 38),(R (R Z6018 u54 54) u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2857,(R (R Z7290 u54 54) u118 118),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z555 91),Z4154,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,Z5148,Z1232,Z1232⟩,⟨(R u101 Z1901 101),(R (R (R Z6338 u54 54) u80 80) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7688,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4384,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u27 Z1395 27),Z5336,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2188 47),(R Z6764 u80 80),(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z780,(R Z4460 u124 124),Z780,Z780⟩,⟨(R u21 Z1467 21),Z5418,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2320 101),Z6830,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z162 u8 8),Z3658,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z967 91),(R Z4710 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1570 27),Z5703,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2674 116),Z7110,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3875,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5081,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1814,(R (R Z6092 u54 54) u118 118),Z1814,Z1814⟩,⟨(R u57 Z2926 57),(R Z7401 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4220,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5180 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1988 101),(R (R Z6522 u54 54) u118 118),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z833 1),Z4520,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1508,Z5454,Z1508,Z1508⟩,⟨(R u47 (R Z2403 u45 45) 47),Z6907,(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩⟩,⟨⟨(R u72 Z185 72),Z3718,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1006,Z4921,Z1006,Z1006⟩,⟨Z1614,(R Z5811 u124 124),Z1614,Z1614⟩,⟨(R u37 Z2712 37),(R (R Z7185 u54 54) u118 118),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,⟨Z1182,(R Z5099 u124 124),Z1182,Z1182⟩,⟨(R u116 Z1850 116),(R Z6176 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2945 121),(R (R (R Z7458 u54 54) u80 80) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z672,Z4284,Z672,Z672⟩,⟨Z1356,Z5228,Z1356,Z1356⟩,⟨(R u72 Z2057 72),(R (R Z6590 u54 54) u118 118),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z898,(R Z4580 u124 124),Z898,Z898⟩,⟨Z1528,Z5514,Z1528,Z1528⟩,⟨(R u121 Z2529 121),Z6951,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3780,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1033 116),Z4975,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨Z2824,Z7238,Z2824,Z2824⟩⟩,⟨⟨Z510,Z4128,Z510,Z510⟩,⟨Z1208,Z5123,Z1208,Z1208⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z6262,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨(R u121 Z2981 121),(R (R Z7564 u54 54) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u46 Z689 46),Z4344,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1382 91),Z5305,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 Z2136 46),Z6721,(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z925,Z4648,Z925,Z925⟩,⟨Z1544,Z5586,Z1544,Z1544⟩,⟨(R Z2592 u118 118),Z7043,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u72 Z398 72),Z3835,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u21 Z1098 21),Z5063,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1760,Z6030,Z1760,Z1760⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),(R Z7299 u80 80),(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,⟨(R u72 Z1237 72),Z5156,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u101 Z1932 101),Z6355,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z3112 57),(R (R Z7709 u54 54) u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u47 Z728 47),Z4396,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u27 Z1399 27),Z5354,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2222 u111 111),Z6777,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z787,Z4476,Z787,Z787⟩,⟨(R Z1495 u85 85),Z5424,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2345 46),(R (R Z6845 u54 54) u118 118),(R u46 Z2345 46),(R u46 Z2345 46)⟩⟩,⟨⟨(R Z166 u8 8),Z3666,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z977 91),(R Z4724 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1584 91),Z5710,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2683 116),(R (R Z7125 u54 54) u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z462,Z3880,Z462,Z462⟩,⟨(R u21 Z1150 21),Z5086,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1819,(R Z6110 u80 80),Z1819,Z1819⟩,⟨(R u121 Z2932 121),(R Z7425 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4236,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1324,Z5185,Z1324,Z1324⟩,⟨Z2011,Z6536,Z2011,Z2011⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4536,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1512,Z5469,Z1512,Z1512⟩,⟨Z2435,Z6921,Z2435,Z2435⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3745,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1014 u52 52),Z4930,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1629 u64 64),(R Z5815 u124 124),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7191 u80 80),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,⟨Z1194,Z5103,Z1194,Z1194⟩,⟨(R u116 Z1854 116),Z6202,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2949 57),(R (R (R Z7486 u54 54) u80 80) u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z676,(R Z4304 u124 124),Z676,Z676⟩,⟨(R u27 Z1364 27),Z5233,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2086 u45 45),(R (R Z6618 u54 54) u118 118),(R Z2086 u45 45),(R Z2086 u45 45)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,Z4600,Z906,Z906⟩,⟨Z1532,Z5532,Z1532,Z1532⟩,⟨Z2561,(R (R Z6979 u54 54) u118 118),Z2561,Z2561⟩⟩,⟨⟨(R u72 Z332 72),Z3787,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u21 Z1044 21),(R Z4988 u124 124),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5974,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2833,Z7248,Z2833,Z2833⟩⟩,⟨⟨(R u27 Z522 27),Z4134,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1216,Z5132,Z1216,Z1216⟩,⟨(R u101 Z1892 101),(R Z6303 u80 80),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7644,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z703,(R Z4359 u124 124),Z703,Z703⟩,⟨(R u91 Z1387 91),Z5316,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2152,Z6729,Z2152,Z2152⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,(R Z4664 u124 124),Z930,Z930⟩,⟨Z1548,Z5606,Z1548,Z1548⟩,⟨(R Z2615 u52 52),Z7060,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3854,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1106,Z5067,Z1106,Z1106⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7335,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z582,(R Z4178 u124 124),Z582,Z582⟩,⟨(R u72 Z1243 72),Z5163,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u37 Z1959 37),(R (R Z6389 u54 54) u118 118),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z3132 121),Z7739,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u47 Z737 47),(R Z4412 u124 124),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u27 Z1403 27),Z5375,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2254 108),(R Z6783 u80 80),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z4492,Z796,Z796⟩,⟨Z1500,Z5431,Z1500,Z1500⟩,⟨(R u46 (R Z2352 u45 45) 46),(R (R Z6860 u54 54) u118 118),(R u46 (R Z2352 u45 45) 46),(R u46 (R Z2352 u45 45) 46)⟩⟩,⟨⟨(R u72 Z174 72),Z3690,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z985,Z4904,Z985,Z985⟩,⟨(R u91 Z1591 91),(R Z5714 u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2692 116),Z7137,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z472,Z3884,Z472,Z472⟩,⟨Z1157,Z5090,Z1157,Z1157⟩,⟨(R (R Z1842 u44 44) u52 52),Z6136,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2936 121),(R Z7435 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z650,Z4252,Z650,Z650⟩,⟨Z1344,(R Z5190 u124 124),Z1344,Z1344⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6558 u54 54) u118 118),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3514,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z878 u85 85),Z4552,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1516,Z5479,Z1516,Z1516⟩,⟨(R u46 Z2450 46),(R Z6935 u80 80),(R u46 Z2450 46),(R u46 Z2450 46)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3750,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1022 116),Z4945,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1634,Z5841,Z1634,Z1634⟩,⟨Z2807,(R (R (R Z7199 u54 54) u80 80) u118 118),Z2807,Z2807⟩⟩,⟨⟨Z500,Z4100,Z500,Z500⟩,⟨(R Z1198 u85 85),Z5108,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6223 u54 54) u118 118),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2953 57),(R (R Z7519 u54 54) u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4320,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1372 27),Z5258,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2102 121),Z6624,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z911,Z4614,Z911,Z911⟩,⟨Z1536,Z5547,Z1536,Z1536⟩,⟨(R (R Z2567 u52 52) u54 54),Z6993,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨(R u72 Z382 72),Z3824,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5017,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1726,Z5996,Z1726,Z1726⟩,⟨Z2853,Z7257,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z544 91),Z4144,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1225 u8 8),Z5137,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1896 101),(R Z6311 u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7657 u54 54) u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4368,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u91 Z1391 91),Z5323,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2163,Z6754,Z2163,Z2163⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,Z4680,Z934,Z934⟩,⟨Z1552,Z5653,Z1552,Z1552⟩,⟨(R u116 Z2621 116),(R Z7071 u80 80),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1132,Z5072,Z1132,Z1132⟩,⟨Z1775,Z6062,Z1775,Z1775⟩,⟨Z2895,(R (R Z7359 u54 54) u118 118),Z2895,Z2895⟩⟩,⟨⟨(R Z590 u44 44),Z4188,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1249,Z5171,Z1249,Z1249⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6454,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z3142 121),(R (R Z7773 u54 54) u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z761,Z4428,Z761,Z761⟩,⟨(R u91 Z1423 91),Z5385,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2262 108),(R Z6791 u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4448,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z6826 u54 54) u118 118),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨Z150,Z3645,Z150,Z150⟩,⟨(R u27 Z954 27),(R Z4700 u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1560 27),(R Z5677 u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2632,Z7085,Z2632,Z2632⟩⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,⟨(R (R Z1143 u85 85) u118 118),Z5078,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1811,(R (R Z6089 u54 54) u118 118),Z1811,Z1811⟩,⟨(R u57 Z2916 57),Z7375,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z605,Z4208,Z605,Z605⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5176,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1974 37),(R (R Z6484 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3473,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z802 u8 8),Z4508,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1505,Z5445,Z1505,Z1505⟩,⟨(R u47 Z2389 47),(R Z6902 u80 80),(R u47 Z2389 47),(R u47 Z2389 47)⟩⟩,⟨⟨(R u72 Z180 72),Z3706,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1000,Z4910,Z1000,Z1000⟩,⟨Z1603,Z5796,Z1603,Z1603⟩,⟨(R (R u116 Z2698 116) u124 124),(R Z7173 u80 80),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z482,Z4063,Z482,Z482⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R u116 Z1847 116),(R (R Z6160 u54 54) u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2942 121),(R (R (R Z7450 u54 54) u80 80) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z669,Z4272,Z669,Z669⟩,⟨Z1353,Z5208,Z1353,Z1353⟩,⟨(R u72 Z2053 72),Z6570,(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z894,Z4568,Z894,Z894⟩,⟨Z1521,Z5508,Z1521,Z1521⟩,⟨(R u57 Z2499 57),(R Z6944 u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u72 Z289 72),Z3763,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1029,Z4962,Z1029,Z1029⟩,⟨(R u128 Z1647 128),Z5871,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2815,Z7213,Z2815,Z2815⟩⟩,⟨⟨Z507,Z4120,Z507,Z507⟩,⟨Z1203,Z5114,Z1203,Z1203⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6250,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2978 121),(R (R Z7536 u54 54) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u46 Z686 46),Z4334,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1379 91),Z5283,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2124 46),Z6713,(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3599,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,Z4636,Z920,Z920⟩,⟨Z1541,Z5579,Z1541,Z1541⟩,⟨(R u116 Z2582 116),(R (R Z7013 u54 54) u118 118),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u72 Z391 72),Z3830,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨(R Z1737 u38 38),(R (R Z6019 u54 54) u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2858,(R Z7295 u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z557 91),Z4156,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u72 Z1233 72),Z5150,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1902 101),(R (R (R Z6339 u54 54) u80 80) u118 118),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3105,(R (R Z7694 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨(R u27 Z1396 27),Z5338,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2194 u44 44),Z6769,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z781,Z4464,Z781,Z781⟩,⟨Z1470,Z5420,Z1470,Z1470⟩,⟨(R u101 Z2322 101),(R (R Z6836 u54 54) u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z163 u8 8),Z3661,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z970 91),(R Z4712 u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1571 27),(R Z5705 u124 124),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2676 116),(R (R Z7115 u54 54) u118 118),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1147 u118 118),Z5083,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1815,Z6094,Z1815,Z1815⟩,⟨(R u57 Z2929 57),(R Z7403 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4224,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1307,Z5181,Z1307,Z1307⟩,⟨(R u101 Z1996 101),(R (R Z6523 u54 54) u118 118),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4524,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1509,Z5457,Z1509,Z1509⟩,⟨(R u47 (R Z2404 u45 45) 47),Z6909,(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩⟩,⟨⟨(R u72 Z186 72),Z3719,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1010,Z4924,Z1010,Z1010⟩,⟨Z1620,Z5812,Z1620,Z1620⟩,⟨(R u37 Z2714 37),Z7186,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z488,Z4076,Z488,Z488⟩,⟨Z1183,Z5100,Z1183,Z1183⟩,⟨Z1851,Z6178,Z1851,Z1851⟩,⟨Z2946,(R Z7459 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z673,Z4288,Z673,Z673⟩,⟨Z1357,Z5230,Z1357,Z1357⟩,⟨Z2058,(R (R Z6591 u54 54) u118 118),Z2058,Z2058⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,Z4584,Z901,Z901⟩,⟨Z1529,Z5517,Z1529,Z1529⟩,⟨Z2537,(R (R Z6956 u54 54) u118 118),Z2537,Z2537⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3783,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u116 Z1034 116),(R Z4976 u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5962,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2825,Z7239,Z2825,Z2825⟩⟩,⟨⟨Z511,Z4130,Z511,Z511⟩,⟨Z1210,Z5127,Z1210,Z1210⟩,⟨(R u101 Z1889 101),(R (R Z6282 u54 54) u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2982 121),Z7633,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4348,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1383 91),Z5308,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2141 u44 44),Z6722,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,Z4652,Z927,Z927⟩,⟨Z1545,Z5587,Z1545,Z1545⟩,⟨Z2594,(R (R Z7050 u54 54) u118 118),Z2594,Z2594⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3837,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u21 Z1100 21),Z5064,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1761,Z6034,Z1761,Z1761⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z7304 u54 54) u80 80) u118 118),(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z566,Z4168,Z566,Z566⟩,⟨Z1238,Z5158,Z1238,Z1238⟩,⟨(R u101 Z1935 101),Z6364,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z3116 57),(R (R Z7730 u54 54) u118 118),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u47 Z731 47),Z4400,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u27 Z1400 27),Z5361,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2250 108),(R Z6779 u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z789,Z4480,Z789,Z789⟩,⟨Z1496,Z5427,Z1496,Z1496⟩,⟨(R u46 Z2348 46),Z6846,(R u46 Z2348 46),(R u46 Z2348 46)⟩⟩,⟨⟨(R Z167 u8 8),Z3668,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z979 91),(R Z4728 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1585 91),Z5711,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2685 116),Z7128,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z463,Z3881,Z463,Z463⟩,⟨(R u21 Z1151 21),Z5087,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨(R u121 Z2933 121),(R Z7426 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4240,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1329,(R Z5187 u124 124),Z1329,Z1329⟩,⟨Z2017,Z6538,Z2017,Z2017⟩,(R u47 Z3225 47)⟩⟩,⟨⟨⟨Z35,Z3509,Z35,Z35⟩,⟨(R u65 Z859 65),Z4540,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1513,Z5474,Z1513,Z1513⟩,⟨(R u47 (R u46 Z2437 46) 47),Z6924,(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3746,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1015 u52 52),Z4933,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1630 u64 64),Z5816,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u101 Z2738 101),(R Z7192 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z497,Z4092,Z497,Z497⟩,⟨(R Z1195 u85 85),Z5104,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z1855 108),Z6204,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2950 57),Z7502,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 Z678 46),Z4308,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u27 Z1365 27),Z5234,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2093 121),(R (R Z6619 u54 54) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z4604,Z907,Z907⟩,⟨Z1533,Z5535,Z1533,Z1533⟩,⟨(R (R Z2562 u52 52) u54 54),Z6982,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R u72 Z334 72),Z3792,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u21 Z1047 21),Z5002,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5990,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2839,Z7249,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z531 27),Z4136,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1219,Z5134,Z1219,Z1219⟩,⟨(R u101 Z1893 101),(R Z6308 u80 80),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7649 u54 54) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z705,(R Z4360 u124 124),Z705,Z705⟩,⟨(R u91 Z1388 91),Z5317,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2157 108),Z6738,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,Z4668,Z931,Z931⟩,⟨Z1549,Z5610,Z1549,Z1549⟩,⟨(R Z2616 u52 52),(R (R Z7065 u54 54) u118 118),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3858,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1107,Z5069,Z1107,Z1107⟩,⟨Z1771,(R Z6042 u80 80),Z1771,Z1771⟩,⟨(R u116 Z2891 116),(R (R Z7340 u54 54) u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4180 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u72 Z1244 72),Z5164,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z6390 u54 54) u118 118),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z3136 121),(R (R Z7745 u54 54) u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u47 Z739 47),Z4416,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1404 27),Z5378,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2256 108),(R Z6784 u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z798 u8 8),Z4496,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1501,Z5432,Z1501,Z1501⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),(R (R Z6881 u54 54) u118 118),(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩⟩,⟨⟨Z175,Z3691,Z175,Z175⟩,⟨Z989,Z4905,Z989,Z989⟩,⟨(R u91 Z1592 91),Z5715,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z7142 u54 54) u118 118),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z475,Z3886,Z475,Z475⟩,⟨Z1158,Z5091,Z1158,Z1158⟩,⟨(R (R Z1843 u44 44) u52 52),Z6138,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2937 121),(R (R (R Z7441 u54 54) u80 80) u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z656,Z4256,Z656,Z656⟩,⟨Z1345,(R Z5191 u124 124),Z1345,Z1345⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6559 u54 54) u118 118),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3515,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z4554,Z883,Z883⟩,⟨Z1517,Z5480,Z1517,Z1517⟩,⟨(R u128 (R u108 Z2478 108) 128),(R Z6936 u80 80),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3752,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1025 116),Z4952,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1636 128),(R Z5847 u124 124),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2808,(R Z7200 u80 80),Z2808,Z2808⟩⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,⟨Z1199,Z5109,Z1199,Z1199⟩,⟨(R u108 Z1859 108),(R (R Z6224 u54 54) u118 118),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2954 57),Z7522,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z682,Z4322,Z682,Z682⟩,⟨(R u27 Z1374 27),Z5261,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u121 Z2106 121),(R (R Z6701 u54 54) u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z913,Z4616,Z913,Z913⟩,⟨Z1537,(R Z5548 u124 124),Z1537,Z1537⟩,⟨(R u116 Z2570 116),(R (R Z6998 u54 54) u118 118),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u72 Z383 72),Z3826,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5038,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1732,Z5998,Z1732,Z1732⟩,⟨Z2854,(R (R Z7262 u54 54) u118 118),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z548 91),Z4148,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1226 u8 8),Z5138,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1897 101),(R Z6314 u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7664 u54 54) u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4372,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1392 91),Z5330,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2168 u110 110),Z6756,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z935,(R Z4684 u124 124),Z935,Z935⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨(R u116 Z2623 116),(R Z7072 u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1133,Z5073,Z1133,Z1133⟩,⟨Z1786,Z6065,Z1786,Z1786⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7360,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R Z591 u44 44),Z4192,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5172,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1970 37),Z6456,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z3143 121),Z7774,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z764,Z4432,Z764,Z764⟩,⟨(R u91 Z1425 91),(R Z5387 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),Z6796,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38532 ok38532)
